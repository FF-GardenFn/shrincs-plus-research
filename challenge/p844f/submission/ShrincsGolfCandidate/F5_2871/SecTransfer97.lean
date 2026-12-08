import ShrincsGolfCandidate.F5_2871.SecMonitor97
import ShrincsGolfCandidate.F5_2871.SecFootprint97
import ShrincsGolfCandidate.F5_2871.Salt97.Laws
import ShrincsGolfCandidate.F5_2871.Salt97.SplitRawStep
import ShrincsGolfCandidate.F5_2871.Salt97.SplitSignStep
import ShrincsGolfCandidate.F5_2871.Salt97.SplitPresample
import ShrincsGolfCandidate.F5_2871.Salt97.SplitBridge

/-! SALT97 monitor part [transfer] (frozen statement). The planted run reduces to a win, key, flag-loss or
binding event of the flagged observed game: the S1'c induction over `raw_step97` / `sign_step97` under
`DigestMemo97` (counterpart of `plantedRun_compare` / `run_compare`), then `presample97` (counterpart of
`executeGame_observedFixed`). The planted residual is `residualFootprint97` (the footprint of `compiledGame97`;
covering fact `compiledGame97_covered`). -/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode
open SecObserve97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

/-! ## P5 proof of `transfer97` (helpers public, `p5_` / `P5` prefixed, for reuse by the terminal replay) -/

namespace Salt97Laws
open SecCodec BgsCover
open SecPlantedTransfer
open SecPlanting (Words structuredQueries)
open Salt97.FlagStep Salt97.Sign97
set_option linter.constructorNameAsVariable false
variable {tgt : Nat → Nat}

theorem p5_touch_fields {G : Type} (s : State97 G) (m : Message) (x : (SecAdvance.Row × BitVec 256) × State97 G)
    (ran : x ∈ support (touch s m tgt)) :
    x.2.base = s.base ∧ x.2.early = s.early ∧ x.2.flags = s.flags ∧ x.2.count = s.count ∧
      x.2.digest0 = s.digest0 ∧ x.2.early0 = s.early0 ∧ x.2.walk m = some x.1 ∧
      (∀ m', m' ≠ m → x.2.walk m' = s.walk m') ∧ (∀ ua, s.walk m = some ua → x = (ua, s)) := by
  unfold touch at ran
  cases hw : s.walk m with
  | some ua =>
    rw [hw] at ran
    simp only [support_pure, Set.mem_singleton_iff] at ran
    subst ran
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hw, fun _ _ => rfl, fun ua' h => by cases h; rfl⟩
  | none =>
    rw [hw] at ran
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ran
    obtain ⟨u, _, a, _, rfl⟩ := ran
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [touchIt], fun m' hm => ?_, fun ua h => by cases h⟩
    simp [touchIt, Function.update_of_ne hm]

/-- On the digest region the re-synchronised memo agrees with any memo satisfying the invariant. -/
theorem p5_digestHash_memo97 (sk : SecretKey) (ordinary : Hash) (E : Finset Query) (memo : QueryCache HashSpec)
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
theorem p5_stop_eq_of (r : SecAdvance.Row) (k : Nat) (hk : k < 2 ^ 25)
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

theorem p5_cellOf_cell97 (m : Message) (x : Salt) : cellOf (cell97 m x) = some (m, x) := by
  unfold cellOf
  have h : ∃ p : Message × Salt, cell97 p.1 p.2 = cell97 m x := ⟨(m, x), rfl⟩
  rw [dif_pos h]
  obtain ⟨hs, hm⟩ := hMsg_input_injective (Classical.choose_spec h)
  exact congrArg some (Prod.ext hm hs)

theorem p5_cellOf_eq_none (q : Query) (hq : ∀ m x, cell97 m x ≠ q) : cellOf q = none := by
  unfold cellOf
  rw [dif_neg (fun ⟨p, hp⟩ => hq p.1 p.2 hp)]

theorem p5_walkIdx_fold (x : BitVec 256) (c : SecAdvance.Counter) :
    walkIdx x (foldSalt (saltOf x) c.val) = some c := by
  unfold walkIdx
  have h : ∃ c' : SecAdvance.Counter, foldSalt (saltOf x) c'.val = foldSalt (saltOf x) c.val := ⟨c, rfl⟩
  rw [dif_pos h]
  exact congrArg some (Fin.ext (SecAdvance.foldSalt_injective _ ((Classical.choose h).isLt.trans (by decide))
    (c.isLt.trans (by decide)) (Classical.choose_spec h)))

theorem p5_walkIdx_spec (x : BitVec 256) (s : Salt) (c : SecAdvance.Counter) (h : walkIdx x s = some c) :
    foldSalt (saltOf x) c.val = s := by
  unfold walkIdx at h
  split at h
  · rename_i hex
    cases h
    exact Classical.choose_spec hex
  · cases h

theorem p5_cellOf_spec (q : Query) (m : Message) (x : Salt) (h : cellOf q = some (m, x)) : cell97 m x = q := by
  unfold cellOf at h
  split at h
  · rename_i hex
    have hp := Option.some.inj h
    have hc := Classical.choose_spec hex
    rw [hp] at hc
    exact hc
  · cases h

/-- The cache view after caching one cell. -/
theorem p5_blockView_cacheIt (s : State97 Salt) (q q' : Query) (y : BitVec 256) :
    blockView tgt (cacheIt s q y) q' = if q' = q then some y else blockView tgt s q' := by
  by_cases hq : q' = q
  · subst hq
    rw [if_pos rfl]
    simp only [blockView, cacheIt, QueryCache.cacheQuery_self, Option.some_or]
  · rw [if_neg hq]
    simp only [blockView, cacheIt]
    rw [QueryCache.cacheQuery_of_ne _ _ hq]

theorem p5_active_iff (r : SecAdvance.Row) (c : SecAdvance.Counter) :
    (SecAdvance.Active tgt) r c ↔ ((SecAdvance.stop tgt r).all fun k => decide (c.val ≤ k)) = true := by
  unfold SecAdvance.Active
  cases SecAdvance.stop tgt r <;> simp

theorem p5_programmedAnswer_cell (m : Message) (r : SecAdvance.Row) (c : SecAdvance.Counter) :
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
theorem p5_programmedAnswer_off (m : Message) (r : SecAdvance.Row) (q : Query)
    (hq : ∀ c : SecAdvance.Counter, SecAdvance.cellQuery m r.1 c ≠ q) :
    (SecAdvance.programmedAnswer tgt) m r q = none := by
  classical
  cases h : (SecAdvance.programmedAnswer tgt) m r q with
  | none => rfl
  | some v =>
    obtain ⟨c, hc⟩ := SecAdvance.programmedAnswer_address h
    exact absurd hc (hq c)

theorem p5_blockRow_fst (u : SecAdvance.Row) (a : BitVec 256) : (blockRow tgt u a).1 = u.1 := by
  unfold blockRow
  cases SecAdvance.stop tgt u <;> rfl

/-- Setting the honest cell to an accepted value keeps the honest index. -/
theorem p5_stop_blockRow (u : SecAdvance.Row) (a : BitVec 256) (ha : hmsgAcceptT tgt a = true) :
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
theorem p5_openRow_blockView (sk : SecretKey) (memo : QueryCache HashSpec) (s : State97 Salt) (m : Message)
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
theorem p5_digestHash_congr (sk : SecretKey) (ordinary : Hash) (E : Finset Query) (M1 M2 : QueryCache HashSpec)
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
theorem p5_answer_memo {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query) (M : QueryCache HashSpec)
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
theorem p5_answer_fresh {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query) (M : QueryCache HashSpec)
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

theorem p5_digestMemo97_cacheIt (sk : SecretKey) (M : QueryCache HashSpec) (s : State97 Salt)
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

theorem p5_digestMemo97_flagIt (sk : SecretKey) (M : QueryCache HashSpec) (s : State97 Salt)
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

theorem p5_digestMemo97_touch (sk : SecretKey) (memo : QueryCache HashSpec) (s : State97 Salt)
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

theorem p5_memo97_hash (sk : SecretKey) (ordinary : Hash) (E : Finset Query) (memo : QueryCache HashSpec)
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
theorem p5_walk_step {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query) (memo : QueryCache HashSpec)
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

theorem p5_evalSPMF_bind_congr_support {β γ : Type} (p : ProbComp β) (f g : β → ProbComp γ)
    (h : ∀ b ∈ support p, 𝒮[f b] = 𝒮[g b]) : 𝒮[p >>= f] = 𝒮[p >>= g] := by
  apply evalSPMF_ext
  intro c
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ support p
  · congr 1
    simp only [probOutput_def, h b hb]
  · rw [probOutput_eq_zero_of_not_mem_support hb, zero_mul, zero_mul]

theorem p5_bind_draw_split {β : Type} (F : SecAdvance.Row → ProbComp β) :
    𝒮[SecAdvance.draw >>= F] =
      𝒮[SecAdvance.draw >>= fun u => drawAcc tgt >>= fun a => F (blockRow tgt u a)] := by
  rw [evalSPMF_bind, draw_split tgt, ← evalSPMF_bind]
  simp only [bind_assoc, bind_map_left]

theorem p5_drawAcc_acc (a : BitVec 256) (ran : a ∈ support (drawAcc tgt)) : hmsgAcceptT tgt a = true := by
  classical
  have hne : (Finset.univ.filter fun a : BitVec 256 => hmsgAcceptT tgt a = true).Nonempty := by
    obtain ⟨g⟩ := good_nonempty (tgt := tgt)
    exact ⟨g.val, by simp [g.property]⟩
  unfold drawAcc uniformOf at ran
  rw [dif_pos hne, support_map] at ran
  obtain ⟨z, _, rfl⟩ := ran
  exact (Finset.mem_filter.mp z.2).2

/-- The installed row of a touched message stops at its eager honest index and carries the digest there. -/
theorem p5_stop_fillRow (u : SecAdvance.Row) (k : Nat) (hk : SecAdvance.stop tgt u = some k) (d : BitVec 256)
    (hd : hmsgAcceptT tgt d = true) :
    SecAdvance.stop tgt (fillRow tgt u d) = some k ∧ (fillRow tgt u d).2 (Fin.ofNat _ k) = d := by
  have spec := Selective.findCtrAux_spec' _ _ _ _ (show findCtrAux (fun ctr => hmsgAcceptT tgt (u.2 (Fin.ofNat _ ctr)))
    (2 ^ 25) 0 = some k from hk)
  obtain ⟨-, -, hklt, hrej⟩ := spec
  have hk25 : k < 2 ^ 25 := by omega
  have hval : (Fin.ofNat (2 ^ 25) k : SecAdvance.Counter).val = k := Nat.mod_eq_of_lt hk25
  have hrow : fillRow tgt u d =
      (u.1, fun c => if c.val < k then u.2 c else if c.val = k then d else 0) := by
    unfold fillRow; rw [hk]
  rw [hrow]
  refine ⟨p5_stop_eq_of _ k hk25 ?_ ?_, ?_⟩
  · simp only [hval, lt_irrefl, if_false, if_true, hd]
  · intro c hc
    have hcv : (Fin.ofNat (2 ^ 25) c : SecAdvance.Counter).val = c := Nat.mod_eq_of_lt (hc.trans hk25)
    simp only [hcv, hc, if_true]
    exact hrej c (Nat.zero_le _) hc
  · simp only [hval, lt_irrefl, if_false, if_true]

/-! ## Bookkeeping for S1'c -/


theorem p5_findCtrAux_congr (p1 p2 : Nat → Bool) : ∀ (fuel ctr : Nat),
    (∀ i, ctr ≤ i → i < ctr + fuel → (∀ j, ctr ≤ j → j < i → p2 j = false) → p1 i = p2 i) →
    findCtrAux p1 fuel ctr = findCtrAux p2 fuel ctr
  | 0, ctr, _ => by simp [findCtrAux]
  | fuel + 1, ctr, h => by
    unfold findCtrAux
    have h0 : p1 ctr = p2 ctr := h ctr le_rfl (by omega) (fun j hj hji => absurd hji (by omega))
    rw [h0]
    split_ifs with hp
    · rfl
    · apply p5_findCtrAux_congr p1 p2 fuel (ctr + 1)
      intro i hi hif hbefore
      apply h i (by omega) (by omega)
      intro j hj hji
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · simpa using hp
      · exact hbefore j hlt hji

/-- The cell view at an active walk cell of a touched message is the opened block value. -/
theorem p5_blockView_active (s1 : State97 Salt) (M : QueryCache HashSpec) (sk : SecretKey)
    (inv1 : DigestMemo97 tgt sk M s1) (m : Message) (u : SecAdvance.Row) (a : BitVec 256)
    (hw : s1.walk m = some (u, a)) (c : SecAdvance.Counter)
    (hact : ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true) :
    blockView tgt s1 (SecAdvance.cellQuery m u.1 c) = some ((blockRow tgt u a).2 c) := by
  cases hc : s1.base.cache (SecAdvance.cellQuery m u.1 c) with
  | some y =>
    simp only [blockView, hc, Option.some_or]
    rw [inv1.cache_consistent m u a c y hw hact hc]
  | none =>
    have hco := p5_cellOf_cell97 m (foldSalt (saltOf u.1) c.val)
    change cellOf (SecAdvance.cellQuery m u.1 c) = _ at hco
    simp only [blockView, hc, Option.none_or, hco, hw, p5_walkIdx_fold, hact, if_true]

/-- **The ideal signer's read** of a touched message: its PRF reply and its walk stop. -/
theorem p5_walk_read (sk : SecretKey) (ordinary : Hash) (E : Finset Query) (M : QueryCache HashSpec)
    (s1 : State97 Salt) (inv1 : DigestMemo97 tgt sk M s1) (m : Message) (u : SecAdvance.Row) (a : BitVec 256)
    (hw : s1.walk m = some (u, a)) (words : SecPlanting.Words E) :
    digestHash sk ordinary (SecTransfer.extend E M words) (reqPrfMsg (skPrfOf sk) m) = u.1 ∧
      findFtsCtrF (digestHash sk ordinary (SecTransfer.extend E M words)) tgt (saltOf u.1) m =
        SecAdvance.stop tgt u := by
  constructor
  · rw [show digestHash sk ordinary (SecTransfer.extend E M words) (reqPrfMsg (skPrfOf sk) m) =
        SecTransfer.extend E M words (reqPrfMsg (skPrfOf sk) m) from if_pos (Or.inr ⟨m, rfl⟩)]
    simp only [SecTransfer.extend, inv1.prf m, hw, Option.map_some, Option.getD_some]
  · rw [findFtsCtrF_wire, ← p5_stop_blockRow u a (inv1.pending_acc m u a hw)]
    unfold SecAdvance.stop
    apply p5_findCtrAux_congr
    intro i _ hi hbefore
    simp only [Nat.zero_add] at hi
    have hiv : (Fin.ofNat (2 ^ 25) i : SecAdvance.Counter).val = i := Nat.mod_eq_of_lt hi
    have hact : ((SecAdvance.stop tgt u).all fun k => decide ((Fin.ofNat (2 ^ 25) i : SecAdvance.Counter).val ≤ k))
        = true := by
      rw [← p5_stop_blockRow u a (inv1.pending_acc m u a hw)]
      cases hk : SecAdvance.stop tgt (blockRow tgt u a) with
      | none => rfl
      | some k =>
        simp only [Option.all_some, decide_eq_true_eq, hiv]
        by_contra hlt
        rw [Nat.not_le] at hlt
        unfold SecAdvance.stop at hk
        have := (Selective.findCtrAux_spec' _ _ _ _ hk).1
        rw [hbefore k (Nat.zero_le _) hlt] at this
        cases this
    have hwire : hmsgWire m u.1 i = SecAdvance.cellQuery m u.1 (Fin.ofNat _ i) := by
      unfold hmsgWire SecAdvance.cellQuery; rw [hiv]
    have hval : digestHash sk ordinary (SecTransfer.extend E M words) (hmsgWire m u.1 i) =
        (blockRow tgt u a).2 (Fin.ofNat _ i) := by
      rw [show digestHash sk ordinary (SecTransfer.extend E M words) (hmsgWire m u.1 i) =
          SecTransfer.extend E M words (hmsgWire m u.1 i) from if_pos (Or.inl (tagOf_hmsgWire ..))]
      rw [hwire]
      simp only [SecTransfer.extend, inv1.digest _ (SecAdvance.tagOf_cellQuery ..),
        p5_blockView_active s1 M sk inv1 m u a hw _ hact, Option.getD_some]
    simp only [hval]

theorem p5_digestMemo97_install (sk : SecretKey) (M : QueryCache HashSpec) (s1 : State97 Salt)
    (inv1 : DigestMemo97 tgt sk M s1) (m : Message) (u : SecAdvance.Row) (a : BitVec 256)
    (hw : s1.walk m = some (u, a)) (r : SecAdvance.Row) (hr1 : r.1 = u.1)
    (hstop : SecAdvance.stop tgt r = SecAdvance.stop tgt u)
    (hrow : ∀ c : SecAdvance.Counter, ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true →
      r.2 c = (blockRow tgt u a).2 c) :
    DigestMemo97 tgt sk M (installIt tgt s1 m r) := by
  classical
  -- the install adds exactly the active cells of `m`, with their block values
  have hpa : ∀ q, (SecAdvance.programmedAnswer tgt) m r q = none ∨
      ∃ c : SecAdvance.Counter, q = SecAdvance.cellQuery m u.1 c ∧
        ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true ∧
        (SecAdvance.programmedAnswer tgt) m r q = some ((blockRow tgt u a).2 c) := by
    intro q
    by_cases hq : ∃ c : SecAdvance.Counter, SecAdvance.cellQuery m r.1 c = q
    · obtain ⟨c, rfl⟩ := hq
      rw [p5_programmedAnswer_cell, hstop]
      by_cases hact : ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true
      · right
        refine ⟨c, by rw [hr1], hact, ?_⟩
        rw [if_pos hact, hrow c hact]
      · left; rw [if_neg hact]
    · left
      exact p5_programmedAnswer_off m r q (fun c hc => hq ⟨c, hc⟩)
  have hcache : ∀ q, (installIt tgt s1 m r).base.cache q =
      ((SecAdvance.programmedAnswer tgt) m r q).or (s1.base.cache q) := fun q =>
    SecAdvance.install_cache _ _ _ _
  refine ⟨fun q tag => ?_, fun m' => ?_, fun m' hw' => ?_, fun m' ua k hw' hs' hk => ?_, fun m' hw' => ?_,
    fun m' u' a' c y hw' hact hy => ?_, fun m' u' a' hw' => inv1.pending_acc m' u' a' hw', fun m' x' e' hfl => ?_⟩
  · rw [inv1.digest q tag]
    rcases hpa q with hn | ⟨c, rfl, hact, hs⟩
    · simp only [blockView, installIt, SecAdvance.install_cache, hn, Option.none_or]
    · rw [p5_blockView_active s1 M sk inv1 m u a hw c hact]
      simp only [blockView, hcache, hs, Option.some_or]
  · exact inv1.prf m'
  · obtain ⟨hs0, hc0⟩ := inv1.untouched m' hw'
    have hw0 : s1.walk m' = none := hw'
    have hm : m' ≠ m := by
      intro h; subst h
      rw [hw] at hw0; cases hw0
    refine ⟨?_, fun x => ?_⟩
    · change Function.update s1.base.signed m (some r) m' = none
      rw [Function.update_of_ne hm]; exact hs0
    · rw [hcache]
      rcases hpa (cell97 m' x) with hn | ⟨c, hc, -, -⟩
      · rw [hn, Option.none_or]; exact hc0 x
      · exfalso
        have h1 := p5_cellOf_cell97 m' x
        rw [hc] at h1
        have h2 := p5_cellOf_cell97 m (foldSalt (saltOf u.1) c.val)
        change cellOf (SecAdvance.cellQuery m u.1 c) = _ at h2
        rw [h1] at h2
        exact hm (Prod.mk.inj (Option.some.inj h2)).1
  · have hw0 : s1.walk m' = some ua := hw'
    rw [hcache]
    by_cases hm : m' = m
    · subst hm
      rw [hw] at hw0
      obtain rfl := Option.some.inj hw0
      have hact : ((SecAdvance.stop tgt u).all fun k' => decide ((Fin.ofNat (2 ^ 25) k : SecAdvance.Counter).val ≤ k'))
          = true := by
        rw [hk]
        have hk25 : k < 2 ^ 25 := by
          unfold SecAdvance.stop at hk
          exact (Selective.findCtrAux_spec' _ _ _ _ hk).2.2.1
        simp only [Option.all_some, decide_eq_true_eq, Fin.val_ofNat, Nat.mod_eq_of_lt hk25, le_refl]
      have := p5_programmedAnswer_cell (tgt := tgt) m' r (Fin.ofNat _ k)
      rw [hr1, hstop, if_pos hact] at this
      simp only [this, Option.some_or]
      exact Option.some_ne_none _
    · have hs0 : s1.base.signed m' ≠ none := by
        intro h; apply hs'
        change Function.update s1.base.signed m (some r) m' = none
        rw [Function.update_of_ne hm]; exact h
      have hc0 := inv1.signed_cached m' ua k hw' hs0 hk
      cases hp : (SecAdvance.programmedAnswer tgt) m r (SecAdvance.cellQuery m' ua.1.1 (Fin.ofNat _ k)) with
      | none => rw [Option.none_or]; exact hc0
      | some v => exact Option.some_ne_none _
  · exact inv1.untouched_flags m' hw'
  · have hw0 : s1.walk m' = some (u', a') := hw'
    rw [hcache] at hy
    rcases hpa (SecAdvance.cellQuery m' u'.1 c) with hn | ⟨c', hc', hact', hs⟩
    · rw [hn, Option.none_or] at hy
      exact inv1.cache_consistent m' u' a' c y hw' hact hy
    · rw [hs, Option.some_or] at hy
      obtain rfl := Option.some.inj hy
      have h1 := p5_cellOf_cell97 m' (foldSalt (saltOf u'.1) c.val)
      change cellOf (SecAdvance.cellQuery m' u'.1 c) = _ at h1
      have h2 := p5_cellOf_cell97 m (foldSalt (saltOf u.1) c'.val)
      change cellOf (SecAdvance.cellQuery m u.1 c') = _ at h2
      rw [hc'] at h1
      rw [h1] at h2
      obtain ⟨hmm, hxx⟩ := Prod.mk.inj (Option.some.inj h2)
      subst hmm
      rw [hw] at hw0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw0)
      have hcc : c = c' := by
        have := p5_walkIdx_fold u.1 c
        rw [hxx, p5_walkIdx_fold] at this
        exact (Option.some.inj this).symm
      rw [hcc]
  · obtain ⟨u1, a1, k1, hw1, hk1, he1⟩ := inv1.flagged_cached m' x' e' hfl
    refine ⟨u1, a1, k1, hw1, hk1, ?_⟩
    rw [hcache]
    rcases hpa (SecAdvance.cellQuery m' u1.1 (Fin.ofNat _ k1)) with hn | ⟨c', hc', hact', hs⟩
    · rw [hn, Option.none_or]; exact he1
    · rw [hs, Option.some_or]
      have h1 := p5_cellOf_cell97 m' (foldSalt (saltOf u1.1) (Fin.ofNat (2 ^ 25) k1 : SecAdvance.Counter).val)
      change cellOf (SecAdvance.cellQuery m' u1.1 (Fin.ofNat _ k1)) = _ at h1
      have h2 := p5_cellOf_cell97 m (foldSalt (saltOf u.1) c'.val)
      change cellOf (SecAdvance.cellQuery m u.1 c') = _ at h2
      rw [hc'] at h1
      rw [h1] at h2
      obtain ⟨hmm, hxx⟩ := Prod.mk.inj (Option.some.inj h2)
      subst hmm
      rw [hw] at hw1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw1)
      have hcc : (Fin.ofNat (2 ^ 25) k1 : SecAdvance.Counter) = c' := by
        have := p5_walkIdx_fold u.1 (Fin.ofNat (2 ^ 25) k1)
        rw [hxx, p5_walkIdx_fold] at this
        exact (Option.some.inj this).symm
      rw [← hcc]
      have hact1 : ((SecAdvance.stop tgt u).all fun k => decide ((Fin.ofNat (2 ^ 25) k1 : SecAdvance.Counter).val ≤ k))
          = true := by rw [hcc]; exact hact'
      exact congrArg some (inv1.cache_consistent _ u a _ e' hw hact1 he1).symm

theorem p5_fillRow_fst (u : SecAdvance.Row) (d : BitVec 256) : (fillRow tgt u d).1 = u.1 := by
  unfold fillRow
  cases SecAdvance.stop tgt u <;> rfl

theorem p5_fillRow_active (u : SecAdvance.Row) (a : BitVec 256) (k : Nat) (hk : SecAdvance.stop tgt u = some k)
    (c : SecAdvance.Counter) (hact : ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true) :
    (fillRow tgt u a).2 c = (blockRow tgt u a).2 c := by
  have hk25 : k < 2 ^ 25 := by
    unfold SecAdvance.stop at hk
    exact (Selective.findCtrAux_spec' _ _ _ _ hk).2.2.1
  rw [hk] at hact
  simp only [Option.all_some, decide_eq_true_eq] at hact
  simp only [fillRow, blockRow, hk]
  by_cases h1 : c.val < k
  · rw [if_pos h1]
    have hne : c ≠ Fin.ofNat _ k := by
      intro h; rw [h] at h1; simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hk25] at h1; omega
    rw [Function.update_of_ne hne]
  · have hck : c = Fin.ofNat _ k := by
      apply Fin.ext; simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hk25]; omega
    rw [if_neg h1, if_pos (by rw [hck]; simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hk25]), hck,
      Function.update_self]

/-! ### P5: one-step support facts of the pending game (raw and signing steps) -/

theorem p5_cell_mem {E : Finset Query} (all : structuredQueries ⊆ E) (m : Message) (x : Salt) :
    cell97 m x ∈ E :=
  all ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 7; decide))

theorem p5_prf_mem {E : Finset Query} (all : structuredQueries ⊆ E) (sk : SecretKey) (m : Message) :
    reqPrfMsg (skPrfOf sk) m ∈ E :=
  all ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 7; decide))

theorem p5_dm_memo97 (sk : SecretKey) (memo M' : QueryCache HashSpec) (s : State97 Salt)
    (h : DigestMemo97 tgt sk M' s) : DigestMemo97 tgt sk (memo97 tgt sk memo s) s :=
  digestMemo97_memo97 sk memo s h.untouched h.signed_cached h.untouched_flags h.cache_consistent h.pending_acc
    h.flagged_cached

/-- What a raw step leaves alone. -/
def P5Frame (q : Query) (s s' : State97 Salt) : Prop :=
  s'.base.signed = s.base.signed ∧ (∀ q', q' ≠ q → s'.base.cache q' = s.base.cache q') ∧
    (∀ m, s.walk m ≠ none → s'.walk m = s.walk m) ∧ s'.early = s.early

theorem p5_frame_cacheIt (q : Query) (s : State97 Salt) (y : BitVec 256) :
    P5Frame q s (cacheIt s q y) :=
  ⟨rfl, fun q' hq' => QueryCache.cacheQuery_of_ne _ _ hq', fun _ _ => rfl, rfl⟩

theorem p5_cellStep_dm (sk : SecretKey) (M : QueryCache HashSpec) (s1 : State97 Salt)
    (inv1 : DigestMemo97 tgt sk M s1) (pending : s1.early = [])
    (q : Query) (tag : tagOf q = 3) (m : Message) (x : Salt) (hq : cellOf q = some (m, x))
    (u : SecAdvance.Row) (a : BitVec 256) (hw : s1.walk m = some (u, a)) (hc : s1.base.cache q = none)
    (out : BitVec 256 × State97 Salt) (ran : out ∈ support (cellStep97 tgt q m x (u, a) s1)) :
    (∃ M', DigestMemo97 tgt sk M' out.2) ∧ P5Frame q s1 out.2 := by
  classical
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
  have fresh : ∀ (p : ProbComp (BitVec 256)), out ∈ support ((fun y => (y, cacheIt s1 q y)) <$> p) →
      (∀ m' u' a' (c' : SecAdvance.Counter), s1.walk m' = some (u', a') →
        ((SecAdvance.stop tgt u').all fun k => decide (c'.val ≤ k)) = true →
        SecAdvance.cellQuery m' u'.1 c' ≠ q) →
      (∃ M', DigestMemo97 tgt sk M' out.2) ∧ P5Frame q s1 out.2 := by
    intro p h hna
    rw [support_map] at h
    obtain ⟨y, _, rfl⟩ := h
    exact ⟨⟨_, p5_digestMemo97_cacheIt sk M s1 inv1 q y tag notUntouched hc
      (fun m' u' a' c' hw' hact he => absurd he (hna m' u' a' c' hw' hact))⟩, p5_frame_cacheIt q s1 y⟩
  have cached : ∀ y, out ∈ support (pure (y, cacheIt s1 q y) : ProbComp (BitVec 256 × State97 Salt)) →
      (∀ m' u' a' (c' : SecAdvance.Counter), s1.walk m' = some (u', a') →
        ((SecAdvance.stop tgt u').all fun k => decide (c'.val ≤ k)) = true →
        SecAdvance.cellQuery m' u'.1 c' = q → y = (blockRow tgt u' a').2 c') →
      (∃ M', DigestMemo97 tgt sk M' out.2) ∧ P5Frame q s1 out.2 := by
    intro y h hv
    simp only [support_pure, Set.mem_singleton_iff] at h
    subst h
    exact ⟨⟨_, p5_digestMemo97_cacheIt sk M s1 inv1 q y tag notUntouched hc hv⟩, p5_frame_cacheIt q s1 y⟩
  unfold cellStep97 at ran
  cases hwi : walkIdx u.1 x with
  | none =>
    rw [hwi] at ran
    dsimp only at ran
    refine fresh _ ran ?_
    intro m' u' a' c' hw' _ he
    obtain ⟨-, -, -, h4⟩ := locate m' u' a' c' hw' he
    rw [hwi] at h4; cases h4
  | some c =>
    rw [hwi] at ran
    dsimp only at ran
    have only : ∀ y, y = (blockRow tgt u a).2 c → ∀ m' u' a' (c' : SecAdvance.Counter),
        s1.walk m' = some (u', a') → ((SecAdvance.stop tgt u').all fun k => decide (c'.val ≤ k)) = true →
        SecAdvance.cellQuery m' u'.1 c' = q → y = (blockRow tgt u' a').2 c' := by
      intro y hy m' u' a' c' hw' _ he
      obtain ⟨rfl, rfl, rfl, h4⟩ := locate m' u' a' c' hw' he
      rw [hwi] at h4
      obtain rfl := Option.some.inj h4
      exact hy
    have hcell : q = SecAdvance.cellQuery m u.1 c := by
      rw [← p5_cellOf_spec q m x hq, ← p5_walkIdx_spec u.1 x c hwi]; rfl
    cases hk : SecAdvance.stop tgt u with
    | none =>
      rw [hk] at ran
      dsimp only at ran
      have hb : (blockRow tgt u a).2 c = u.2 c := by simp only [blockRow, hk]
      exact cached _ ran (only _ hb.symm)
    | some k =>
      rw [hk] at ran
      dsimp only at ran
      have hk25 : k < 2 ^ 25 := by
        obtain ⟨-, -, hklt, -⟩ := Selective.findCtrAux_spec' _ _ _ _ (show findCtrAux
          (fun ctr => hmsgAcceptT tgt (u.2 (Fin.ofNat _ ctr))) (2 ^ 25) 0 = some k from hk)
        omega
      by_cases h1 : c.val < k
      · rw [if_pos h1] at ran
        have hne : c ≠ Fin.ofNat _ k := by
          intro h; rw [h] at h1
          simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hk25] at h1
          omega
        have hb : (blockRow tgt u a).2 c = u.2 c := by
          simp only [blockRow, hk, Function.update_of_ne hne]
        exact cached _ ran (only _ hb.symm)
      · rw [if_neg h1] at ran
        by_cases h2 : c.val = k
        · rw [if_pos h2] at ran
          have hck : c = Fin.ofNat _ k := by
            apply Fin.ext; simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hk25]; omega
          cases hs : s1.base.signed m with
          | some r =>
            exfalso
            apply inv1.signed_cached m (u, a) k hw (by rw [hs]; exact Option.some_ne_none _) hk
            rw [← hck, ← hcell]; exact hc
          | none =>
            rw [hs] at ran
            dsimp only at ran
            rw [pending] at ran
            dsimp only at ran
            simp only [support_pure, Set.mem_singleton_iff] at ran
            subst ran
            have hb : (blockRow tgt u a).2 c = a := by
              simp only [blockRow, hk, hck, Function.update_self]
            refine ⟨⟨_, p5_digestMemo97_flagIt sk M s1 inv1 q m x a [] tag notUntouched hc u a k hw hk
              (by rw [hcell, hck]) (only a hb.symm)⟩, rfl, fun q' hq' => QueryCache.cacheQuery_of_ne _ _ hq',
              fun _ _ => rfl, ?_⟩
            change ([] : List (BitVec 256)) = s1.early
            rw [pending]
        · rw [if_neg h2] at ran
          refine fresh _ ran ?_
          intro m' u' a' c' hw' hact he
          obtain ⟨rfl, rfl, rfl, h4⟩ := locate m' u' a' c' hw' he
          rw [hwi] at h4
          obtain rfl := Option.some.inj h4
          rw [hk] at hact
          simp only [Option.all_some, decide_eq_true_eq] at hact
          omega

theorem p5_raw97_dm (sk : SecretKey) (memo : QueryCache HashSpec) (s : State97 Salt)
    (inv : DigestMemo97 tgt sk memo s) (pending : s.early = []) (q : Query) (tag : tagOf q = 3)
    (out : BitVec 256 × State97 Salt) (ran : out ∈ support (raw97 tgt q s)) :
    (∃ M', DigestMemo97 tgt sk M' out.2) ∧ P5Frame q s out.2 := by
  classical
  unfold raw97 at ran
  cases hc : s.base.cache q with
  | some y =>
    rw [hc] at ran
    simp only [support_pure, Set.mem_singleton_iff] at ran
    subst ran
    exact ⟨⟨memo, inv⟩, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | none =>
    rw [hc] at ran
    dsimp only at ran
    cases hq : cellOf q with
    | none =>
      rw [hq] at ran
      dsimp only at ran
      rw [support_map] at ran
      obtain ⟨y, _, rfl⟩ := ran
      have hnq : ∀ m x, s.walk m = none → cell97 m x ≠ q := fun m x _ h => by
        rw [← h, p5_cellOf_cell97] at hq; cases hq
      refine ⟨⟨_, p5_digestMemo97_cacheIt sk memo s inv q y tag hnq hc (fun m' u' a' c' _ _ he => ?_)⟩,
        p5_frame_cacheIt q s y⟩
      have h1 := p5_cellOf_cell97 m' (foldSalt (saltOf u'.1) c'.val)
      change cellOf (SecAdvance.cellQuery m' u'.1 c') = _ at h1
      rw [he, hq] at h1; cases h1
    | some mx =>
      obtain ⟨m, x⟩ := mx
      rw [hq] at ran
      dsimp only at ran
      rw [mem_support_bind_iff] at ran
      obtain ⟨p, hts, ran⟩ := ran
      cases hw : s.walk m with
      | some ua =>
        obtain ⟨-, -, -, -, -, -, -, -, hsame⟩ := p5_touch_fields s m p hts
        obtain rfl := hsame ua hw
        obtain ⟨u, a⟩ := ua
        exact p5_cellStep_dm sk memo s inv pending q tag m x hq u a hw hc out ran
      | none =>
        unfold touch at hts
        rw [hw] at hts
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hts
        obtain ⟨u, -, a, ha, rfl⟩ := hts
        have hacc := p5_drawAcc_acc a ha
        have inv1 := p5_digestMemo97_touch sk memo s inv m u a hacc hw
        have hw1 : (touchIt s m u a).walk m = some (u, a) := by simp [touchIt]
        obtain ⟨dm2, f1, f2, f3, f4⟩ := p5_cellStep_dm sk _ (touchIt s m u a) inv1 pending q tag m x hq u a hw1 hc
          out ran
        refine ⟨dm2, f1, f2, fun m' hm' => ?_, f4⟩
        have hne : m' ≠ m := by intro h; subst h; exact hm' hw
        have hw' : (touchIt s m u a).walk m' = s.walk m' := by simp [touchIt, Function.update_of_ne hne]
        rw [f3 m' (by rw [hw']; exact hm'), hw']

theorem p5_installIt_early (s1 : State97 Salt) (m : Message) (r : SecAdvance.Row) :
    (installIt tgt s1 m r).early = s1.early := by
  cases s1; rfl

theorem p5_installIt_walk (s1 : State97 Salt) (m : Message) (r : SecAdvance.Row) :
    (installIt tgt s1 m r).walk = s1.walk := by
  cases s1; rfl

/-- The shape of a first signing from a touched state. -/
theorem p5_signStep_shape (sk : SecretKey) (M : QueryCache HashSpec) (s1 : State97 Salt)
    (inv1 : DigestMemo97 tgt sk M s1) (m : Message) (u : SecAdvance.Row) (a : BitVec 256)
    (hw : s1.walk m = some (u, a))
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256))
    (ran : out ∈ support (signStep97 tgt m [] (u, a) s1)) :
    out.2.1 = installIt tgt s1 m out.1 ∧ out.1.1 = u.1 ∧ SecAdvance.stop tgt out.1 = SecAdvance.stop tgt u ∧
      ∀ c : SecAdvance.Counter, ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true →
        out.1.2 c = (blockRow tgt u a).2 c := by
  have ha := inv1.pending_acc m u a hw
  unfold signStep97 at ran
  cases hk : SecAdvance.stop tgt u with
  | none =>
    rw [hk] at ran
    simp only [support_pure, Set.mem_singleton_iff] at ran
    subst ran
    exact ⟨rfl, rfl, hk, fun c _ => by simp only [blockRow, hk]⟩
  | some k =>
    rw [hk] at ran
    dsimp only at ran
    have fill : ∀ e, e = a → out = (fillRow tgt u e, installIt tgt s1 m (fillRow tgt u e), []) →
        out.2.1 = installIt tgt s1 m out.1 ∧ out.1.1 = u.1 ∧ SecAdvance.stop tgt out.1 = some k ∧
          ∀ c : SecAdvance.Counter, ((some k).all fun k' => decide (c.val ≤ k')) = true →
            out.1.2 c = (blockRow tgt u a).2 c := by
      intro e he hout
      subst he; subst hout
      obtain ⟨hs, -⟩ := p5_stop_fillRow u k hk e ha
      exact ⟨rfl, p5_fillRow_fst u e, hs, fun c hact => p5_fillRow_active u e k hk c (by rw [hk]; exact hact)⟩
    cases hfl : s1.flags m with
    | some xe =>
      obtain ⟨x', e⟩ := xe
      rw [hfl] at ran
      simp only [support_pure, Set.mem_singleton_iff] at ran
      refine fill e ?_ ran
      obtain ⟨u1, a1, k1, hw2, hk1, hc1⟩ := inv1.flagged_cached m x' e hfl
      rw [hw] at hw2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw2)
      rw [hk] at hk1
      obtain rfl := Option.some.inj hk1
      have hk25 : k < 2 ^ 25 := by
        obtain ⟨-, -, hklt, -⟩ := Selective.findCtrAux_spec' _ _ _ _ (show findCtrAux
          (fun ctr => hmsgAcceptT tgt (u.2 (Fin.ofNat _ ctr))) (2 ^ 25) 0 = some k from hk)
        omega
      have hact : ((SecAdvance.stop tgt u).all fun k' =>
          decide ((Fin.ofNat (2 ^ 25) k : SecAdvance.Counter).val ≤ k')) = true := by
        rw [hk]; simp only [Option.all_some, decide_eq_true_eq, Fin.val_ofNat, Nat.mod_eq_of_lt hk25, le_refl]
      rw [inv1.cache_consistent m u a _ e hw hact hc1]
      simp only [blockRow, hk, Function.update_self]
    | none =>
      rw [hfl] at ran
      simp only [support_pure, Set.mem_singleton_iff] at ran
      exact fill a rfl ran

/-- A first signing (pending game, empty digest tape): the installed row agrees with the opened block, the
invariant holds again for some memo, and only `m`'s row, walk and cells change. -/
theorem p5_sign97_dm (sk : SecretKey) (memo : QueryCache HashSpec) (s : State97 Salt)
    (inv : DigestMemo97 tgt sk memo s) (m : Message) (unsigned : s.base.signed m = none)
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256)) (ran : out ∈ support (sign97 tgt s m [])) :
    (∃ M', DigestMemo97 tgt sk M' out.2.1) ∧
      (∃ u a, out.2.1.walk m = some (u, a) ∧ out.1.1 = u.1 ∧ SecAdvance.stop tgt out.1 = SecAdvance.stop tgt u ∧
        ∀ c : SecAdvance.Counter, ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true →
          out.1.2 c = (blockRow tgt u a).2 c) ∧
      out.2.1.base.signed = Function.update s.base.signed m (some out.1) ∧
      (∀ m', m' ≠ m → out.2.1.walk m' = s.walk m') ∧
      (∀ q', (∀ c : SecAdvance.Counter, SecAdvance.cellQuery m out.1.1 c ≠ q') →
        out.2.1.base.cache q' = s.base.cache q') ∧
      out.2.1.early = s.early := by
  classical
  unfold sign97 at ran
  rw [unsigned] at ran
  dsimp only at ran
  rw [mem_support_bind_iff] at ran
  obtain ⟨p, hts, ran⟩ := ran
  -- the touched state and its invariant
  have touched : ∃ M1, DigestMemo97 tgt sk M1 p.2 ∧ p.2.walk m = some p.1 ∧
      p.2.base = s.base ∧ p.2.early = s.early ∧ ∀ m', m' ≠ m → p.2.walk m' = s.walk m' := by
    obtain ⟨hb, he, -, -, -, -, hwp, hoth, hsame⟩ := p5_touch_fields s m p hts
    cases hw : s.walk m with
    | some ua =>
      obtain rfl := hsame ua hw
      exact ⟨memo, inv, hw, rfl, rfl, fun _ _ => rfl⟩
    | none =>
      unfold touch at hts
      rw [hw] at hts
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hts
      obtain ⟨u, -, a, ha, rfl⟩ := hts
      exact ⟨_, p5_digestMemo97_touch sk memo s inv m u a (p5_drawAcc_acc a ha) hw, hwp, hb, he, hoth⟩
  obtain ⟨M1, inv1, hw1, hb1, he1, hoth1⟩ := touched
  obtain ⟨⟨u, a⟩, s1⟩ := p
  change s1.walk m = some (u, a) at hw1
  change s1.base = s.base at hb1
  change s1.early = s.early at he1
  change ∀ m', m' ≠ m → s1.walk m' = s.walk m' at hoth1
  obtain ⟨hinst, h1, hstop, hrow⟩ := p5_signStep_shape sk M1 s1 inv1 m u a hw1 out ran
  have inv2 : DigestMemo97 tgt sk M1 (installIt tgt s1 m out.1) :=
    p5_digestMemo97_install sk M1 s1 inv1 m u a hw1 out.1 h1 hstop hrow
  refine ⟨⟨M1, hinst ▸ inv2⟩, ⟨u, a, by rw [hinst]; exact (congrFun (p5_installIt_walk s1 m out.1) m).trans hw1, h1, hstop, hrow⟩, ?_, fun m' hm' => ?_,
    fun q' hq' => ?_, ?_⟩
  · rw [hinst]
    simp only [installIt, SecAdvance.install]
    rw [hb1]
  · rw [hinst]
    exact (congrFun (p5_installIt_walk s1 m out.1) m').trans (hoth1 m' hm')
  · rw [hinst]
    refine (SecAdvance.install_cache (tgt := tgt) s1.base m out.1 q').trans ?_
    rw [p5_programmedAnswer_off m out.1 q' hq', Option.none_or, hb1]
  · rw [hinst]
    exact (p5_installIt_early s1 m out.1).trans he1

end Salt97Laws

/-! ### P5: the SALT97 fixed-table execution (pending game) and its comparison with the planted run -/

section P5Exec

open Wire SecCodec Digits
open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlantedTransfer Extraction BgsCover
open SecBlindGame (Frame address guardAt ownerAt edgeAt topAt chainAt xmssAt queryTree)
open SecPlanting (Circuit Words structuredQueries)
open Salt97.FlagStep Salt97.Sign97

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false

variable {tgt : Nat → Nat}

abbrev P5MState := BlindGameState × State97 Salt × BindingState

variable (tgt) in
noncomputable def p5_executeStep97 (t : Tables) :
    (q : GameSpec.Domain) → P5MState → ProbComp (Option (GameSpec.Range q) × P5MState)
  | .inl (.inl coin), s => do
    let x ← query (spec := unifSpec) coin
    pure (some x, s)
  | .inl (.inr q), (s, d, b) => do
    if s.remaining = 0 then return (none, s, d, b)
    let next := {s with remaining := s.remaining - 1, trace := q :: s.trace}
    if tagOf q = 3 then
      let x ← raw97 tgt q d
      return (some x.1, next, x.2, b)
    else
      let x ← ((simulateQ (BlindCore.fixedMonitor t.low t.residual)
        (SecBlindGame.request decode t.high q s.circuit)).run b)
      return (some x.1.1, {next with circuit := x.1.2}, d, x.2)
  | .inr m, (s, d, b) => do
    if LIFETIME ≤ s.log.length then return (none, s, d, b)
    let row ← sign97 tgt d m []
    let x ← ((simulateQ (BlindCore.fixedMonitor t.low t.residual) ((openSign tgt) row.1 s.circuit)).run b)
    if x.1.2.1 > s.remaining then
      return (none, {s with circuit := x.1.2.2}, row.2.1, x.2)
    let next := {s with
      circuit := x.1.2.2
      remaining := s.remaining - x.1.2.1
      log := ⟨m, x.1.1⟩ :: s.log}
    return (some x.1.1, next, row.2.1, x.2)

variable (tgt) in
noncomputable def p5_executeRun97 {α : Type} (t : Tables) (p : OracleComp GameSpec α) :
    P5MState → ProbComp (Option α × P5MState) :=
  OracleComp.construct (fun x s => pure (some x, s)) (fun q _ tail s => do
    let (answer, next) ← (p5_executeStep97 tgt) t q s
    match answer with
    | none => pure (none, next)
    | some x => tail x next) p

def p5_Hit97 (t : Tables) (s : P5MState) : Prop :=
  (∃ q ∈ s.1.trace, Security.SecretRequest t.key q) ∨ s.2.2.2 = true

def p5_Win97 {α : Type} (t : Tables) (P : α → GameLog → Prop)
    (out : Option α × P5MState) : Prop :=
  (∃ x, out.1 = some x ∧ P x out.2.1.log) ∨ p5_Hit97 t out.2

open private sticky from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem p5_step97_hit (t : Tables) (q : GameSpec.Domain) (s : P5MState)
    (hit : p5_Hit97 t s) (out : Option (GameSpec.Range q) × P5MState)
    (run : out ∈ support ((p5_executeStep97 tgt) t q s)) : p5_Hit97 t out.2 := by
  classical
  rcases s with ⟨s, d, b⟩
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [p5_executeStep97, mem_support_bind_iff, mem_support_pure_iff] at run
    obtain ⟨_, _, rfl⟩ := run; exact hit
  · by_cases room : s.remaining = 0
    · simp only [p5_executeStep97, room, if_true, mem_support_pure_iff] at run
      subst out; exact hit
    · by_cases tag : tagOf q = 3
      · simp only [p5_executeStep97, room, if_false, tag, if_true, mem_support_bind_iff,
          mem_support_pure_iff] at run
        obtain ⟨_, _, rfl⟩ := run
        rcases hit with ⟨r, mem, secret⟩ | flags
        · exact Or.inl ⟨r, List.mem_cons_of_mem _ mem, secret⟩
        · exact Or.inr flags
      · simp only [p5_executeStep97, room, tag, if_false, mem_support_bind_iff,
          mem_support_pure_iff] at run
        obtain ⟨next, step, rfl⟩ := run
        rcases hit with ⟨r, mem, secret⟩ | bad
        · exact Or.inl ⟨r, List.mem_cons_of_mem _ mem, secret⟩
        · change b.2 = true at bad
          rw [show b = (b.1, true) from Prod.ext rfl bad] at step
          exact Or.inr (sticky _ _ _ _ next step)
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [p5_executeStep97, cap, if_true, mem_support_pure_iff] at run
      subst out; exact hit
    · simp only [p5_executeStep97, cap, if_false, mem_support_bind_iff] at run
      obtain ⟨row, _, next, step, tail⟩ := run
      have preserved : (∃ q ∈ s.trace, Security.SecretRequest t.key q) ∨ next.2.2 = true := by
        rcases hit with secret | bad
        · exact Or.inl secret
        · change b.2 = true at bad
          rw [show b = (b.1, true) from Prod.ext rfl bad] at step
          exact Or.inr (sticky _ _ _ _ next step)
      split at tail <;> rw [mem_support_pure_iff] at tail <;> subst out <;> exact preserved

theorem p5_run97_hit {α : Type} (t : Tables) (p : OracleComp GameSpec α)
    (s : P5MState) (hit : p5_Hit97 t s) (out : Option α × P5MState)
    (run : out ∈ support ((p5_executeRun97 tgt) t p s)) : p5_Hit97 t out.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [p5_executeRun97, construct_pure, mem_support_pure_iff] at run
    subst out; exact hit
  | query_bind q k ih =>
    simp only [p5_executeRun97, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨answer, next⟩, step, tail⟩ := run
    have marked := p5_step97_hit t q s hit _ step
    cases answer with
    | none => rw [mem_support_pure_iff] at tail; subst out; exact marked
    | some x => exact ih x next marked tail

theorem p5_run97_one {α : Type} (t : Tables) (p : OracleComp GameSpec α)
    (P : α → GameLog → Prop) (s : P5MState) (hit : p5_Hit97 t s) :
    Pr[p5_Win97 t P | (p5_executeRun97 tgt) t p s] = 1 := by
  classical
  rw [← SecCoverage.mean_indicator]
  refine (expectedValue_congr_of_support (fun out run => ?_)).trans (SecCoverage.mean_const _ _)
  rw [if_pos (show p5_Win97 t P out from Or.inr (p5_run97_hit t p s hit out run))]

/-- The comparison invariant of the pending game: `DigestMemo97`, an empty early tape, and installed rows that
agree with their opened blocks on the active cells. -/
structure P5Inv97 (tgt : Nat → Nat) (t : Tables) (memo : QueryCache HashSpec) (d : State97 Salt) :
    Prop where
  dm : Salt97Laws.DigestMemo97 tgt t.key memo d
  pending : d.early = []
  rows : ∀ m r, d.base.signed m = some r → ∃ u a, d.walk m = some (u, a) ∧ r.1 = u.1 ∧
    SecAdvance.stop tgt r = SecAdvance.stop tgt u ∧
    ∀ c : SecAdvance.Counter, ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true →
      r.2 c = (blockRow tgt u a).2 c

variable (tgt) in
def p5_Cmp97 {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q : Nat)
    (p : OracleComp GameSpec α) : Prop :=
  ∀ (memo : QueryCache HashSpec) (d : State97 Salt) (u : Nat) (s : BlindGameState),
    P5Inv97 tgt t memo d → (∀ q ∉ t.queries, memo q = none) →
    SecBlindGame.Coherent decode t.low t.residual s.circuit → u + s.remaining = Q →
    Pr[CutWin P Q | eagerRun t memo p u s] ≤
      Pr[p5_Win97 t P | (p5_executeRun97 tgt) t p (s, d, (s.circuit.seen, false))]

theorem p5_memo97_inside (t : Tables) (memo : QueryCache HashSpec) (d d' : State97 Salt)
    (dm : Salt97Laws.DigestMemo97 tgt t.key memo d) (inside : ∀ q ∉ t.queries, memo q = none)
    (hcache : ∀ q' ∉ t.queries, d'.base.cache q' = d.base.cache q') :
    ∀ q' ∉ t.queries, Salt97Laws.memo97 tgt t.key memo d' q' = none := by
  classical
  intro q' hq'
  by_cases tag' : tagOf q' = 3
  · have hd : d.base.cache q' = none := by
      have h0 := dm.digest q' tag'
      rw [inside q' hq'] at h0
      unfold Salt97Laws.blockView at h0
      cases hc : d.base.cache q' with
      | none => rfl
      | some y => rw [hc, Option.some_or] at h0; cases h0
    have hco : cellOf q' = none := by
      rcases h : cellOf q' with _ | ⟨m, x⟩
      · rfl
      · exact absurd (Salt97Laws.p5_cellOf_spec q' m x h ▸ Salt97Laws.p5_cell_mem t.all m x) hq'
    simp only [Salt97Laws.memo97, if_pos tag', Salt97Laws.blockView, hcache q' hq', hd, hco, Option.none_or]
  · have hex : ¬ ∃ m, reqPrfMsg (skPrfOf t.key) m = q' := by
      rintro ⟨m, rfl⟩; exact hq' (Salt97Laws.p5_prf_mem t.all t.key m)
    simp only [Salt97Laws.memo97, if_neg tag', dif_neg hex]
    exact inside q' hq'

theorem p5_raw97_inv (t : Tables) (memo : QueryCache HashSpec) (d : State97 Salt) (q : Query)
    (inv : P5Inv97 tgt t memo d) (inside : ∀ q ∉ t.queries, memo q = none) (tag : tagOf q = 3)
    (covered : q ∈ t.queries) (x : BitVec 256 × State97 Salt) (ran : x ∈ support (raw97 tgt q d)) :
    P5Inv97 tgt t (Salt97Laws.memo97 tgt t.key memo x.2) x.2 ∧
      ∀ q' ∉ t.queries, Salt97Laws.memo97 tgt t.key memo x.2 q' = none := by
  classical
  obtain ⟨⟨M', dm'⟩, hsig, hcache, hwalk, hearly⟩ :=
    Salt97Laws.p5_raw97_dm t.key memo d inv.dm inv.pending q tag x ran
  refine ⟨⟨Salt97Laws.p5_dm_memo97 t.key memo M' x.2 dm', by rw [hearly]; exact inv.pending, fun m r hr => ?_⟩,
    p5_memo97_inside t memo d x.2 inv.dm inside (fun q' hq' => hcache q' (fun h => hq' (h ▸ covered)))⟩
  rw [hsig] at hr
  obtain ⟨u, a, hw, h1, h2, h3⟩ := inv.rows m r hr
  exact ⟨u, a, by rw [hwalk m (by rw [hw]; exact Option.some_ne_none _), hw], h1, h2, h3⟩

theorem p5_sign97_inv (t : Tables) (memo : QueryCache HashSpec) (d : State97 Salt) (m : Message)
    (inv : P5Inv97 tgt t memo d) (inside : ∀ q ∉ t.queries, memo q = none) (unsigned : d.base.signed m = none)
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256)) (ran : out ∈ support (sign97 tgt d m [])) :
    P5Inv97 tgt t (Salt97Laws.memo97 tgt t.key memo out.2.1) out.2.1 ∧
      (∀ q' ∉ t.queries, Salt97Laws.memo97 tgt t.key memo out.2.1 q' = none) ∧
      out.2.1.base.signed m = some out.1 := by
  classical
  obtain ⟨⟨M', dm'⟩, ⟨u, a, hw, h1, h2, h3⟩, hsig, hwalk, hcache, hearly⟩ :=
    Salt97Laws.p5_sign97_dm t.key memo d inv.dm m unsigned out ran
  refine ⟨⟨Salt97Laws.p5_dm_memo97 t.key memo M' out.2.1 dm', by rw [hearly]; exact inv.pending,
    fun m' r hr => ?_⟩,
    p5_memo97_inside t memo d out.2.1 inv.dm inside (fun q' hq' => hcache q' (fun c hc => hq' (hc ▸
      (Salt97Laws.p5_cell_mem t.all m _ : SecAdvance.cellQuery m out.1.1 c ∈ t.queries)))),
    by rw [hsig]; simp only [Function.update_self]⟩
  rw [hsig] at hr
  by_cases hm : m' = m
  · subst hm
    rw [Function.update_self] at hr
    obtain rfl := Option.some.inj hr
    exact ⟨u, a, hw, h1, h2, h3⟩
  · rw [Function.update_of_ne hm] at hr
    obtain ⟨u', a', hw', h1', h2', h3'⟩ := inv.rows m' r hr
    exact ⟨u', a', by rw [hwalk m' hm]; exact hw', h1', h2', h3'⟩

theorem p5_f5State (t : Tables) (memo : QueryCache HashSpec) (d : State97 Salt)
    (inv : P5Inv97 tgt t memo d) :
    ∃ d5 : SecAdvance.State, DigestMemo t.key memo d5 ∧ (SecAdvance.Coherent tgt) d5 ∧
      ∀ m r, d.base.signed m = some r → d5.signed m = some r := by
  classical
  let sig : Message → Option Row := fun m =>
    match d.base.signed m with
    | some r => some r
    | none => (d.walk m).map fun ua => blockRow tgt ua.1 ua.2
  refine ⟨⟨memo, sig⟩, ⟨fun q _ => rfl, fun m => ?_⟩, fun m r hr c hc => ?_, fun m r h => ?_⟩
  · rw [inv.dm.prf m]
    change (d.walk m).map (fun ua => ua.1.1) = (sig m).map Prod.fst
    cases hs : d.base.signed m with
    | some r =>
      obtain ⟨u, a, hw, h1, -, -⟩ := inv.rows m r hs
      simp only [sig, hs, hw, Option.map_some, h1]
    | none =>
      simp only [sig, hs, Option.map_map]
      congr 1
      funext ua
      exact (Salt97Laws.p5_blockRow_fst ua.1 ua.2).symm
  · change memo (SecAdvance.digestQuery m r c) = some (r.2 c)
    have hact_of : ∀ u : SecAdvance.Row, SecAdvance.stop tgt r = SecAdvance.stop tgt u →
        ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true := by
      intro u hu
      rw [← hu]; exact (Salt97Laws.p5_active_iff r c).mp hc
    change sig m = some r at hr
    cases hs : d.base.signed m with
    | some r0 =>
      have hr0 : r = r0 := by simp only [sig, hs] at hr; exact (Option.some.inj hr).symm
      subst hr0
      obtain ⟨u, a, hw, h1, h2, h3⟩ := inv.rows m r hs
      have hact := hact_of u h2
      have hq : SecAdvance.digestQuery m r c = SecAdvance.cellQuery m u.1 c := by
        unfold SecAdvance.digestQuery; rw [h1]
      rw [hq, inv.dm.digest _ (SecAdvance.tagOf_cellQuery ..),
        Salt97Laws.p5_blockView_active d memo t.key inv.dm m u a hw c hact, h3 c hact]
    | none =>
      simp only [sig, hs] at hr
      cases hw : d.walk m with
      | none => rw [hw] at hr; cases hr
      | some ua =>
        obtain ⟨u, a⟩ := ua
        rw [hw] at hr
        simp only [Option.map_some, Option.some.injEq] at hr
        subst hr
        have ha := inv.dm.pending_acc m u a hw
        have hact := hact_of u (Salt97Laws.p5_stop_blockRow u a ha)
        have hq : SecAdvance.digestQuery m (blockRow tgt u a) c = SecAdvance.cellQuery m u.1 c := by
          unfold SecAdvance.digestQuery; rw [Salt97Laws.p5_blockRow_fst]
        rw [hq, inv.dm.digest _ (SecAdvance.tagOf_cellQuery ..),
          Salt97Laws.p5_blockView_active d memo t.key inv.dm m u a hw c hact]
  · change sig m = some r
    simp only [sig, h]

theorem p5_compare_digest97 {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindGameState) (d : State97 Salt) (memo : QueryCache HashSpec)
    (q : Query) (k : BitVec 256 → OracleComp GameSpec α)
    (inv : P5Inv97 tgt t memo d) (inside : ∀ q ∉ t.queries, memo q = none)
    (valid : SecBlindGame.Coherent decode t.low t.residual s.circuit)
    (budget : u + s.remaining = Q) (room : s.remaining ≠ 0)
    (tag : tagOf q = 3) (covered : q ∈ t.queries) (ih : ∀ x, (p5_Cmp97 tgt) t P Q (k x)) :
    Pr[CutWin P Q | eagerRun t memo (GameSpec.query (.inl (.inr q)) >>= k) u s] ≤
      Pr[p5_Win97 t P | (p5_executeRun97 tgt) t (GameSpec.query (.inl (.inr q)) >>= k)
        (s, d, (s.circuit.seen, false))] := by
  classical
  let next : BlindGameState := {s with remaining := s.remaining - 1, trace := q :: s.trace}
  have total : u + 1 + next.remaining = Q := by dsimp [next]; omega
  let run (x : BitVec 256) (h : Hash) := idealRun h t.key (k x) (u + 1) next.log next.trace
  change Pr[CutWin P Q | ($ᵗ Words t.queries) >>= fun w =>
    run (t.complete memo w q) (t.complete memo w)] ≤ _
  simp only [Tables.complete]
  rw [← probEvent_evalSPMF, Salt97Laws.raw_step97 t.key t.base t.queries t.all memo d inv.dm inv.pending q
    covered tag run, probEvent_evalSPMF]
  simp only [p5_executeRun97, construct_query_bind, p5_executeStep97, room, tag, if_false, if_true,
    bind_assoc, pure_bind]
  rw [probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
  apply expectedValue_mono_of_support
  intro x onSupport
  obtain ⟨inv', inside'⟩ := p5_raw97_inv t memo d q inv inside tag covered x onSupport
  exact ih x.1 _ x.2 _ next inv' inside' valid total

open private request_fixed from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem p5_compare_ordinary97 {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindGameState) (d : State97 Salt) (memo : QueryCache HashSpec)
    (q : Query) (k : BitVec 256 → OracleComp GameSpec α)
    (inv : P5Inv97 tgt t memo d) (inside : ∀ q ∉ t.queries, memo q = none)
    (valid : SecBlindGame.Coherent decode t.low t.residual s.circuit)
    (budget : u + s.remaining = Q) (room : s.remaining ≠ 0) (tag : tagOf q ≠ 3)
    (ih : ∀ x, (p5_Cmp97 tgt) t P Q (k x)) :
    Pr[CutWin P Q | eagerRun t memo (GameSpec.query (.inl (.inr q)) >>= k) u s] ≤
      Pr[p5_Win97 t P | (p5_executeRun97 tgt) t (GameSpec.query (.inl (.inr q)) >>= k)
        (s, d, (s.circuit.seen, false))] := by
  obtain ⟨out, step⟩ := request_fixed decode t.low t.high t.residual q s.circuit false
  let next : BlindGameState :=
    {s with circuit := out.1.2, remaining := s.remaining - 1, trace := q :: s.trace}
  have rhs : (p5_executeRun97 tgt) t (GameSpec.query (.inl (.inr q)) >>= k)
      (s, d, (s.circuit.seen, false)) =
        (p5_executeRun97 tgt) t (k out.1.1) (next, d, out.2) := by
    simp only [p5_executeRun97, construct_query_bind, p5_executeStep97, room, tag, if_false, step, pure_bind]
    rfl
  rw [rhs]
  by_cases secret : Security.SecretRequest t.key q
  · rw [p5_run97_one t _ P _ (Or.inl ⟨q, List.mem_cons_self .., secret⟩)]
    exact probEvent_le_one
  cases bad : out.2.2
  · have ran : out ∈ support ((simulateQ (BlindCore.fixedMonitor t.low t.residual)
        (SecBlindGame.request decode t.high q s.circuit)).run (s.circuit.seen, false)) := by
      rw [step, mem_support_pure_iff]
    obtain ⟨_, value, seen, invariant, _⟩ :=
      SecBlindGame.request_agrees decode t.low t.high t.residual q s.circuit false valid out ran bad
    have answer (w : Words t.queries) : t.complete memo w q = out.1.1 := by
      rw [value, Tables.complete, digestHash, if_neg (fun reg => reg.elim tag (fun hp => secret (Or.inr hp)))]
      exact seededReference_outside_seed t.key t.queries t.all t.seeds t.rows t.ordinary q
        (fun h => secret (Or.inl h))
    have flag : out.2 = (next.circuit.seen, false) := Prod.ext seen bad
    rw [flag]
    simp only [eagerRun, idealRun, construct_query_bind, idealAnswer, pure_bind, idealCost, addLog,
      addTrace, answer]
    exact ih out.1.1 memo d (u + 1) next inv inside invariant (by dsimp [next]; omega)
  · rw [p5_run97_one t _ P _ (Or.inr bad)]
    exact probEvent_le_one

variable (tgt) in
noncomputable def p5_signBlind97 {α : Type} (t : Tables) (s : BlindGameState)
    (d : State97 Salt) (m : Message) (k : Option (Bytes SIG_BYTES) → OracleComp GameSpec α)
    (row : Row) : ProbComp (Option α × P5MState) := do
  let x ← ((simulateQ (BlindCore.fixedMonitor t.low t.residual)
    ((openSign tgt) row s.circuit)).run (s.circuit.seen, false))
  if x.1.2.1 > s.remaining then
    return (none, {s with circuit := x.1.2.2}, d, x.2)
  (p5_executeRun97 tgt) t (k x.1.1) (signNext s m x.1.1 x.1.2.1 x.1.2.2, d, x.2)

theorem p5_compare_sign_row97 {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindGameState) (d : State97 Salt) (memo : QueryCache HashSpec)
    (m : Message) (k : Option (Bytes SIG_BYTES) → OracleComp GameSpec α) (row : Row)
    (inv : P5Inv97 tgt t memo d) (inside : ∀ q ∉ t.queries, memo q = none)
    (valid : SecBlindGame.Coherent decode t.low t.residual s.circuit)
    (budget : u + s.remaining = Q) (assigned : d.base.signed m = some row)
    (htgt : tgt = gcTgtF t.base (skSeedOf t.key))
    (ih : ∀ x, (p5_Cmp97 tgt) t P Q (k x)) :
    Pr[CutWin P Q | ($ᵗ Words t.queries) >>= fun w => signIdeal t s u m k (t.complete memo w)] ≤
      Pr[p5_Win97 t P | (p5_signBlind97 tgt) t s d m k row] := by
  obtain ⟨d5, agrees5, coherent5, entry5⟩ := p5_f5State t memo d inv
  obtain ⟨next, invariant, step⟩ := openSign_fixed t.low t.residual row s.circuit false valid
  let reply := ((SecAdvance.stop tgt) row).bind (fun c =>
    (signatureReceipt t.low t.residual (decodeHMsg (row.2 (Fin.ofNat _ c)))
      (foldSalt (saltOf row.1) c)).map WireCodec.encodeSig)
  let cost := receiptCost ((SecAdvance.stop tgt) row) t.low t.residual
    (fun c => decodeHMsg (row.2 (Fin.ofNat _ c)))
  change _ = pure ((reply, cost, next), next.seen, false) at step
  have entry (w : Words t.queries) : Security.entries (t.complete memo w) .sign (t.key, m) =
      (reply, cost) := by
    obtain ⟨c, _, effect⟩ := mixed_openSign t.queries t.all t.key t.seeds t.rows t.ordinary w
      memo d5 m row agrees5 inside coherent5 (entry5 m row assigned) htgt s.circuit false valid
    change ((simulateQ (BlindCore.fixedMonitor t.low t.residual)
      ((openSign tgt) row s.circuit)).run (s.circuit.seen, false)) =
        pure (((signStructF (t.complete memo w) t.key m).map WireCodec.encodeSig,
          signCallsF (t.complete memo w) t.key m, c), c.seen, false) at effect
    have mem : ((reply, cost, next), next.seen, false) ∈ support
        ((simulateQ (BlindCore.fixedMonitor t.low t.residual) ((openSign tgt) row s.circuit)).run
          (s.circuit.seen, false)) := by rw [step, mem_support_pure_iff]
    rw [effect, mem_support_pure_iff] at mem
    exact (congrArg (fun z => (z.1.1, z.1.2.1)) mem).symm
  simp only [signIdeal, entry, p5_signBlind97, step, pure_bind]
  by_cases large : cost > s.remaining
  · simp only [probEvent_bind_eq_expectedValue, ideal_over_budget _ _ _ _ _ _ _ _ (by omega : Q < u + cost),
      SecCoverage.mean_const]
    exact zero_le
  · simp only [large, if_false]
    exact ih reply memo d (u + cost) (signNext s m reply cost next) inv inside invariant
      (by dsimp [signNext]; omega)

theorem p5_compare_sign97 {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindGameState) (d : State97 Salt) (memo : QueryCache HashSpec)
    (m : Message) (k : Option (Bytes SIG_BYTES) → OracleComp GameSpec α)
    (inv : P5Inv97 tgt t memo d) (inside : ∀ q ∉ t.queries, memo q = none)
    (valid : SecBlindGame.Coherent decode t.low t.residual s.circuit)
    (budget : u + s.remaining = Q) (htgt : tgt = gcTgtF t.base (skSeedOf t.key))
    (ih : ∀ x, (p5_Cmp97 tgt) t P Q (k x)) :
    Pr[CutWin P Q | eagerRun t memo (GameSpec.query (.inr m) >>= k) u s] ≤
      Pr[p5_Win97 t P | (p5_executeRun97 tgt) t (GameSpec.query (.inr m) >>= k)
        (s, d, (s.circuit.seen, false))] := by
  classical
  change Pr[CutWin P Q | ($ᵗ Words t.queries) >>= fun w => signIdeal t s u m k (t.complete memo w)] ≤ _
  by_cases cap : LIFETIME ≤ s.log.length
  · have zero (w : Words t.queries) : Pr[CutWin P Q | signIdeal t s u m k (t.complete memo w)] = 0 := by
      unfold signIdeal
      apply ideal_over_lifetime
      simp only [List.length_cons]; omega
    rw [probEvent_bind_eq_expectedValue]
    simp only [zero, SecCoverage.mean_const]
    exact zero_le
  have rhs : (p5_executeRun97 tgt) t (GameSpec.query (.inr m) >>= k) (s, d, (s.circuit.seen, false)) =
      sign97 tgt d m [] >>= fun row => (p5_signBlind97 tgt) t s row.2.1 m k row.1 := by
    simp only [p5_executeRun97, construct_query_bind, p5_executeStep97, cap, if_false, bind_assoc,
      p5_signBlind97]
    apply bind_congr; intro row
    apply bind_congr; intro x
    split <;> simp only [pure_bind, signNext]
  rw [rhs]
  cases assigned : d.base.signed m with
  | some row =>
    have hs : sign97 tgt d m [] = pure (row, d, []) := by
      unfold sign97; rw [assigned]
    rw [hs, pure_bind]
    exact p5_compare_sign_row97 t P Q u s d memo m k row inv inside valid budget assigned htgt ih
  | none =>
    have law := Salt97Laws.sign_step97 t.key t.base t.queries t.all memo d inv.dm inv.pending m assigned
      (fun _ _ h => signIdeal t s u m k h)
    simp only [Tables.complete]
    rw [← probEvent_evalSPMF, law, probEvent_evalSPMF]
    rw [probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
    apply expectedValue_mono_of_support
    intro out ran
    obtain ⟨inv', inside', signed'⟩ := p5_sign97_inv t memo d m inv inside assigned out ran
    exact p5_compare_sign_row97 t P Q u s out.2.1 (Salt97Laws.memo97 tgt t.key memo out.2.1) m k out.1
      inv' inside' valid budget signed' htgt ih

theorem p5_run_compare97 {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q : Nat)
    (p : OracleComp GameSpec α) (cover : QueryCover t.queries p)
    (htgt : tgt = gcTgtF t.base (skSeedOf t.key)) :
    (p5_Cmp97 tgt) t P Q p := by
  classical
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro memo d u s inv inside valid budget
    simp only [eagerRun, idealRun, p5_executeRun97, construct_pure, probEvent_bind_eq_expectedValue,
      SecCoverage.mean_const, probEvent_pure]
    split
    · rename_i win
      rw [if_pos (show p5_Win97 t P _ from Or.inl ⟨x, rfl, win.2.2⟩)]
    · exact zero_le
  | query_bind q k ih =>
    simp only [QueryCover, construct_query_bind] at cover
    have tail (x : GameSpec.Range q) : (p5_Cmp97 tgt) t P Q (k x) := ih x (cover.2 x)
    intro memo d u s inv inside valid budget
    rcases q with (⟨coin | q⟩ | msg)
    · simp only [eagerRun, idealRun, p5_executeRun97, construct_query_bind, idealAnswer, idealCost,
        addLog, addTrace, Nat.add_zero, p5_executeStep97, bind_assoc, pure_bind]
      rw [← probEvent_evalSPMF, evalSPMF_bind_bind_swap, probEvent_evalSPMF,
        probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
      exact expectedValue_mono _ (fun x => tail x memo d u s inv inside valid budget)
    · by_cases room : s.remaining = 0
      · have zero (w : Words t.queries) : Pr[CutWin P Q |
            idealRun (t.complete memo w) t.key (k (t.complete memo w q)) (u + 1) s.log (q :: s.trace)] = 0 :=
          ideal_over_budget _ _ _ _ _ _ _ _ (by omega)
        change Pr[CutWin P Q | ($ᵗ Words t.queries) >>= fun w =>
          idealRun (t.complete memo w) t.key (k (t.complete memo w q)) (u + 1) s.log (q :: s.trace)] ≤ _
        rw [probEvent_bind_eq_expectedValue]
        simp only [zero, SecCoverage.mean_const]
        exact zero_le
      · by_cases tag : tagOf q = 3
        · exact p5_compare_digest97 t P Q u s d memo q k inv inside valid budget room tag cover.1 tail
        · exact p5_compare_ordinary97 t P Q u s d memo q k inv inside valid budget room tag tail
    · exact p5_compare_sign97 t P Q u s d memo msg k inv inside valid budget htgt tail

variable (tgt) in
noncomputable def p5_executeGame97 (t : Tables) (a : F5Adversary) (Q : Nat) :
    ProbComp (Option GameOutput × P5MState) :=
  let s := startState t.low Q
  (p5_executeRun97 tgt) t (queryGame a (packNode16 (merkleWords (t.low keygenRoot))))
    (s, init97 [] [], (s.circuit.seen, false))

theorem p5_inv_init (t : Tables) : P5Inv97 tgt t ∅ (init97 [] []) := by
  refine ⟨⟨fun q _ => ?_, fun m => rfl, fun m _ => ⟨rfl, fun x => rfl⟩, fun m ua k h => ?_, fun m _ => rfl,
    fun m u a c y h => ?_, fun m u a h => ?_, fun m x e h => ?_⟩, rfl, fun m r h => ?_⟩
  · unfold Salt97Laws.blockView
    rcases hq : cellOf q with _ | ⟨m, x⟩ <;> rfl
  all_goals simp [init97, SecAdvance.initial] at h

open private coherent_reveal from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem p5_plantedRun_compare97 (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (residual : Finset Query) (Q : Nat) (enough : KEYGEN_CALLS ≤ Q) :
    Pr[CutWin Won Q | plantedRun layout image a residual] ≤
      Pr[fun z => p5_Win97 z.1 Won z.2 |
        tableDraw layout image a residual >>= fun t => (fun out => (t, out)) <$>
          (p5_executeGame97 (tableTgt t.low)) t a Q] := by
  simp only [plantedRun, tableDraw, bind_assoc, pure_bind]
  simp only [probEvent_bind_eq_expectedValue]
  apply expectedValue_mono; intro sk
  apply expectedValue_mono; intro seeds
  apply expectedValue_mono; intro rows
  apply expectedValue_mono; intro ordinary
  let t : Tables :=
    ⟨commonQueries layout image a residual, structured_in_common layout image a residual,
      sk, seeds, rows, ordinary⟩
  let s := startState t.low Q
  let pk := packNode16 (merkleWords (t.low keygenRoot))
  let p := queryGame a pk
  have key (w : Words t.queries) : keygenF (t.complete ∅ w) t.key = pk :=
    mixed_keygen sk t.queries t.all seeds rows ordinary w
  have valid : SecBlindGame.Coherent decode t.low t.residual s.circuit :=
    coherent_reveal (coherent_reveal (coherent_reveal
      (SecBlindGame.initial_coherent decode t.low t.residual) keygenRoot) (topSite7 0)) (topSite7 1)
  have total : KEYGEN_CALLS + s.remaining = Q := by
    change KEYGEN_CALLS + (Q - KEYGEN_CALLS) = Q; omega
  have inside : ∀ q ∉ t.queries, (∅ : QueryCache HashSpec) q = none :=
    fun q _ => QueryCache.empty_apply q
  have cover : QueryCover t.queries p := game_in_common layout image a residual pk
  have cmp := p5_run_compare97 t Won Q p cover
    ((gcTgtF_seededReference t.queries t.all t.key t.seeds t.rows t.ordinary).symm) ∅ (init97 [] [])
    KEYGEN_CALLS s (p5_inv_init t) inside valid total
  rw [probEvent_map]
  simpa only [eagerRun, p5_executeGame97, probEvent_bind_eq_expectedValue, Tables.complete,
    Tables.base, Tables.low, pk, p, t, s, startState, Function.comp_def, show ∀ w : Words t.queries, keygenF (digestHash sk
      (seededReference t.queries t.all sk seeds rows ordinary) (SecTransfer.extend t.queries ∅ w)) sk = pk
        from key] using cmp

end P5Exec

/-! ### P5: the execution is the flagged handler run, then the presampled observed game -/

section P5Obs

open SecPlanting (Words structuredQueries)
open SecFinalTransfer (Tracks FreshReads)
open Salt97.FlagStep Salt97.Sign97

set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false

variable {tgt : Nat → Nat}

variable (tgt) in
noncomputable def p5_combinedHandler97 (monitor : Monitor) :
    QueryImpl BlindGameSpec (StateT (State97 Salt × BindingState) ProbComp)
  | .inl q => fun (d, b) => do
    let x ← ((programmed97 tgt) q).run d
    pure (x.1, x.2, b)
  | .inr q => fun (d, b) => do
    let x ← (monitor q).run b
    pure (x.1, d, x.2)

variable (tgt) in
noncomputable def p5_combined97 {α : Type} (monitor : Monitor)
    (p : OracleComp BlindGameSpec α) (d : State97 Salt) (b : BindingState) :
    ProbComp (α × State97 Salt × BindingState) :=
  (simulateQ ((p5_combinedHandler97 tgt) monitor) p).run (d, b)

theorem p5_programmed97_coins {α : Type} (p : ProbComp α) (d : State97 Salt) :
    (simulateQ (programmed97 tgt) (liftM p : OracleComp SecAdvance.TapeSpec α)).run d =
      (fun x => (x, d)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp only [liftM_pure, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q k ih =>
    rw [liftM_bind]
    change (simulateQ (programmed97 tgt) (SecAdvance.TapeSpec.query (.inl (.inl q)) >>= fun x =>
      liftM (k x))).run d = _
    rw [run_simulateQ_query_bind, map_bind]
    simp only [programmed97, StateT.run, bind_map_left]
    exact bind_congr (fun x => ih x)

theorem p5_combined97_interleaved {α : Type} (monitor : Monitor)
    (p : OracleComp BlindGameSpec α) (d : State97 Salt) (b : BindingState) :
    (p5_combined97 tgt) monitor p d b =
      (fun (z : (α × BindingState) × State97 Salt) => (z.1.1, z.2, z.1.2)) <$>
        (simulateQ (programmed97 tgt) (interleaved monitor p b)).run d := by
  induction p using OracleComp.inductionOn generalizing d b with
  | pure x =>
    simp only [p5_combined97, interleaved, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q k ih =>
    let view (z : (α × BindingState) × State97 Salt) := (z.1.1, z.2, z.1.2)
    rw [p5_combined97, run_simulateQ_query_bind, interleaved, run_simulateQ_query_bind]
    cases q with
    | inl q =>
      change ((do
        let x ← ((programmed97 tgt) q).run d
        pure (x.1, x.2, b)) >>= fun x =>
          (p5_combined97 tgt) monitor (k x.1) x.2.1 x.2.2) =
        view <$> (simulateQ (programmed97 tgt) (SecAdvance.TapeSpec.query q >>= fun x =>
          interleaved monitor (k x) b)).run d
      rw [run_simulateQ_query_bind, map_bind]
      simp only [bind_assoc, pure_bind]
      exact bind_congr (fun x => ih x.1 x.2 b)
    | inr q =>
      change ((do let x ← (monitor q).run b; pure (x.1, d, x.2)) >>= fun x =>
        (p5_combined97 tgt) monitor (k x.1) x.2.1 x.2.2) =
        view <$> (simulateQ (programmed97 tgt)
          ((liftM ((monitor q).run b) : OracleComp SecAdvance.TapeSpec _) >>= fun x =>
            interleaved monitor (k x.1) x.2)).run d
      simp only [simulateQ_bind, StateT.run_bind, p5_programmed97_coins, bind_map_left,
        map_bind, bind_assoc, pure_bind]
      exact bind_congr (fun x => ih x.1 d x.2)

theorem p5_combined97_liftBlind {α : Type} (monitor : Monitor)
    (p : OracleComp (BlindCore.Blind Address) α) (d : State97 Salt) (b : BindingState) :
    (p5_combined97 tgt) monitor (liftBlind p) d b =
      (fun z : α × BindingState => (z.1, d, z.2)) <$> ((simulateQ monitor p).run b) := by
  induction p using OracleComp.inductionOn generalizing b with
  | pure x => simp only [liftBlind, p5_combined97, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q k ih =>
    simp only [liftBlind, simulateQ_bind, simulateQ_spec_query, p5_combined97, StateT.run_bind, map_bind]
    change ((((p5_combinedHandler97 tgt) monitor) (.inr q)).run (d, b) >>= fun z =>
      (p5_combined97 tgt) monitor (liftBlind (k z.1)) z.2.1 z.2.2) = _
    simp only [p5_combinedHandler97, StateT.run, bind_assoc, pure_bind]
    exact bind_congr fun z => ih z.1 z.2

theorem p5_combined97_bind {α β : Type} (monitor : Monitor) (p : OracleComp BlindGameSpec α)
    (k : α → OracleComp BlindGameSpec β) (d : State97 Salt) (b : BindingState) :
    (p5_combined97 tgt) monitor (p >>= k) d b =
      (p5_combined97 tgt) monitor p d b >>= fun z => (p5_combined97 tgt) monitor (k z.1) z.2.1 z.2.2 := by
  simp only [p5_combined97, simulateQ_bind, StateT.run_bind]

theorem p5_combined97_pure {α : Type} (monitor : Monitor) (x : α)
    (d : State97 Salt) (b : BindingState) :
    (p5_combined97 tgt) monitor (pure x) d b = pure (x, d, b) := by
  simp only [p5_combined97, simulateQ_pure, StateT.run_pure]

theorem p5_combined97_query (monitor : Monitor) (q : SecAdvance.TapeSpec.Domain)
    (d : State97 Salt) (b : BindingState) :
    (p5_combined97 tgt) monitor (BlindGameSpec.query (.inl q)) d b =
      (fun x : SecAdvance.TapeSpec.Range q × State97 Salt => (x.1, x.2, b)) <$>
        ((programmed97 tgt) q).run d := by
  simp only [p5_combined97, simulateQ_spec_query, p5_combinedHandler97, StateT.run, bind_assoc,
    pure_bind, map_eq_pure_bind]

theorem p5_executeStep97_combined (t : Tables) (q : GameSpec.Domain) (s : BlindGameState)
    (d : State97 Salt) (b : BindingState) :
    (p5_executeStep97 tgt) t q (s, d, b) =
      (fun (z : (Option (GameSpec.Range q) × BlindGameState) × State97 Salt × BindingState) =>
        (z.1.1, z.1.2, z.2)) <$>
      (p5_combined97 tgt) (BlindCore.fixedMonitor t.low t.residual) ((blindStep tgt) t.high q s) d b := by
  classical
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [p5_executeStep97, blindStep, p5_combined97_bind, p5_combined97_query, p5_combined97_pure,
      map_bind, bind_map_left, map_pure, programmed97, StateT.run]
    rfl
  · by_cases room : s.remaining = 0
    · simp only [p5_executeStep97, blindStep, room, if_true, p5_combined97_pure, map_pure]
    · by_cases tag : tagOf q = 3
      · simp only [p5_executeStep97, blindStep, room, tag, if_false, if_true, p5_combined97_bind,
          p5_combined97_query, p5_combined97_pure, map_bind, bind_map_left, map_pure, programmed97, StateT.run]
        rfl
      · simp only [p5_executeStep97, blindStep, room, tag, if_false, p5_combined97_bind,
          p5_combined97_liftBlind, p5_combined97_pure, map_bind, bind_map_left, map_pure]
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [p5_executeStep97, blindStep, cap, if_true, p5_combined97_pure, map_pure]
    · simp only [p5_executeStep97, blindStep, cap, if_false, p5_combined97_bind, p5_combined97_query,
        p5_combined97_liftBlind, map_bind, bind_map_left, programmed97, StateT.run]
      apply bind_congr; intro row
      apply bind_congr; intro x
      split <;> simp only [p5_combined97_pure, map_pure]

theorem p5_executeRun97_combined {α : Type} (t : Tables) (p : OracleComp GameSpec α)
    (s : BlindGameState) (d : State97 Salt) (b : BindingState) :
    (p5_executeRun97 tgt) t p (s, d, b) =
      (fun (z : (Option α × BlindGameState) × State97 Salt × BindingState) => (z.1.1, z.1.2, z.2)) <$>
        (p5_combined97 tgt) (BlindCore.fixedMonitor t.low t.residual) ((blindRun tgt) t.high p s) d b := by
  induction p using OracleComp.inductionOn generalizing s d b with
  | pure x => simp only [p5_executeRun97, blindRun, construct_pure, p5_combined97_pure, map_pure]
  | query_bind q k ih =>
    simp only [p5_executeRun97, blindRun, construct_query_bind, p5_executeStep97_combined, p5_combined97_bind,
      bind_map_left, map_bind]
    apply bind_congr
    rintro ⟨⟨answer, next⟩, d', b'⟩
    cases answer with
    | none => simp only [p5_combined97_pure, map_pure]
    | some x => exact ih x next d' b'

theorem p5_executeGame97_combined (t : Tables) (a : F5Adversary) (Q : Nat) :
    (p5_executeGame97 (tableTgt t.low)) t a Q =
      (fun z : (Option GameOutput × BlindGameState) × State97 Salt × BindingState => (z.1.1, z.1.2, z.2)) <$>
      (p5_combined97 (tableTgt t.low)) (BlindCore.fixedMonitor t.low t.residual) (blindGame t.high a Q)
        (init97 [] []) (fun _ => none, false) := by
  simp only [blindGame, p5_combined97_bind, p5_combined97_liftBlind, startReveals_fixed, map_pure, pure_bind,
    p5_executeGame97, p5_executeRun97_combined, tgtOfNodes_table]
  rfl

/-- The win / key / binding event on a game value. -/
def p5_WinV (sk : SecretKey) (v : (Option GameOutput × BlindGameState) × BindingState) : Prop :=
  (∃ x, v.1.1 = some x ∧ Won x v.1.2.log) ∨ (∃ q ∈ v.1.2.trace, Security.SecretRequest sk q) ∨ v.2.2 = true

/-- The pending flagged run has the value law of the presampled observed run (`tapeImpl97_nil`, `presample97`,
`observe97_run`). -/
theorem p5_value_law {α : Type} (p : OracleComp SecAdvance.TapeSpec α) :
    𝒮[Prod.fst <$> (simulateQ (programmed97 tgt) p).run (init97 [] [])] =
      𝒮[sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e =>
        (fun z : Observed97 α => z.value) <$> (observe97 tgt) (capHistory d e) p (init97 d e, d)] := by
  have nil := Salt97Laws.tapeImpl97_nil (tgt := tgt) p (init97 [] [])
  have pre := Salt97Laws.presample97 (tgt := tgt) p LIFETIME Salt97.EARLY_CAP
  have step1 : 𝒮[Prod.fst <$> (simulateQ (Salt97Laws.tapeImpl97 tgt) p).run (init97 [] [], [])] =
      𝒮[Prod.fst <$> (simulateQ (programmed97 tgt) p).run (init97 [] [])] := by
    rw [evalSPMF_map, nil, ← evalSPMF_map, Functor.map_map]
  have step2 : 𝒮[Prod.fst <$> (simulateQ (Salt97Laws.tapeImpl97 tgt) p).run (init97 [] [], [])] =
      𝒮[sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e =>
        Prod.fst <$> (simulateQ (Salt97Laws.tapeImpl97 tgt) p).run (init97 d e, d)] := by
    have h := congrArg (Functor.map Prod.fst) pre
    simp only [← evalSPMF_map, Functor.map_map, map_bind] at h
    exact h
  rw [← step1, step2]
  refine evalSPMF_bind_congr' _ fun d => evalSPMF_bind_congr' _ fun e => ?_
  have obs := Salt97Laws.observe97_run (tgt := tgt) (capHistory d e) p (init97 d e, d)
  have h := congrArg (Functor.map Prod.fst) obs
  simp only [← evalSPMF_map, Functor.map_map] at h
  exact h.symm

theorem p5_executeGame97_observed (t : Tables) (a : F5Adversary) (Q : Nat) :
    Pr[p5_Win97 t Won | (p5_executeGame97 (tableTgt t.low)) t a Q] =
      Pr[fun out : ObservedGame97 => p5_WinV t.key out.value |
        sampleEarly (tableTgt t.low) LIFETIME >>= fun d =>
          sampleEarly (tableTgt t.low) Salt97.EARLY_CAP >>= fun e =>
            (observe97 (tableTgt t.low)) (capHistory d e)
              (interleaved (BlindCore.fixedMonitor t.low t.residual) (blindGame t.high a Q) (fun _ => none, false))
              (init97 d e, d)] := by
  let P := interleaved (BlindCore.fixedMonitor t.low t.residual) (blindGame t.high a Q) (fun _ => none, false)
  have h1 : Pr[p5_Win97 t Won | (p5_executeGame97 (tableTgt t.low)) t a Q] =
      Pr[p5_WinV t.key | Prod.fst <$> (simulateQ (programmed97 (tableTgt t.low)) P).run (init97 [] [])] := by
    rw [p5_executeGame97_combined, p5_combined97_interleaved, Functor.map_map, probEvent_map, probEvent_map]
    rfl
  rw [h1, ← probEvent_evalSPMF, p5_value_law, probEvent_evalSPMF]
  simp only [← map_bind, probEvent_map]
  rfl

/-! ### P5: the fixed-table observed game as a compiled game, fresh residual reads -/

theorem p5_compiledGame97_fixed (g : BlindCore.Table Address) (r : Hash)
    (hi : SecBlindGame.HighTable Address) (a : F5Adversary) (Q : Nat) :
    (sampleEarly (tableTgt g) LIFETIME >>= fun d => sampleEarly (tableTgt g) Salt97.EARLY_CAP >>= fun e =>
      (observe97 (tableTgt g)) (capHistory d e)
        (interleaved (BlindCore.fixedMonitor g r) (blindGame hi a Q) (fun _ => none, false)) (init97 d e, d)) =
      moveMonitor97 <$> ((simulateQ (BlindCore.fixedMonitor g r) (compiledGame97 hi a Q)).run
        (fun _ => none, false)) := by
  simp only [compileTape97_law (tgt := tableTgt g) (BlindCore.fixedMonitor g r) (fun _ _ => rfl),
    compileTape97_blindGame, compiledGame97, simulateQ_bind, StateT.run_bind, startReveals_fixed, pure_bind,
    tgtOfNodes_table, monitor_coins (BlindCore.fixedMonitor g r) (fun _ _ => rfl), bind_map_left, map_bind]

theorem p5_compileTape97_tracks {α : Type} (history : List HMsgDecoded)
    (p : OracleComp BlindGameSpec α) (ts : TapeState97)
    (post : α → QueryCache HashSpec → Prop) (cache : QueryCache HashSpec)
    (tracked : GameTracks p post cache) :
    Tracks ((compileTape97 tgt) history p ts) (fun z c => post z.value c) cache := by
  induction p using OracleComp.inductionOn generalizing ts cache with
  | pure x => exact tracked
  | query_bind q k ih =>
    simp only [GameTracks, construct_query_bind] at tracked
    simp only [compileTape97, construct_query_bind]
    cases q with
    | inl q =>
      rw [tracks_bind]
      refine tracks_liftCoins _ _ _ (fun x => ?_)
      rw [map_eq_pure_bind, tracks_bind]
      exact tracks_mono _ _ _ _ (fun _ _ h => h) (ih x.1 x.2 _ (tracked x.1))
    | inr q =>
      simp only [Tracks, construct_query_bind]
      rcases q with (⟨⟨coin | r⟩ | access⟩ | ⟨r, target⟩)
      · exact fun x => ih x _ _ (tracked x)
      · exact ⟨tracked.1, fun x => ih x _ _ (tracked.2 x)⟩
      · exact fun x => ih x _ _ (tracked x)
      · exact ⟨tracked.1, fun x => ih x _ _ (tracked.2 x)⟩

theorem p5_compiledTail97_fresh (t : Nat → Nat) (hist : List HMsgDecoded)
    (hi : SecBlindGame.HighTable Address) (a : F5Adversary) (Q : Nat)
    (v : BitVec 256 × BitVec 256 × BitVec 256) (ts : TapeState97) :
    FreshReads (compiledTail97 t hist hi a Q v ts) ∅ := by
  have h := p5_compileTape97_tracks (tgt := t) hist ((blindRun (tgtOfNodes v.2.1 v.2.2)) hi
      (queryGame a (packNode16 (merkleWords v.1)))
      ⟨⟨startSeen v.1 v.2.1 v.2.2, ∅⟩, Q - KEYGEN_CALLS, [], []⟩) ts (fun _ _ => True) ∅
    (gameTracks_mono _ _ _ _ (fun _ _ _ => True.intro) (blindRun_tracks hi _ _))
  change Tracks (_ <$> _) (fun _ _ => True) ∅
  rw [map_eq_bind_pure_comp, tracks_bind]
  exact tracks_mono _ _ _ _ (fun _ _ _ => by simp only [Function.comp_apply, Tracks, construct_pure]) h

theorem p5_compiledGame97_fresh (hi : SecBlindGame.HighTable Address) (a : F5Adversary) (Q : Nat) :
    FreshReads (compiledGame97 hi a Q) ∅ := by
  change Tracks (startReveals >>= _) (fun _ _ => True) ∅
  simp only [startReveals, SecBlindGame.disclose, tracks_bind]
  intro root n0 n1
  refine tracks_liftCoins _ _ _ (fun d => ?_)
  refine tracks_liftCoins _ _ _ (fun e => ?_)
  exact p5_compiledTail97_fresh _ _ hi a Q _ _

end P5Obs

open private same_mean from ShrincsGolfCandidate.F5_2871.BlindCore

theorem transfer97 (layout : Layout) (image : Program → Riscv.Image) (a : F5Adversary) (Q : Nat)
    (enough : KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127) :
    Pr[CutWin Won Q | plantedRun layout image a (residualFootprint97 a Q)] ≤
      Pr[fun z => observedWin97 z ∨ observedKey97 z ∨ observedFlagLoss97 Salt97Laws.coverF z ∨ bindingFlag97 z |
        observedWithKey97 a Q] := by
  refine (p5_plantedRun_compare97 layout image a _ Q enough).trans ?_
  let E := commonQueries layout image a (residualFootprint97 a Q)
  let run (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address) (words : SecPlanting.Words E) :
      ProbComp ObservedGame97 :=
    sampleEarly (tableTgt g) LIFETIME >>= fun d => sampleEarly (tableTgt g) Salt97.EARLY_CAP >>= fun e =>
      (observe97 (tableTgt g)) (capHistory d e)
        (interleaved (BlindCore.fixedMonitor g (SecTransfer.extend E ∅ words)) (blindGame hi a Q)
          (fun _ => none, false)) (init97 d e, d)
  let draw (sk : SecretKey) : ProbComp (ObservedWorld97 × SecretKey) := do
    let g ← $ᵗ BlindCore.Table Address
    let hi : SecBlindGame.HighTable Address := fun _ => 0
    let word ← $ᵗ SecPlanting.Words E
    let out ← run g hi word
    pure ((out, g, hi), sk)
  let event (z : ObservedWorld97 × SecretKey) := observedWin97 z ∨ observedKey97 z ∨ bindingFlag97 z
  have mixed :
      Pr[fun z => p5_Win97 z.1 Won z.2 |
        tableDraw layout image a (residualFootprint97 a Q) >>= fun t => (fun out => (t, out)) <$>
          (p5_executeGame97 (tableTgt t.low)) t a Q] =
      Pr[event | ($ᵗ SecretKey) >>= draw] := by
    simp only [tableDraw, bind_assoc, pure_bind, probEvent_bind_eq_expectedValue]
    apply expectedValue_congr_of_support; intro sk _
    let k (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address) : ProbComp _ := do
      let words ← $ᵗ SecPlanting.Words E
      let out ← run g hi words
      pure ((out, g, hi), sk)
    have folded :
        expectedValue ($ᵗ SecPlanting.Words Address) (fun seeds =>
          expectedValue ($ᵗ SecPlanting.Words Address) (fun rows =>
            expectedValue ($ᵗ SecPlanting.Words E) (fun ordinary =>
              Pr[fun z => p5_Win97 z.1 Won z.2 |
                (fun out => (⟨E, structured_in_common layout image a _, sk, seeds, rows, ordinary⟩, out)) <$>
                  (p5_executeGame97 (tableTgt (Tables.low
                    ⟨E, structured_in_common layout image a _, sk, seeds, rows, ordinary⟩)))
                    ⟨E, structured_in_common layout image a _, sk, seeds, rows, ordinary⟩ a Q]))) =
        Pr[event | ($ᵗ SecPlanting.Words Address) >>= fun seeds =>
          ($ᵗ SecPlanting.Words Address) >>= fun rows => k (labels (lowHalf seeds) rows) (highHalf rows)] := by
      simp only [k, probEvent_bind_eq_expectedValue, probEvent_map]
      apply expectedValue_congr_of_support; intro seeds _
      apply expectedValue_congr_of_support; intro rows _
      apply expectedValue_congr_of_support; intro ordinary _
      let t : Tables := ⟨E, structured_in_common layout image a _, sk, seeds, rows, ordinary⟩
      change Pr[p5_Win97 t Won | (p5_executeGame97 (tableTgt t.low)) t a Q] = _
      rw [p5_executeGame97_observed t a Q, ← probEvent_bind_eq_expectedValue, ← map_eq_pure_bind, probEvent_map]
      rfl
    rw [folded, ← probEvent_evalSPMF, plantedLabels_law k, probEvent_evalSPMF]
  have eager (g : BlindCore.Table Address) :
      𝒮[($ᵗ SecPlanting.Words E) >>= fun w => run g (fun _ => 0) w] =
        𝒮[(sampleObservedGame97 (tableTgt g)) g (fun _ => 0) a Q] := by
    have fixed (words : SecPlanting.Words E) : run g (fun _ => 0) words =
        moveMonitor97 <$> ((simulateQ (BlindCore.fixedMonitor g (SecTransfer.extend E ∅ words))
          (compiledGame97 (fun _ => 0) a Q)).run (fun _ => none, false)) :=
      p5_compiledGame97_fixed g _ (fun _ => 0) a Q
    simp only [fixed, compiledGame97_law, ← map_bind, evalSPMF_map]
    exact congrArg (Functor.map moveMonitor97)
      (SecFinalTransfer.monitorEager g _ (fun _ => none, false) (p5_compiledGame97_fresh (fun _ => 0) a Q) E
        (compiledGame97_covered layout image a Q g (fun _ => 0))).symm
  rw [mixed]
  have swap := evalSPMF_bind_bind_swap ($ᵗ SecretKey) (sampleObservedWorld97 a Q)
    (fun sk world => pure (world, sk))
  have swapEvent : Pr[event | ($ᵗ SecretKey) >>= fun sk =>
      sampleObservedWorld97 a Q >>= fun world => pure (world, sk)] =
      Pr[event | observedWithKey97 a Q] := by
    simp only [observedWithKey97, map_eq_pure_bind]
    simpa only [probEvent_evalSPMF] using congrArg (fun law => Pr[event | law]) swap
  calc Pr[event | ($ᵗ SecretKey) >>= draw] = Pr[event | observedWithKey97 a Q] := by
        rw [← swapEvent]
        simp only [draw, sampleObservedWorld97, probEvent_bind_eq_expectedValue, bind_assoc, pure_bind]
        apply expectedValue_congr_of_support; intro sk _
        apply expectedValue_congr_of_support; intro g _
        rw [← SecCoverage.mean_bind]
        exact same_mean (eager g) _
    _ ≤ _ := probEvent_mono fun z _ h => by
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))

end ShrincsGolfCandidate.F5_2871.SecFinish
