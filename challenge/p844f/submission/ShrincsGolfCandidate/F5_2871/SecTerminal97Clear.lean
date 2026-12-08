import ShrincsGolfCandidate.F5_2871.SecMonitor97
import ShrincsGolfCandidate.F5_2871.Salt97.Laws
import ShrincsGolfCandidate.F5_2871.Salt97.SplitOneStep
import ShrincsGolfCandidate.F5_2871.Salt97.SplitCap

/-!
# SALT97 terminal analysis, part C: the clear lemma of the flagged observer

Counterpart of F5's `observed_terminal_clear` (`tapeObserve_clear_cache` + `terminal_clear`) on the flagged observer
`observe97`. A verified, fresh forgery whose `H_MSG` cell was read, with no coverage hit, no overflow and no `coverF`,
is impossible:
* a cached accepted answer covered by the cap set sits at an active cell of a signed message's installed row (F5's
  case: the forgery is the honest one), or it is the flagged early cell of an unsigned message;
* in the flagged case the exposure history (digest tape plus the early cells installed by signings,
  `exposureHistory97`) avoids that cell's index, so a covered flagged cell is exactly `coverF`.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec Wire SecCodec BgsCode
open SecAdvance (Row Active digestQuery)
open SecPlantedTransfer Extraction BgsCover
open SecObserve97 Salt97.FlagStep Salt97.Sign97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

set_option linter.constructorNameAsVariable false

variable {tgt : Nat → Nat}

/-- C3 on a tape state: `Salt97Laws.coverF z` is `coverFState z.state` (`coverF_iff`). -/
def coverFState (s : TapeState97) : Prop :=
  ∃ i e, s.1.early0[i]? = some e ∧ i < s.1.count ∧
    bgsCoveredList (earlyHistory s.1.digest0 ++ earlyHistory (s.1.early0.eraseIdx i)) (decodeHMsg e)

theorem coverF_iff (z : ObservedGame97) : Salt97Laws.coverF z ↔ coverFState z.state := Iff.rfl

/-- The early cells installed by signing flagged messages, decoded. -/
noncomputable def installedEarly97 (s : TapeState97) : List HMsgDecoded := by
  classical
  exact (Finset.univ.filter fun m : Message => (s.1.base.signed m).isSome).toList.filterMap fun m =>
    (s.1.flags m).map fun xe => decodeHMsg xe.2

/-- The exposure history of the terminal audit: the digest tape and the early cells installed by signings. -/
noncomputable def exposureHistory97 (s : TapeState97) : List HMsgDecoded :=
  earlyHistory s.1.digest0 ++ installedEarly97 s

/-! ## 1. The run invariant -/

/-- The run invariant of the clear lemma, on top of the `WalkInv`. -/
structure TermInv (tgt : Nat → Nat) (d e : List (BitVec 256)) (s : TapeState97) : Prop where
  walk : Salt97Laws.WalkInv tgt s.1
  coherent : SecAdvance.Coherent tgt s.1.base
  certified : ∀ q y, tagOf q = 3 → s.1.base.cache q = some y → CoveredAnswer tgt (capHistory d e) y →
    (∃ m row, s.1.base.signed m = some row ∧ ∃ c, (Active tgt) row c ∧ digestQuery m row c = q) ∨
    (∃ m x, s.1.base.signed m = none ∧ s.1.flags m = some (x, y) ∧ cell97 m x = q)
  digest0 : s.1.digest0 = d
  early0 : s.1.early0 = e
  early : s.1.early = e.drop s.1.count
  pendingAcc : ∀ m ua, s.1.walk m = some ua → hmsgAcceptT tgt ua.2 = true
  flagCell : ∀ m x y, s.1.flags m = some (x, y) → hmsgAcceptT tgt y = true ∧
    s.1.base.cache (cell97 m x) = some y ∧
    ∃ ua k, s.1.walk m = some ua ∧ SecAdvance.stop tgt ua.1 = some k ∧
      cell97 m x = SecAdvance.cellQuery m ua.1.1 (Fin.ofNat _ k)
  index : ∃ J : Message → ℕ, (∀ m x y, s.1.flags m = some (x, y) → J m < s.1.count ∧
      (s.1.count ≤ e.length → e[J m]? = some y)) ∧
    (∀ m m', s.1.flags m ≠ none → s.1.flags m' ≠ none → J m = J m' → m = m')
  tapeAcc : ∀ y ∈ s.2, hmsgAcceptT tgt y = true

theorem termInv_init (d e : List (BitVec 256)) (dAcc : ∀ y ∈ d, hmsgAcceptT tgt y = true) :
    TermInv tgt d e (init97 d e, d) where
  walk := Salt97Laws.walkInv_init d e
  coherent := SecAdvance.initial_coherent
  certified := by
    intro q y _ cached
    simp [init97, SecAdvance.initial] at cached
  digest0 := rfl
  early0 := rfl
  early := by simp [init97]
  pendingAcc := by
    intro m ua h
    simp [init97] at h
  flagCell := by
    intro m x y h
    simp [init97] at h
  index := ⟨fun _ => 0, by intro m x y h; simp [init97] at h, by intro m m' h; simp [init97] at h⟩
  tapeAcc := dAcc

/-! ## 2. The observer keeps the invariant while nothing is marked (port of `observe_clear_cache`) -/

/-! ### 2a. Shapes of the raw step -/

/-- A touch: only `walk` changes, by adding a message with an accepted pending value. -/
def Touched (tgt : Nat → Nat) (s s1 : State97 Salt) : Prop :=
  s1.base = s.base ∧ s1.early = s.early ∧ s1.flags = s.flags ∧ s1.count = s.count ∧ s1.digest0 = s.digest0 ∧
    s1.early0 = s.early0 ∧ (∀ m ua, s.walk m = some ua → s1.walk m = some ua) ∧
    (∀ m ua, s1.walk m = some ua → s.walk m = some ua ∨ hmsgAcceptT tgt ua.2 = true)

theorem touched_refl (s : State97 Salt) : Touched tgt s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => Or.inl h⟩

theorem touched_of_touch (s : State97 Salt) (m : Message) (p : (SecAdvance.Row × BitVec 256) × State97 Salt)
    (hp : p ∈ support (touch s m tgt)) : Touched tgt s p.2 := by
  obtain ⟨hb, he, hf, hc, hd, he0, hwm, hwo, hold, hnew⟩ := Salt97Laws.cap_touch_fields s m p hp
  refine ⟨hb, he, hf, hc, hd, he0, ?_, ?_⟩
  · intro m' ua hw
    by_cases hm : m' = m
    · subst hm
      rw [hold ua hw]
      exact hw
    · rw [hwo m' hm]
      exact hw
  · intro m' ua hw
    by_cases hm : m' = m
    · subst hm
      cases hs : s.walk m' with
      | some ua' =>
        left
        have hp' := hold ua' hs
        rw [hp'] at hw
        have hw' : s.walk m' = some ua := hw
        rw [hs] at hw'
        exact hw'
      | none =>
        right
        rw [hwm] at hw
        cases hw
        exact Salt97Laws.cap_drawAcc_acc _ (hnew hs)
    · left
      rw [← hwo m' hm]
      exact hw

/-- The cell step: a cached answer (fresh, rejected prefix, or fresh honest cell of a signed message), or an early hit. -/
theorem cellStep_cases (q : Query) (m : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256)
    (s1 : State97 Salt) (hw : s1.walk m = some ua) (hq : cell97 m x = q)
    (out : BitVec 256 × State97 Salt) (ran : out ∈ support (cellStep97 tgt q m x ua s1)) :
    out.2 = cacheIt s1 q out.1 ∨
    ∃ (k : Nat) (rest : List (BitVec 256)),
      SecAdvance.stop tgt ua.1 = some k ∧ SecAdvance.cellQuery m ua.1.1 (Fin.ofNat _ k) = q ∧
      s1.base.signed m = none ∧ ((s1.early = out.1 :: rest) ∨ (s1.early = [] ∧ rest = [] ∧ out.1 = ua.2)) ∧
      out.2 = flagIt s1 q m x out.1 rest := by
  unfold cellStep97 at ran
  cases hwk : walkIdx ua.1.1 x with
  | none =>
    rw [hwk] at ran
    dsimp only at ran
    rw [support_map] at ran
    obtain ⟨y, _, rfl⟩ := ran
    exact Or.inl rfl
  | some c =>
    rw [hwk] at ran
    dsimp only at ran
    have hxc : foldSalt (saltOf ua.1.1) c.val = x := Salt97Laws.cap_walkIdx_spec ua.1.1 x c hwk
    have hqc : SecAdvance.cellQuery m ua.1.1 c = q := by rw [Salt97Laws.cap_cellQuery, hxc, hq]
    cases hs : SecAdvance.stop tgt ua.1 with
    | none =>
      rw [hs] at ran
      dsimp only at ran
      rw [mem_support_pure_iff] at ran
      subst ran
      exact Or.inl rfl
    | some k =>
      rw [hs] at ran
      dsimp only at ran
      have hk25 : k < 2 ^ 25 := Salt97Laws.cap_stop_lt hs
      by_cases hlt : c.val < k
      · rw [if_pos hlt] at ran
        rw [mem_support_pure_iff] at ran
        subst ran
        exact Or.inl rfl
      · rw [if_neg hlt] at ran
        by_cases heq : c.val = k
        · rw [if_pos heq] at ran
          have hcK : (Fin.ofNat (2 ^ 25) k : SecAdvance.Counter) = c :=
            Fin.ext (by simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hk25, heq])
          have hqk : SecAdvance.cellQuery m ua.1.1 (Fin.ofNat _ k) = q := by rw [hcK]; exact hqc
          cases hsg : s1.base.signed m with
          | none =>
            rw [hsg] at ran
            dsimp only at ran
            cases he : s1.early with
            | cons e es =>
              rw [he] at ran
              dsimp only at ran
              rw [mem_support_pure_iff] at ran
              subst ran
              exact Or.inr ⟨k, es, rfl, hqk, rfl, Or.inl rfl, rfl⟩
            | nil =>
              rw [he] at ran
              dsimp only at ran
              rw [mem_support_pure_iff] at ran
              subst ran
              exact Or.inr ⟨k, [], rfl, hqk, rfl, Or.inr ⟨rfl, rfl, rfl⟩, rfl⟩
          | some r =>
            rw [hsg] at ran
            dsimp only at ran
            rw [support_map] at ran
            obtain ⟨y, _, rfl⟩ := ran
            exact Or.inl rfl
        · rw [if_neg heq] at ran
          rw [support_map] at ran
          obtain ⟨y, _, rfl⟩ := ran
          exact Or.inl rfl

/-- The raw step: a cache hit (no change), a cached answer, or an early hit, after a touch. -/
theorem raw97_cases (q : Query) (s : State97 Salt) (out : BitVec 256 × State97 Salt)
    (ran : out ∈ support (raw97 tgt q s)) :
    (s.base.cache q = some out.1 ∧ out.2 = s) ∨
    (s.base.cache q = none ∧ ∃ s1 : State97 Salt, Touched tgt s s1 ∧
      (out.2 = cacheIt s1 q out.1 ∨
       ∃ (m : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256) (k : Nat) (rest : List (BitVec 256)),
         s1.walk m = some ua ∧ SecAdvance.stop tgt ua.1 = some k ∧
         SecAdvance.cellQuery m ua.1.1 (Fin.ofNat _ k) = q ∧ cell97 m x = q ∧ s1.base.signed m = none ∧
         ((s1.early = out.1 :: rest) ∨ (s1.early = [] ∧ rest = [] ∧ out.1 = ua.2)) ∧
         out.2 = flagIt s1 q m x out.1 rest)) := by
  unfold raw97 at ran
  cases hc : s.base.cache q with
  | some y =>
    rw [hc] at ran
    dsimp only at ran
    rw [mem_support_pure_iff] at ran
    subst ran
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    rw [hc] at ran
    dsimp only at ran
    refine Or.inr ⟨rfl, ?_⟩
    cases hq : cellOf q with
    | none =>
      rw [hq] at ran
      dsimp only at ran
      rw [support_map] at ran
      obtain ⟨y, _, rfl⟩ := ran
      exact ⟨s, touched_refl s, Or.inl rfl⟩
    | some mx =>
      rw [hq] at ran
      dsimp only at ran
      rw [mem_support_bind_iff] at ran
      obtain ⟨p, hp, ran⟩ := ran
      have ht := touched_of_touch s mx.1 p hp
      obtain ⟨-, -, -, -, -, -, hwm, -, -, -⟩ := Salt97Laws.cap_touch_fields s mx.1 p hp
      have hqm := Salt97Laws.cap_cellOf_spec q mx.1 mx.2 hq
      refine ⟨p.2, ht, ?_⟩
      rcases cellStep_cases q mx.1 mx.2 p.1 p.2 hwm hqm out ran with h | ⟨k, rest, hk, hqk, hsg, hearly, hout⟩
      · exact Or.inl h
      · exact Or.inr ⟨mx.1, mx.2, p.1, k, rest, hwm, hk, hqk, hqm, hsg, hearly, hout⟩

/-! ### 2b. The raw step keeps the invariant when it is not marked -/

theorem coherent_cacheQuery {b : SecAdvance.State} (h : SecAdvance.Coherent tgt b) (q : Query) (y : BitVec 256)
    (miss : b.cache q = none) : SecAdvance.Coherent tgt { b with cache := b.cache.cacheQuery q y } := by
  intro m r hr c hc
  have hold := h m r hr c hc
  have hne : digestQuery m r c ≠ q := by
    intro heq
    rw [heq, miss] at hold
    cases hold
  show (b.cache.cacheQuery q y) (digestQuery m r c) = some (r.2 c)
  rw [QueryCache.cacheQuery_of_ne _ _ hne]
  exact hold

theorem termInv_raw (d e : List (BitVec 256)) (eAcc : ∀ y ∈ e, hmsgAcceptT tgt y = true) (q : Query)
    (s : TapeState97) (inv : TermInv tgt d e s) (out : BitVec 256 × State97 Salt)
    (ran : out ∈ support (raw97 tgt q s.1))
    (unmarked : ¬ (s.1.base.cache q = none ∧ out.2.count = s.1.count ∧
      CoveredAnswer tgt (capHistory d e) out.1)) :
    TermInv tgt d e (out.2, s.2) ∧ (∃ v, out.2.base.cache q = some v) ∧
      (∀ q' v, s.1.base.cache q' = some v → ∃ v', out.2.base.cache q' = some v') := by
  have hwalk := Salt97Laws.walkInv_raw97 q s.1 inv.walk out ran
  rcases raw97_cases q s.1 out ran with ⟨hhit, hout⟩ | ⟨hmiss, s1, ht, hcase⟩
  · have hs : (out.2, s.2) = s := by rw [hout]
    rw [hs]
    exact ⟨inv, ⟨out.1, by rw [hout]; exact hhit⟩, fun q' v h => ⟨v, by rw [hout]; exact h⟩⟩
  obtain ⟨hb, he, hf, hc, hd, he0, hpersist, hnew⟩ := ht
  have hpend1 : ∀ m ua, s1.walk m = some ua → hmsgAcceptT tgt ua.2 = true := by
    intro m ua h
    rcases hnew m ua h with h1 | h1
    · exact inv.pendingAcc m ua h1
    · exact h1
  have hmiss1 : s1.base.cache q = none := by rw [hb]; exact hmiss
  rcases hcase with hout | ⟨m, x, ua, k, rest, hw1, hk, hqk, hq, hsg, hearly, hout⟩
  · -- a cached answer
    have hcache : out.2.base.cache = s.1.base.cache.cacheQuery q out.1 := by rw [hout, ← hb]; rfl
    have hsigned : out.2.base.signed = s.1.base.signed := by rw [hout, ← hb]; rfl
    have hflags : out.2.flags = s.1.flags := by rw [hout, ← hf]; rfl
    have hcount : out.2.count = s.1.count := by rw [hout, ← hc]; rfl
    have hwalkeq : out.2.walk = s1.walk := by rw [hout]; rfl
    have hnotcov : ¬ CoveredAnswer tgt (capHistory d e) out.1 := fun hcov => unmarked ⟨hmiss, hcount, hcov⟩
    have hbase : out.2.base = { s.1.base with cache := s.1.base.cache.cacheQuery q out.1 } := by
      rw [hout, ← hb]; rfl
    refine ⟨⟨hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inv.tapeAcc⟩, ⟨out.1, ?_⟩, ?_⟩
    · show SecAdvance.Coherent tgt out.2.base
      rw [hbase]
      exact coherent_cacheQuery inv.coherent q out.1 hmiss
    · intro q' y' tag' cached' cov'
      change out.2.base.cache q' = some y' at cached'
      rw [hcache] at cached'
      by_cases hqq : q' = q
      · subst hqq
        rw [QueryCache.cacheQuery_self] at cached'
        cases cached'
        exact absurd cov' hnotcov
      · rw [QueryCache.cacheQuery_of_ne _ _ hqq] at cached'
        rcases inv.certified q' y' tag' cached' cov' with ⟨m, row, hr, c, hac, hdq⟩ | ⟨m, x, hu, hfl, hcq⟩
        · exact Or.inl ⟨m, row, by change out.2.base.signed m = _; rw [hsigned]; exact hr, c, hac, hdq⟩
        · exact Or.inr ⟨m, x, by change out.2.base.signed m = _; rw [hsigned]; exact hu,
            by change out.2.flags m = _; rw [hflags]; exact hfl, hcq⟩
    · show out.2.digest0 = d
      rw [hout, ← inv.digest0, ← hd]
      rfl
    · show out.2.early0 = e
      rw [hout, ← inv.early0, ← he0]
      rfl
    · show out.2.early = e.drop out.2.count
      rw [hcount, ← inv.early, ← he, hout]
      rfl
    · intro m ua h
      change out.2.walk m = some ua at h
      rw [hwalkeq] at h
      exact hpend1 m ua h
    · intro m x y h
      change out.2.flags m = some (x, y) at h
      rw [hflags] at h
      obtain ⟨hacc, hcell, ua, k, hw, hk, hqk⟩ := inv.flagCell m x y h
      have hne : cell97 m x ≠ q := by
        intro heq
        rw [heq, hmiss] at hcell
        cases hcell
      refine ⟨hacc, ?_, ua, k, ?_, hk, hqk⟩
      · change out.2.base.cache (cell97 m x) = some y
        rw [hcache, QueryCache.cacheQuery_of_ne _ _ hne]
        exact hcell
      · change out.2.walk m = some ua
        rw [hwalkeq]
        exact hpersist m ua hw
    · obtain ⟨J, hJ, hinj⟩ := inv.index
      refine ⟨J, ?_, ?_⟩
      · intro m x y h
        change out.2.flags m = some (x, y) at h
        change J m < out.2.count ∧ (out.2.count ≤ e.length → e[J m]? = some y)
        rw [hflags] at h
        rw [hcount]
        exact hJ m x y h
      · intro m m' h1 h2 hJm
        change out.2.flags m ≠ none at h1
        change out.2.flags m' ≠ none at h2
        rw [hflags] at h1 h2
        exact hinj m m' h1 h2 hJm
    · rw [hcache, QueryCache.cacheQuery_self]
    · intro q' v h
      by_cases hqq : q' = q
      · subst hqq
        rw [hmiss] at h
        cases h
      · exact ⟨v, by rw [hcache, QueryCache.cacheQuery_of_ne _ _ hqq]; exact h⟩
  · -- an early hit
    have hcache : out.2.base.cache = s.1.base.cache.cacheQuery q out.1 := by rw [hout, ← hb]; rfl
    have hsigned : out.2.base.signed = s.1.base.signed := by rw [hout, ← hb]; rfl
    have hflags : out.2.flags = Function.update s.1.flags m (some (x, out.1)) := by rw [hout, ← hf]; rfl
    have hcount : out.2.count = s.1.count + 1 := by rw [hout, ← hc]; rfl
    have hearly' : out.2.early = rest := by rw [hout]; rfl
    have hwalkeq : out.2.walk = s1.walk := by rw [hout]; rfl
    have hbase : out.2.base = { s.1.base with cache := s.1.base.cache.cacheQuery q out.1 } := by
      rw [hout, ← hb]; rfl
    have hsg0 : s.1.base.signed m = none := by rw [← hb]; exact hsg
    -- `m` was not flagged: its flagged cell would be `q`, which was not cached
    have hfree : s.1.flags m = none := by
      cases hfm : s.1.flags m with
      | none => rfl
      | some xy =>
        exfalso
        obtain ⟨x', y'⟩ := xy
        obtain ⟨-, hcell, ua', k', hw', hk', hq'⟩ := inv.flagCell m x' y' hfm
        have hua : ua' = ua := by
          have := hpersist m ua' hw'
          rw [hw1] at this
          exact (Option.some.inj this).symm
        subst hua
        rw [hk] at hk'
        cases hk'
        rw [hq', hqk, hmiss] at hcell
        cases hcell
    have hdrop : s1.early = e.drop s.1.count := by rw [he]; exact inv.early
    refine ⟨⟨hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inv.tapeAcc⟩, ⟨out.1, ?_⟩, ?_⟩
    · show SecAdvance.Coherent tgt out.2.base
      rw [hbase]
      exact coherent_cacheQuery inv.coherent q out.1 hmiss
    · intro q' y' tag' cached' cov'
      change out.2.base.cache q' = some y' at cached'
      rw [hcache] at cached'
      by_cases hqq : q' = q
      · subst hqq
        rw [QueryCache.cacheQuery_self] at cached'
        cases cached'
        refine Or.inr ⟨m, x, ?_, ?_, hq⟩
        · change out.2.base.signed m = none
          rw [hsigned]
          exact hsg0
        · change out.2.flags m = some (x, out.1)
          rw [hflags, Function.update_self]
      · rw [QueryCache.cacheQuery_of_ne _ _ hqq] at cached'
        rcases inv.certified q' y' tag' cached' cov' with ⟨m', row, hr, c, hac, hdq⟩ | ⟨m', x', hu, hfl, hcq⟩
        · exact Or.inl ⟨m', row, by change out.2.base.signed m' = _; rw [hsigned]; exact hr, c, hac, hdq⟩
        · have hm' : m' ≠ m := by
            rintro rfl
            rw [hfree] at hfl
            cases hfl
          refine Or.inr ⟨m', x', by change out.2.base.signed m' = _; rw [hsigned]; exact hu, ?_, hcq⟩
          change out.2.flags m' = _
          rw [hflags, Function.update_of_ne hm']
          exact hfl
    · show out.2.digest0 = d
      rw [hout, ← inv.digest0, ← hd]
      rfl
    · show out.2.early0 = e
      rw [hout, ← inv.early0, ← he0]
      rfl
    · show out.2.early = e.drop out.2.count
      rw [hearly', hcount]
      rcases hearly with h1 | ⟨h1, h2, -⟩
      · rw [hdrop] at h1
        exact (Salt97Laws.cap_drop_succ _ _ _ _ h1).symm
      · rw [hdrop] at h1
        rw [h2]
        exact (Salt97Laws.cap_drop_nil _ _ h1).symm
    · intro m' ua' h
      change out.2.walk m' = some ua' at h
      rw [hwalkeq] at h
      exact hpend1 m' ua' h
    · intro m' x' y' h
      change out.2.flags m' = some (x', y') at h
      rw [hflags] at h
      by_cases hm : m' = m
      · subst hm
        rw [Function.update_self] at h
        cases h
        refine ⟨?_, ?_, ua, k, ?_, hk, hq.trans hqk.symm⟩
        · rcases hearly with h1 | ⟨-, -, h3⟩
          · have hmem : out.1 ∈ e := by
              have : out.1 ∈ s1.early := by rw [h1]; exact List.mem_cons_self ..
              rw [hdrop] at this
              exact List.mem_of_mem_drop this
            exact eAcc _ hmem
          · rw [h3]
            exact hpend1 m' ua hw1
        · show out.2.base.cache _ = _
          rw [hcache, hq, QueryCache.cacheQuery_self]
        · show out.2.walk _ = _
          rw [hwalkeq]
          exact hw1
      · rw [Function.update_of_ne hm] at h
        obtain ⟨hacc, hcell, ua', k', hw', hk', hqk'⟩ := inv.flagCell m' x' y' h
        have hne : cell97 m' x' ≠ q := by
          intro heq
          rw [heq, hmiss] at hcell
          cases hcell
        refine ⟨hacc, ?_, ua', k', ?_, hk', hqk'⟩
        · change out.2.base.cache (cell97 m' x') = some y'
          rw [hcache, QueryCache.cacheQuery_of_ne _ _ hne]
          exact hcell
        · change out.2.walk m' = some ua'
          rw [hwalkeq]
          exact hpersist m' ua' hw'
    · obtain ⟨J, hJ, hinj⟩ := inv.index
      refine ⟨Function.update J m s.1.count, ?_, ?_⟩
      · intro m' x' y' h
        change out.2.flags m' = some (x', y') at h
        change Function.update J m s.1.count m' < out.2.count ∧
          (out.2.count ≤ e.length → e[Function.update J m s.1.count m']? = some y')
        rw [hflags] at h
        rw [hcount]
        by_cases hm : m' = m
        · subst hm
          rw [Function.update_self] at h ⊢
          cases h
          refine ⟨Nat.lt_succ_self _, fun hle => ?_⟩
          rcases hearly with h1 | ⟨h1, -, -⟩
          · rw [hdrop] at h1
            have h0 : (e.drop s.1.count)[0]? = some out.1 := by rw [h1]; rfl
            rw [List.getElem?_drop, Nat.add_zero] at h0
            exact h0
          · rw [hdrop] at h1
            have hlen := List.drop_eq_nil_iff.mp h1
            omega
        · rw [Function.update_of_ne hm] at h ⊢
          obtain ⟨hlt, hget⟩ := hJ m' x' y' h
          exact ⟨Nat.lt_succ_of_lt hlt, fun hle => hget (by omega)⟩
      · intro m1 m2 h1 h2 hJm
        change out.2.flags m1 ≠ none at h1
        change out.2.flags m2 ≠ none at h2
        rw [hflags] at h1 h2
        by_cases hm1 : m1 = m
        · by_cases hm2 : m2 = m
          · rw [hm1, hm2]
          · exfalso
            rw [Function.update_of_ne hm2] at h2
            rw [hm1, Function.update_self, Function.update_of_ne hm2] at hJm
            cases hf2 : s.1.flags m2 with
            | none => exact h2 hf2
            | some xy =>
              obtain ⟨x2, y2⟩ := xy
              have := (hJ m2 x2 y2 hf2).1
              omega
        · by_cases hm2 : m2 = m
          · exfalso
            rw [Function.update_of_ne hm1] at h1
            rw [hm2, Function.update_self, Function.update_of_ne hm1] at hJm
            cases hf1 : s.1.flags m1 with
            | none => exact h1 hf1
            | some xy =>
              obtain ⟨x1, y1⟩ := xy
              have := (hJ m1 x1 y1 hf1).1
              omega
          · rw [Function.update_of_ne hm1] at h1 hJm
            rw [Function.update_of_ne hm2] at h2 hJm
            exact hinj m1 m2 h1 h2 hJm
    · rw [hcache, QueryCache.cacheQuery_self]
    · intro q' v h
      by_cases hqq : q' = q
      · subst hqq
        rw [hmiss] at h
        cases h
      · exact ⟨v, by rw [hcache, QueryCache.cacheQuery_of_ne _ _ hqq]; exact h⟩

/-! ### 2c. The signing step keeps the invariant -/

theorem progAns_some {m : Message} {r : SecAdvance.Row} {q : Query} {v : BitVec 256}
    (h : SecAdvance.programmedAnswer tgt m r q = some v) : ∃ c, (Active tgt) r c ∧ digestQuery m r c = q := by
  unfold SecAdvance.programmedAnswer at h
  split at h
  next hit => exact hit
  next => cases h

theorem fillRow_fst (u : SecAdvance.Row) (d : BitVec 256) : (fillRow tgt u d).1 = u.1 := by
  unfold fillRow
  cases SecAdvance.stop tgt u <;> rfl

theorem termInv_sign (d e : List (BitVec 256)) (m : Message) (s : TapeState97) (inv : TermInv tgt d e s)
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256)) (ran : out ∈ support (sign97 tgt s.1 m s.2)) :
    TermInv tgt d e out.2 ∧ (∀ q' v, s.1.base.cache q' = some v → ∃ v', out.2.1.base.cache q' = some v') := by
  have hwalk := Salt97Laws.walkInv_sign97 s.1 m s.2 inv.walk out ran
  unfold sign97 at ran
  cases hs : s.1.base.signed m with
  | some r =>
    rw [hs] at ran
    dsimp only at ran
    rw [mem_support_pure_iff] at ran
    subst ran
    exact ⟨inv, fun q' v h => ⟨v, h⟩⟩
  | none =>
    rw [hs] at ran
    dsimp only at ran
    rw [mem_support_bind_iff] at ran
    obtain ⟨p, hp, ran⟩ := ran
    obtain ⟨hb, -, hf, -, -, -, -, -, hold, -⟩ := Salt97Laws.cap_touch_fields s.1 m p hp
    obtain ⟨-, he, -, hcnt, hd, he0, hpersist, hnew⟩ := touched_of_touch s.1 m p hp
    obtain ⟨hinst, hcase⟩ := Salt97Laws.cap_signStep_cases m s.2 p.1 p.2 out ran
    have hfi := Salt97Laws.cap_installIt_fields (tgt := tgt) p.2 m out.1
    have hbase : out.2.1.base = SecAdvance.install tgt s.1.base m out.1 := by
      rw [hinst, Salt97Laws.cap_installIt_base, hb]
    have hcache : ∀ q', out.2.1.base.cache q' =
        (SecAdvance.programmedAnswer tgt m out.1 q').or (s.1.base.cache q') := by
      intro q'
      rw [hbase]
      exact SecAdvance.install_cache s.1.base m out.1 q'
    have hsm : out.2.1.base.signed m = some out.1 := by
      rw [hbase]
      exact Function.update_self ..
    have hso : ∀ m', m' ≠ m → out.2.1.base.signed m' = s.1.base.signed m' := by
      intro m' hm
      rw [hbase]
      exact Function.update_of_ne hm _ _
    have f_e0 : out.2.1.early0 = s.1.early0 := by rw [hinst, hfi.1]; exact he0
    have f_d0 : out.2.1.digest0 = s.1.digest0 := by rw [hinst, hfi.2.1]; exact hd
    have f_early : out.2.1.early = s.1.early := by rw [hinst, hfi.2.2.1]; exact he
    have f_cnt : out.2.1.count = s.1.count := by rw [hinst, hfi.2.2.2.1]; exact hcnt
    have f_flags : out.2.1.flags = s.1.flags := by rw [hinst, hfi.2.2.2.2.1]; exact hf
    have f_walk : out.2.1.walk = p.2.walk := by rw [hinst, hfi.2.2.2.2.2]
    -- the flagged cell of `m`, if any, is programmed by the installed row with the flag value
    have hflagcell : ∀ x y, s.1.flags m = some (x, y) →
        SecAdvance.programmedAnswer tgt m out.1 (cell97 m x) = some y := by
      intro x y hfl
      obtain ⟨hacc, -, ua', k', hw', hk', hq'⟩ := inv.flagCell m x y hfl
      have hp1 : p.1 = ua' := by rw [hold ua' hw']
      have hfl1 : p.2.flags m = some (x, y) := by rw [hf]; exact hfl
      rcases hcase with ⟨h1, -, -⟩ | ⟨k0, x0, e1, h1, h2, h3, -⟩ | ⟨k0, d0, h1, h2, -, -⟩ |
          ⟨k0, h1, h2, -, -, -⟩
      · rw [hp1, hk'] at h1
        cases h1
      · rw [hfl1] at h2
        have hye : e1 = y := (Prod.mk.inj (Option.some.inj h2)).2.symm
        rw [hye, hp1] at h3
        obtain ⟨hst, hcell⟩ := Salt97Laws.cap_stop_fillRow ua'.1 k' hk' y hacc
        have hk25 : k' < 2 ^ 25 := Salt97Laws.cap_stop_lt hk'
        have hact : (Active tgt) out.1 (Fin.ofNat _ k') := by
          intro n hn
          rw [h3, hst] at hn
          cases hn
          simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hk25, le_refl]
        have hpa := SecAdvance.programmedAnswer_at m out.1 (Fin.ofNat _ k') hact
        have hdq : digestQuery m out.1 (Fin.ofNat _ k') = cell97 m x := by
          show SecAdvance.cellQuery m out.1.1 (Fin.ofNat _ k') = cell97 m x
          rw [h3, fillRow_fst, hq']
        rw [hdq] at hpa
        rw [hpa, h3, hcell]
      · rw [hfl1] at h2
        cases h2
      · rw [hfl1] at h2
        cases h2
    refine ⟨⟨hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show SecAdvance.Coherent tgt out.2.1.base
      rw [hbase]
      exact SecAdvance.install_coherent inv.coherent m out.1
    · intro q' y' tag' cached' cov'
      change out.2.1.base.cache q' = some y' at cached'
      rw [hcache] at cached'
      cases hpa : SecAdvance.programmedAnswer tgt m out.1 q' with
      | some v =>
        obtain ⟨c, hac, hdq⟩ := progAns_some hpa
        exact Or.inl ⟨m, out.1, hsm, c, hac, hdq⟩
      | none =>
        rw [hpa, Option.none_or] at cached'
        rcases inv.certified q' y' tag' cached' cov' with ⟨m', row, hr, c, hac, hdq⟩ | ⟨m', x', hu, hfl, hcq⟩
        · have hm' : m' ≠ m := by
            rintro rfl
            rw [hs] at hr
            cases hr
          exact Or.inl ⟨m', row, by rw [hso m' hm']; exact hr, c, hac, hdq⟩
        · by_cases hm' : m' = m
          · exfalso
            rw [hm'] at hfl hcq
            have hpc := hflagcell x' y' hfl
            rw [hcq, hpa] at hpc
            cases hpc
          · refine Or.inr ⟨m', x', by rw [hso m' hm']; exact hu, ?_, hcq⟩
            change out.2.1.flags m' = _
            rw [f_flags]
            exact hfl
    · show out.2.1.digest0 = d
      rw [f_d0]
      exact inv.digest0
    · show out.2.1.early0 = e
      rw [f_e0]
      exact inv.early0
    · show out.2.1.early = e.drop out.2.1.count
      rw [f_early, f_cnt]
      exact inv.early
    · intro m' ua h
      change out.2.1.walk m' = some ua at h
      rw [f_walk] at h
      rcases hnew m' ua h with h1 | h1
      · exact inv.pendingAcc m' ua h1
      · exact h1
    · intro m' x y h
      change out.2.1.flags m' = some (x, y) at h
      rw [f_flags] at h
      obtain ⟨hacc, hcell, ua, k, hw, hk, hqk⟩ := inv.flagCell m' x y h
      refine ⟨hacc, ?_, ua, k, ?_, hk, hqk⟩
      · change out.2.1.base.cache (cell97 m' x) = some y
        rw [hcache]
        by_cases hm : m' = m
        · rw [hm] at h ⊢
          rw [hflagcell x y h]
          rfl
        · rw [Salt97Laws.cap_programmedAnswer_none m m' out.1 x hm, Option.none_or]
          exact hcell
      · change out.2.1.walk m' = some ua
        rw [f_walk]
        exact hpersist m' ua hw
    · obtain ⟨J, hJ, hinj⟩ := inv.index
      refine ⟨J, ?_, ?_⟩
      · intro m' x y h
        change out.2.1.flags m' = some (x, y) at h
        change J m' < out.2.1.count ∧ (out.2.1.count ≤ e.length → e[J m']? = some y)
        rw [f_flags] at h
        rw [f_cnt]
        exact hJ m' x y h
      · intro m1 m2 h1 h2 hJm
        change out.2.1.flags m1 ≠ none at h1
        change out.2.1.flags m2 ≠ none at h2
        rw [f_flags] at h1 h2
        exact hinj m1 m2 h1 h2 hJm
    · intro y hy
      change y ∈ out.2.2 at hy
      rcases hcase with ⟨-, -, h3⟩ | ⟨-, -, -, -, -, -, h4⟩ | ⟨-, d0, -, -, h3, -⟩ | ⟨-, -, -, -, h4, -⟩
      · rw [h3] at hy
        exact inv.tapeAcc y hy
      · rw [h4] at hy
        exact inv.tapeAcc y hy
      · exact inv.tapeAcc y (by rw [h3]; exact List.mem_cons_of_mem _ hy)
      · rw [h4] at hy
        cases hy
    · intro q' v h
      rw [hcache]
      cases SecAdvance.programmedAnswer tgt m out.1 q' with
      | some w => exact ⟨w, rfl⟩
      | none => exact ⟨v, by rw [Option.none_or]; exact h⟩

/-! ### 2d. The step and the run -/

theorem termInv_step (d e : List (BitVec 256)) (eAcc : ∀ y ∈ e, hmsgAcceptT tgt y = true)
    (q : SecAdvance.TapeSpec.Domain) (allowed : TapeQueryAllowed q) (s : TapeState97) (inv : TermInv tgt d e s)
    (x : SecAdvance.TapeSpec.Range q × TapeState97) (ran : x ∈ support ((step97 tgt) q s))
    (unmarked : ¬ (marked97 tgt) (capHistory d e) s x.2 q x.1) :
    TermInv tgt d e x.2 ∧ (∀ q' ∈ SecCoverage.probes q, ∃ v, x.2.1.base.cache q' = some v) ∧
      (∀ q' v, s.1.base.cache q' = some v → ∃ v', x.2.1.base.cache q' = some v') := by
  rcases q with ((n | q) | m)
  · simp only [step97, programmed97, StateT.run] at ran
    rw [support_map] at ran
    obtain ⟨z, hz, rfl⟩ := ran
    rw [support_map] at hz
    obtain ⟨y, _, rfl⟩ := hz
    exact ⟨inv, fun q' hq' => by simp [SecCoverage.probes] at hq', fun q' v h => ⟨v, h⟩⟩
  · have htag : tagOf q = 3 := allowed
    simp only [step97, programmed97, htag, if_true, StateT.run] at ran
    rw [support_map] at ran
    obtain ⟨z, hz, rfl⟩ := ran
    have hun : ¬ (s.1.base.cache q = none ∧ z.2.count = s.1.count ∧
        CoveredAnswer tgt (capHistory d e) z.1) := by
      rintro ⟨h1, h2, h3⟩
      apply unmarked
      show tagOf q = 3 ∧ s.1.base.cache q = none ∧ z.2.count = s.1.count ∧
        (hmsgAcceptT tgt z.1 = true ∧ bgsCoveredList (capHistory d e) (decodeHMsg z.1))
      exact ⟨htag, h1, h2, h3⟩
    obtain ⟨inv', hq', mono⟩ := termInv_raw d e eAcc q s inv z hz hun
    refine ⟨inv', ?_, mono⟩
    intro q' hmem
    simp only [SecCoverage.probes, List.mem_singleton] at hmem
    subst hmem
    exact hq'
  · obtain ⟨inv', mono⟩ := termInv_sign d e m s inv x ran
    exact ⟨inv', fun q' hq' => by simp [SecCoverage.probes] at hq', mono⟩

/-- Along the flagged observer with no coverage hit, the invariant holds, every recorded call is cached, and cached
cells stay cached. -/
theorem observe97_termInv {α : Type} (d e : List (BitVec 256)) (eAcc : ∀ y ∈ e, hmsgAcceptT tgt y = true)
    (p : OracleComp SecAdvance.TapeSpec α) (digest : DigestOnly p) (s : TapeState97) (inv : TermInv tgt d e s)
    (out : Observed97 α) (run : out ∈ support ((observe97 tgt) (capHistory d e) p s)) (clear : out.hit = false) :
    TermInv tgt d e out.state ∧ (∀ q ∈ out.calls, ∃ v, out.state.1.base.cache q = some v) ∧
      (∀ q v, s.1.base.cache q = some v → ∃ v', out.state.1.base.cache q = some v') := by
  classical
  induction p using OracleComp.inductionOn generalizing s out with
  | pure a =>
    rw [observe97_pure, mem_support_pure_iff] at run
    subst run
    exact ⟨inv, fun q hq => by simp at hq, fun q v h => ⟨v, h⟩⟩
  | query_bind q k ih =>
    simp only [DigestOnly, construct_query_bind] at digest
    rw [observe97_query_bind, mem_support_bind_iff] at run
    obtain ⟨x, hx, run⟩ := run
    rw [support_map] at run
    obtain ⟨w, hw, rfl⟩ := run
    obtain ⟨unmarked, wclear⟩ := Bool.or_eq_false_iff.mp clear
    obtain ⟨inv1, hq1, mono1⟩ := termInv_step d e eAcc q digest.1 s inv x hx (of_decide_eq_false unmarked)
    obtain ⟨inv2, calls2, mono2⟩ := ih x.1 (digest.2 x.1) x.2 inv1 w hw wclear
    refine ⟨inv2, ?_, ?_⟩
    · intro q' hq'
      change q' ∈ SecCoverage.probes q ++ w.calls at hq'
      rcases List.mem_append.mp hq' with hp | hw'
      · obtain ⟨v, hv⟩ := hq1 q' hp
        exact mono2 q' v hv
      · exact calls2 q' hw'
    · intro q' v h
      obtain ⟨v1, h1⟩ := mono1 q' v h
      exact mono2 q' v1 h1

/-! ## 3. The exposure history inside the cap set -/

theorem mem_installedEarly97 {s : TapeState97} {z : HMsgDecoded} (hz : z ∈ installedEarly97 s) :
    ∃ m x y, (s.1.base.signed m).isSome ∧ s.1.flags m = some (x, y) ∧ decodeHMsg y = z := by
  classical
  unfold installedEarly97 at hz
  rw [List.mem_filterMap] at hz
  obtain ⟨m, hm, hmz⟩ := hz
  rw [Finset.mem_toList, Finset.mem_filter] at hm
  cases hf : s.1.flags m with
  | none =>
    rw [hf] at hmz
    cases hmz
  | some xy =>
    rw [hf] at hmz
    obtain ⟨x, y⟩ := xy
    exact ⟨m, x, y, hm.2, hf, Option.some.inj hmz⟩

theorem exposure_sub_cap {d e : List (BitVec 256)} {s : TapeState97} (inv : TermInv tgt d e s)
    (hcount : s.1.count ≤ e.length) : exposureHistory97 s ⊆ capHistory d e := by
  intro z hz
  unfold exposureHistory97 at hz
  unfold capHistory
  rcases List.mem_append.mp hz with hd | hi
  · rw [inv.digest0] at hd
    exact List.mem_append_left _ hd
  · obtain ⟨m, x, y, _, hf, rfl⟩ := mem_installedEarly97 hi
    obtain ⟨J, hJ, _⟩ := inv.index
    have hget := (hJ m x y hf).2 hcount
    apply List.mem_append_right
    unfold earlyHistory
    exact List.mem_map.mpr ⟨y, List.mem_of_getElem? hget, rfl⟩

theorem exposure_sub_erase {d e : List (BitVec 256)} {s : TapeState97} (inv : TermInv tgt d e s)
    (hcount : s.1.count ≤ e.length) (J : Message → ℕ)
    (hJ : ∀ m x y, s.1.flags m = some (x, y) → J m < s.1.count ∧ (s.1.count ≤ e.length → e[J m]? = some y))
    (hinj : ∀ m m', s.1.flags m ≠ none → s.1.flags m' ≠ none → J m = J m' → m = m')
    (m0 : Message) (x0 : Salt) (y0 : BitVec 256) (hf0 : s.1.flags m0 = some (x0, y0))
    (hu0 : s.1.base.signed m0 = none) :
    exposureHistory97 s ⊆ earlyHistory s.1.digest0 ++ earlyHistory (s.1.early0.eraseIdx (J m0)) := by
  intro z hz
  unfold exposureHistory97 at hz
  rcases List.mem_append.mp hz with hd | hi
  · exact List.mem_append_left _ hd
  · obtain ⟨m, x, y, hsg, hf, rfl⟩ := mem_installedEarly97 hi
    have hne : m ≠ m0 := by
      rintro rfl
      rw [hu0] at hsg
      cases hsg
    have hJne : J m ≠ J m0 := fun h =>
      hne (hinj m m0 (by rw [hf]; exact Option.some_ne_none _) (by rw [hf0]; exact Option.some_ne_none _) h)
    have hget := (hJ m x y hf).2 hcount
    apply List.mem_append_right
    unfold earlyHistory
    refine List.mem_map.mpr ⟨y, ?_, rfl⟩
    rw [inv.early0, List.mem_eraseIdx_iff_getElem?]
    exact ⟨J m, hJne, hget⟩

/-! ## 4. The clear lemma -/

/-- **Part C: the clear lemma** (counterpart of `observed_terminal_clear`). -/
theorem observed_terminal_clear97 {α : Type} (d e : List (BitVec 256)) (p : OracleComp SecAdvance.TapeSpec α)
    (digest : DigestOnly p)
    (hd : d ∈ support (sampleEarly tgt LIFETIME)) (he : e ∈ support (sampleEarly tgt Salt97.EARLY_CAP))
    (out : Observed97 α) (run : out ∈ support ((observe97 tgt) (capHistory d e) p (init97 d e, d)))
    (noCoverage : out.hit = false) (noOverflow : out.state.1.count ≤ Salt97.EARLY_CAP)
    (noCoverF : ¬ coverFState out.state)
    (base : Hash) (sk : SecretKey) (msg : Message) (wire : Bytes SIG_BYTES)
    (htgt : tgt = gcTgtF base (skSeedOf sk))
    (s : Sig) (rep : WireCodec.encodeSig s = wire) (log : GameLog) (gc : GcCleared s)
    (read : reqHMsgFolded s.salt msg ∈ out.calls)
    (fresh : ¬ log.Contains msg wire)
    (attempt : ∀ m r, out.state.1.base.signed m = some r → ∃ e ∈ log, e.1 = m)
    (checks : let h := signedHash base sk out.state.1.base
      verifyStructF h (keygenF h sk) msg s = true ∧
        Extraction.VerificationAudit h sk msg s ∧
        Extraction.BgsExposureAudit h (skSeedOf sk) (exposureHistory97 out.state) (Extraction.decipher h msg s) s ∧
        ∀ e ∈ log, e.2 = (signStructF h sk e.1).map WireCodec.encodeSig) : False := by
  subst htgt
  have dAcc := Salt97Laws.cap_sampleEarly_acc LIFETIME d hd
  have eAcc := Salt97Laws.cap_sampleEarly_acc Salt97.EARLY_CAP e he
  have elen : e.length = Salt97.EARLY_CAP := sampleEarly_length _ he
  obtain ⟨inv, cachedCalls, -⟩ :=
    observe97_termInv d e eAcc p digest _ (termInv_init d e dAcc) out run noCoverage
  have hcount : out.state.1.count ≤ e.length := by rw [elen]; exact noOverflow
  let q := reqHMsgFolded s.salt msg
  obtain ⟨value, readback⟩ := cachedCalls q read
  obtain ⟨accepted, audit, exposure, logged⟩ := checks
  let h := signedHash base sk out.state.1.base
  have hq : h q = value :=
    signedHash_digest base sk out.state.1.base q (tagOf_reqHMsgFolded ..) value readback
  have keyed : (hmsgAcceptT (gcTgtF base (skSeedOf sk))) (h q) = true := by
    have k := Extraction.gc_accepted_of_audit h sk msg s accepted audit gc
    rw [show gcTgtF h (skSeedOf sk) = gcTgtF base (skSeedOf sk) from
      gcTgtF_signedHash base sk out.state.1.base] at k
    exact k
  have coveredE : bgsCoveredList (exposureHistory97 out.state) (decodeHMsg (h q)) :=
    Extraction.bgs_covered_of_exposures _ _ _ _ _ exposure
  have capCov : CoveredAnswer (gcTgtF base (skSeedOf sk)) (capHistory d e) (h q) :=
    ⟨keyed, bgsCoveredList_mono (exposure_sub_cap inv hcount) coveredE⟩
  have cachedQ : out.state.1.base.cache q = some (h q) := by rw [hq]; exact readback
  rcases inv.certified q (h q) (tagOf_reqHMsgFolded ..) cachedQ capCov with
    ⟨m, row, assigned, c, active, addr⟩ | ⟨m, x, unsigned, flagged, _⟩
  · obtain ⟨ent, mem, hm⟩ := attempt m row assigned
    apply fresh_hmsg_unprogrammed h sk msg wire s rep log accepted audit gc fresh logged
    refine ⟨ent, mem, c.val, ?_⟩
    rw [hm]
    dsimp only [h]
    rw [signedHash_prf base sk out.state.1.base m row assigned, gcTgtF_signedHash base sk out.state.1.base]
    refine ⟨⟨c.isLt, ?_⟩, addr⟩
    rw [signedHash_stop base sk out.state.1.base inv.coherent m row assigned]
    exact active
  · apply noCoverF
    obtain ⟨J, hJ, hinj⟩ := inv.index
    obtain ⟨hJlt, hJget⟩ := hJ m x (h q) flagged
    refine ⟨J m, h q, ?_, hJlt, ?_⟩
    · rw [inv.early0]
      exact hJget hcount
    · exact bgsCoveredList_mono (exposure_sub_erase inv hcount J hJ hinj m x (h q) flagged unsigned) coveredE

#print axioms observed_terminal_clear97

end ShrincsGolfCandidate.F5_2871.SecFinish
