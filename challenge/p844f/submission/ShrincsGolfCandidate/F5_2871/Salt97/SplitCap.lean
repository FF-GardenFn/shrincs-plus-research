import ShrincsGolfCandidate.F5_2871.Salt97.Laws

/-! SALT97 split. -/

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

/-! ### Local helpers (prefix `cap_`, kept clear of the other split files) -/

theorem cap_cellQuery (m : Message) (x : BitVec 256) (c : SecAdvance.Counter) :
    SecAdvance.cellQuery m x c = cell97 m (foldSalt (saltOf x) c.val) := rfl

theorem cap_cellOf_cell97 (m : Message) (x : Salt) : cellOf (cell97 m x) = some (m, x) := by
  unfold cellOf
  have h : ∃ p : Message × Salt, cell97 p.1 p.2 = cell97 m x := ⟨(m, x), rfl⟩
  rw [dif_pos h]
  obtain ⟨hs, hm⟩ := hMsg_input_injective (Classical.choose_spec h)
  exact congrArg some (Prod.ext hm hs)

theorem cap_cell97_inj {m m' : Message} {x x' : Salt} (h : cell97 m x = cell97 m' x') : m = m' ∧ x = x' := by
  have h1 := cap_cellOf_cell97 m x
  rw [h, cap_cellOf_cell97] at h1
  cases h1
  exact ⟨rfl, rfl⟩

theorem cap_cellOf_spec (q : Query) (m : Message) (x : Salt) (h : cellOf q = some (m, x)) : cell97 m x = q := by
  unfold cellOf at h
  split at h
  · rename_i hex
    have hp := Option.some.inj h
    have hc := Classical.choose_spec hex
    rw [hp] at hc
    exact hc
  · cases h

theorem cap_not_cell (q : Query) (h : cellOf q = none) (m : Message) (x : Salt) : cell97 m x ≠ q := by
  intro he
  rw [← he, cap_cellOf_cell97] at h
  cases h

theorem cap_walkIdx_spec (x : BitVec 256) (s : Salt) (c : SecAdvance.Counter) (h : walkIdx x s = some c) :
    foldSalt (saltOf x) c.val = s := by
  unfold walkIdx at h
  split at h
  · rename_i hex
    cases h
    exact Classical.choose_spec hex
  · cases h

theorem cap_walkIdx_none (x : BitVec 256) (s : Salt) (h : walkIdx x s = none) (c : SecAdvance.Counter) :
    foldSalt (saltOf x) c.val ≠ s := by
  intro he
  unfold walkIdx at h
  rw [dif_pos ⟨c, he⟩] at h
  cases h

theorem cap_counter_inj (x : BitVec 256) {c c' : SecAdvance.Counter}
    (h : foldSalt (saltOf x) c.val = foldSalt (saltOf x) c'.val) : c = c' :=
  Fin.ext (SecAdvance.foldSalt_injective _ (c.isLt.trans (by decide)) (c'.isLt.trans (by decide)) h)

theorem cap_cellQuery_inj {m m' : Message} {x x' : BitVec 256} {c c' : SecAdvance.Counter}
    (h : SecAdvance.cellQuery m x c = SecAdvance.cellQuery m' x' c') :
    m = m' ∧ foldSalt (saltOf x) c.val = foldSalt (saltOf x') c'.val := by
  rw [cap_cellQuery, cap_cellQuery] at h
  exact cap_cell97_inj h

theorem cap_ofNat_val (c : SecAdvance.Counter) : (Fin.ofNat (2 ^ 25) c.val : SecAdvance.Counter) = c :=
  Fin.ext (Nat.mod_eq_of_lt c.isLt)

theorem cap_stop_lt {u : SecAdvance.Row} {k : Nat} (hs : SecAdvance.stop tgt u = some k) : k < 2 ^ 25 := by
  have spec := Selective.findCtrAux_spec' _ _ _ _
    (show findCtrAux (fun ctr => hmsgAcceptT tgt (u.2 (Fin.ofNat _ ctr))) (2 ^ 25) 0 = some k from hs)
  obtain ⟨-, -, hklt, -⟩ := spec
  omega

theorem cap_stop_lt_rej {u : SecAdvance.Row} {k : Nat} (hs : SecAdvance.stop tgt u = some k)
    (c : SecAdvance.Counter) (hc : c.val < k) : hmsgAcceptT tgt (u.2 c) = false := by
  have spec := Selective.findCtrAux_spec' _ _ _ _
    (show findCtrAux (fun ctr => hmsgAcceptT tgt (u.2 (Fin.ofNat _ ctr))) (2 ^ 25) 0 = some k from hs)
  obtain ⟨-, -, -, hrej⟩ := spec
  have h1 := hrej c.val (Nat.zero_le _) hc
  rw [cap_ofNat_val] at h1
  exact h1

theorem cap_stop_none_rej {u : SecAdvance.Row} (hs : SecAdvance.stop tgt u = none) (c : SecAdvance.Counter) :
    hmsgAcceptT tgt (u.2 c) = false := by
  have h1 := Selective.findCtrAux_none' _ _ _
    (show findCtrAux (fun ctr => hmsgAcceptT tgt (u.2 (Fin.ofNat _ ctr))) (2 ^ 25) 0 = none from hs)
    c.val (Nat.zero_le _) (by have := c.isLt; omega)
  rw [cap_ofNat_val] at h1
  exact h1

theorem cap_touch_fields {G : Type} (s : State97 G) (m : Message) (x : (SecAdvance.Row × BitVec 256) × State97 G)
    (ran : x ∈ support (touch s m tgt)) :
    x.2.base = s.base ∧ x.2.early = s.early ∧ x.2.flags = s.flags ∧ x.2.count = s.count ∧
      x.2.digest0 = s.digest0 ∧ x.2.early0 = s.early0 ∧ x.2.walk m = some x.1 ∧
      (∀ m', m' ≠ m → x.2.walk m' = s.walk m') ∧ (∀ ua, s.walk m = some ua → x = (ua, s)) ∧
      (s.walk m = none → x.1.2 ∈ support (drawAcc tgt)) := by
  unfold touch at ran
  cases hw : s.walk m with
  | some ua =>
    rw [hw] at ran
    simp only [support_pure, Set.mem_singleton_iff] at ran
    subst ran
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hw, fun _ _ => rfl, fun ua' h => (by cases h; rfl), fun h => (by cases h)⟩
  | none =>
    rw [hw] at ran
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ran
    obtain ⟨u, _, a, ha, rfl⟩ := ran
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [touchIt], fun m' hm => ?_, fun ua h => (by cases h), fun _ => ha⟩
    simp [touchIt, Function.update_of_ne hm]

/-! ### `WalkInv` under the elementary state updates -/

theorem cap_walkInv_cacheIt (s : State97 Salt) (q : Query) (y : BitVec 256) (inv : WalkInv tgt s)
    (hun : ∀ m (x : Salt), cell97 m x = q → s.walk m ≠ none)
    (hpre : ∀ m ua c, s.walk m = some ua → s.base.signed m = none → SecAdvance.cellQuery m ua.1.1 c = q →
      ((SecAdvance.stop tgt ua.1).all fun k => decide (c.val < k)) = true → hmsgAcceptT tgt y = false)
    (hhon : ∀ m ua k, s.walk m = some ua → s.base.signed m = none → SecAdvance.stop tgt ua.1 = some k →
      SecAdvance.cellQuery m ua.1.1 (Fin.ofNat _ k) ≠ q) :
    WalkInv tgt (cacheIt s q y) := by
  refine ⟨fun m hm => ?_, fun m ua hw hs c hc y' hy => ?_, fun m ua k hw hs hk => ?_⟩
  · have hm0 : s.walk m = none := hm
    obtain ⟨h1, h2, h3⟩ := inv.untouched m hm0
    refine ⟨h1, h2, fun x => ?_⟩
    have hne : cell97 m x ≠ q := fun h => hun m x h hm0
    show (s.base.cache.cacheQuery q y) (cell97 m x) = none
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact h3 x
  · have hy0 : (s.base.cache.cacheQuery q y) (SecAdvance.cellQuery m ua.1.1 c) = some y' := hy
    by_cases hqc : SecAdvance.cellQuery m ua.1.1 c = q
    · rw [hqc, QueryCache.cacheQuery_self] at hy0
      cases hy0
      exact hpre m ua c hw hs hqc hc
    · rw [QueryCache.cacheQuery_of_ne _ _ hqc] at hy0
      exact inv.prefix_rej m ua hw hs c hc y' hy0
  · have hne := hhon m ua k hw hs hk
    rcases inv.honest m ua k hw hs hk with ⟨hf, hc⟩ | ⟨x, e, hf, hc⟩
    · left
      refine ⟨hf, ?_⟩
      show (s.base.cache.cacheQuery q y) _ = none
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hc
    · right
      refine ⟨x, e, hf, ?_⟩
      show (s.base.cache.cacheQuery q y) _ = some e
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hc

theorem cap_walkInv_flagIt (s : State97 Salt) (q : Query) (m : Message) (x : Salt) (e : BitVec 256)
    (es : List (BitVec 256)) (inv : WalkInv tgt s) (ua : SecAdvance.Row × BitVec 256) (k : Nat)
    (hw : s.walk m = some ua) (hk : SecAdvance.stop tgt ua.1 = some k)
    (hq : SecAdvance.cellQuery m ua.1.1 (Fin.ofNat _ k) = q) :
    WalkInv tgt (flagIt s q m x e es) := by
  have hk25 : k < 2 ^ 25 := cap_stop_lt hk
  refine ⟨fun m' hm' => ?_, fun m' ua' hw' hs' c hc y' hy => ?_, fun m' ua' k' hw' hs' hk' => ?_⟩
  · have hm0 : s.walk m' = none := hm'
    have hne : m' ≠ m := by
      rintro rfl
      rw [hw] at hm0
      cases hm0
    obtain ⟨h1, h2, h3⟩ := inv.untouched m' hm0
    refine ⟨h1, ?_, fun x' => ?_⟩
    · show Function.update s.flags m (some (x, e)) m' = none
      rw [Function.update_of_ne hne]
      exact h2
    · show (s.base.cache.cacheQuery q e) (cell97 m' x') = none
      have hne' : cell97 m' x' ≠ q := by
        intro h
        rw [← hq, cap_cellQuery] at h
        exact hne (cap_cell97_inj h).1
      rw [QueryCache.cacheQuery_of_ne _ _ hne']
      exact h3 x'
  · have hy0 : (s.base.cache.cacheQuery q e) (SecAdvance.cellQuery m' ua'.1.1 c) = some y' := hy
    have hw0 : s.walk m' = some ua' := hw'
    by_cases hqc : SecAdvance.cellQuery m' ua'.1.1 c = q
    · exfalso
      rw [← hq] at hqc
      obtain ⟨hm, hfold⟩ := cap_cellQuery_inj hqc
      rw [hm, hw] at hw0
      cases hw0
      have hck : c = Fin.ofNat _ k := cap_counter_inj ua.1.1 hfold
      rw [hk] at hc
      simp only [Option.all_some, decide_eq_true_eq] at hc
      rw [hck] at hc
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hk25] at hc
      omega
    · rw [QueryCache.cacheQuery_of_ne _ _ hqc] at hy0
      exact inv.prefix_rej m' ua' hw0 hs' c hc y' hy0
  · have hw0 : s.walk m' = some ua' := hw'
    by_cases hm : m' = m
    · rw [hm, hw] at hw0
      cases hw0
      rw [hk] at hk'
      cases hk'
      right
      refine ⟨x, e, ?_, ?_⟩
      · show Function.update s.flags m (some (x, e)) m' = some (x, e)
        rw [hm]
        exact Function.update_self ..
      · show (s.base.cache.cacheQuery q e) (SecAdvance.cellQuery m' ua.1.1 (Fin.ofNat _ k)) = some e
        rw [hm, hq, QueryCache.cacheQuery_self]
    · have hne' : SecAdvance.cellQuery m' ua'.1.1 (Fin.ofNat _ k') ≠ q := by
        intro h
        rw [← hq] at h
        exact hm (cap_cellQuery_inj h).1
      rcases inv.honest m' ua' k' hw0 hs' hk' with ⟨hf, hc⟩ | ⟨x', e', hf, hc⟩
      · left
        refine ⟨?_, ?_⟩
        · show Function.update s.flags m (some (x, e)) m' = none
          rw [Function.update_of_ne hm]
          exact hf
        · show (s.base.cache.cacheQuery q e) _ = none
          rw [QueryCache.cacheQuery_of_ne _ _ hne']
          exact hc
      · right
        refine ⟨x', e', ?_, ?_⟩
        · show Function.update s.flags m (some (x, e)) m' = some (x', e')
          rw [Function.update_of_ne hm]
          exact hf
        · show (s.base.cache.cacheQuery q e) _ = some e'
          rw [QueryCache.cacheQuery_of_ne _ _ hne']
          exact hc

theorem cap_programmedAnswer_none (m m' : Message) (r : SecAdvance.Row) (x : Salt) (hm : m' ≠ m) :
    SecAdvance.programmedAnswer tgt m r (cell97 m' x) = none := by
  cases h : SecAdvance.programmedAnswer tgt m r (cell97 m' x) with
  | none => rfl
  | some y =>
    obtain ⟨c, hc⟩ := SecAdvance.programmedAnswer_address h
    rw [cap_cellQuery] at hc
    exact absurd (cap_cell97_inj hc).1.symm hm

theorem cap_walkInv_installIt (s : State97 Salt) (m : Message) (r : SecAdvance.Row) (inv : WalkInv tgt s)
    (hw : s.walk m ≠ none) : WalkInv tgt (installIt tgt s m r) := by
  have hcache : ∀ m' (x : Salt), m' ≠ m →
      (installIt tgt s m r).base.cache (cell97 m' x) = s.base.cache (cell97 m' x) := by
    intro m' x hm
    have h1 : (installIt tgt s m r).base.cache (cell97 m' x) =
        ((SecAdvance.programmedAnswer tgt m r (cell97 m' x)).or (s.base.cache (cell97 m' x))) :=
      SecAdvance.install_cache s.base m r (cell97 m' x)
    rw [h1, cap_programmedAnswer_none m m' r x hm]
    rfl
  have hsigned : ∀ m', m' ≠ m → (installIt tgt s m r).base.signed m' = s.base.signed m' := by
    intro m' hm
    show Function.update s.base.signed m (some r) m' = _
    exact Function.update_of_ne hm _ _
  have hsm : (installIt tgt s m r).base.signed m = some r := by
    show Function.update s.base.signed m (some r) m = _
    exact Function.update_self ..
  refine ⟨fun m' hm' => ?_, fun m' ua hw' hs' c hc y hy => ?_, fun m' ua k hw' hs' hk => ?_⟩
  · have hm0 : s.walk m' = none := hm'
    have hne : m' ≠ m := by
      rintro rfl
      exact hw hm0
    obtain ⟨h1, h2, h3⟩ := inv.untouched m' hm0
    exact ⟨(hsigned m' hne).trans h1, h2, fun x => (hcache m' x hne).trans (h3 x)⟩
  · have hne : m' ≠ m := by
      rintro rfl
      rw [hsm] at hs'
      cases hs'
    rw [cap_cellQuery, hcache m' _ hne] at hy
    exact inv.prefix_rej m' ua hw' ((hsigned m' hne).symm.trans hs') c hc y (by rw [cap_cellQuery]; exact hy)
  · have hne : m' ≠ m := by
      rintro rfl
      rw [hsm] at hs'
      cases hs'
    have hs0 : s.base.signed m' = none := (hsigned m' hne).symm.trans hs'
    rcases inv.honest m' ua k hw' hs0 hk with ⟨hf, hc⟩ | ⟨x, e, hf, hc⟩
    · left
      exact ⟨hf, by rw [cap_cellQuery, hcache m' _ hne, ← cap_cellQuery]; exact hc⟩
    · right
      exact ⟨x, e, hf, by rw [cap_cellQuery, hcache m' _ hne, ← cap_cellQuery]; exact hc⟩

theorem cap_walkInv_touch (s : State97 Salt) (m : Message) (p : (SecAdvance.Row × BitVec 256) × State97 Salt)
    (hp : p ∈ support (touch s m tgt)) (inv : WalkInv tgt s) : WalkInv tgt p.2 := by
  obtain ⟨hb, -, hf, -, -, -, hwm, hwo, hold, -⟩ := cap_touch_fields s m p hp
  cases hw : s.walk m with
  | some ua =>
    rw [hold ua hw]
    exact inv
  | none =>
    obtain ⟨-, hf0, hc0⟩ := inv.untouched m hw
    refine ⟨fun m' hm' => ?_, fun m' ua hw' hs' c hc' y hy => ?_, fun m' ua k hw' hs' hk => ?_⟩
    · have hne : m' ≠ m := by
        rintro rfl
        rw [hwm] at hm'
        cases hm'
      rw [hwo m' hne] at hm'
      obtain ⟨h1, h2, h3⟩ := inv.untouched m' hm'
      exact ⟨by rw [hb]; exact h1, by rw [hf]; exact h2, fun x => by rw [hb]; exact h3 x⟩
    · by_cases hm : m' = m
      · have hc0' : s.base.cache (SecAdvance.cellQuery m' ua.1.1 c) = none := by
          rw [hm, cap_cellQuery]
          exact hc0 _
        have hy' : s.base.cache (SecAdvance.cellQuery m' ua.1.1 c) = some y := by
          rw [← hb]
          exact hy
        rw [hc0'] at hy'
        cases hy'
      · rw [hwo m' hm] at hw'
        rw [hb] at hs' hy
        exact inv.prefix_rej m' ua hw' hs' c hc' y hy
    · by_cases hm : m' = m
      · left
        rw [hm, hf, hb]
        exact ⟨hf0, by rw [cap_cellQuery]; exact hc0 _⟩
      · rw [hwo m' hm] at hw'
        rw [hb] at hs' ⊢
        rw [hf]
        exact inv.honest m' ua k hw' hs' hk

/-! ### `WalkInv` along the raw step -/

theorem cap_walkInv_cellStep (q : Query) (m : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256)
    (s1 : State97 Salt) (inv : WalkInv tgt s1) (hw : s1.walk m = some ua) (hq : cell97 m x = q)
    (out : BitVec 256 × State97 Salt) (ran : out ∈ support (cellStep97 tgt q m x ua s1)) :
    WalkInv tgt out.2 := by
  have hother : ∀ m' (x' : Salt), cell97 m' x' = q → m' = m := fun m' x' h => (cap_cell97_inj (h.trans hq.symm)).1
  have hun : ∀ m' (x' : Salt), cell97 m' x' = q → s1.walk m' ≠ none := by
    intro m' x' h
    rw [hother m' x' h, hw]
    exact Option.some_ne_none _
  unfold cellStep97 at ran
  cases hwk : walkIdx ua.1.1 x with
  | none =>
    rw [hwk] at ran
    dsimp only at ran
    rw [support_map] at ran
    obtain ⟨y, _, rfl⟩ := ran
    refine cap_walkInv_cacheIt s1 q y inv hun ?_ ?_
    · intro m' ua' c hw' _ hcq _
      exfalso
      rw [cap_cellQuery] at hcq
      have hm := hother m' _ hcq
      rw [hm, hw] at hw'
      cases hw'
      rw [hm] at hcq
      exact cap_walkIdx_none ua.1.1 x hwk c (cap_cell97_inj (hcq.trans hq.symm)).2
    · intro m' ua' k hw' _ _ hcq
      rw [cap_cellQuery] at hcq
      have hm := hother m' _ hcq
      rw [hm, hw] at hw'
      cases hw'
      rw [hm] at hcq
      exact cap_walkIdx_none ua.1.1 x hwk _ (cap_cell97_inj (hcq.trans hq.symm)).2
  | some c =>
    rw [hwk] at ran
    dsimp only at ran
    have hxc : foldSalt (saltOf ua.1.1) c.val = x := cap_walkIdx_spec ua.1.1 x c hwk
    have hqc : SecAdvance.cellQuery m ua.1.1 c = q := by rw [cap_cellQuery, hxc, hq]
    have hcell : ∀ m' ua' c', s1.walk m' = some ua' → SecAdvance.cellQuery m' ua'.1.1 c' = q →
        m = m' ∧ ua = ua' ∧ c = c' := by
      intro m' ua' c' hw' h
      rw [← hqc] at h
      obtain ⟨hm, hf⟩ := cap_cellQuery_inj h
      rw [hm, hw] at hw'
      cases hw'
      exact ⟨hm.symm, rfl, (cap_counter_inj ua.1.1 hf).symm⟩
    cases hs : SecAdvance.stop tgt ua.1 with
    | none =>
      rw [hs] at ran
      dsimp only at ran
      rw [mem_support_pure_iff] at ran
      subst ran
      refine cap_walkInv_cacheIt s1 q _ inv hun ?_ ?_
      · intro m' ua' c' hw' _ hcq _
        obtain ⟨-, rfl, rfl⟩ := hcell m' ua' c' hw' hcq
        exact cap_stop_none_rej hs c
      · intro m' ua' k' hw' _ hk' hcq
        obtain ⟨-, rfl, -⟩ := hcell m' ua' _ hw' hcq
        rw [hs] at hk'
        cases hk'
    | some k =>
      rw [hs] at ran
      dsimp only at ran
      have hk25 : k < 2 ^ 25 := cap_stop_lt hs
      by_cases hlt : c.val < k
      · rw [if_pos hlt] at ran
        rw [mem_support_pure_iff] at ran
        subst ran
        refine cap_walkInv_cacheIt s1 q _ inv hun ?_ ?_
        · intro m' ua' c' hw' _ hcq _
          obtain ⟨-, rfl, rfl⟩ := hcell m' ua' c' hw' hcq
          exact cap_stop_lt_rej hs c hlt
        · intro m' ua' k' hw' _ hk' hcq
          obtain ⟨-, rfl, hck⟩ := hcell m' ua' _ hw' hcq
          rw [hs] at hk'
          cases hk'
          have hcv : c.val = k := by
            rw [hck]
            simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hk25]
          omega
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
              exact cap_walkInv_flagIt s1 q m x e es inv ua k hw hs hqk
            | nil =>
              rw [he] at ran
              dsimp only at ran
              rw [mem_support_pure_iff] at ran
              subst ran
              exact cap_walkInv_flagIt s1 q m x ua.2 [] inv ua k hw hs hqk
          | some r =>
            rw [hsg] at ran
            dsimp only at ran
            rw [support_map] at ran
            obtain ⟨y, _, rfl⟩ := ran
            refine cap_walkInv_cacheIt s1 q y inv hun ?_ ?_
            · intro m' ua' c' hw' hs' hcq _
              obtain ⟨hm, rfl, rfl⟩ := hcell m' ua' c' hw' hcq
              rw [← hm, hsg] at hs'
              cases hs'
            · intro m' ua' k' hw' hs' _ hcq
              obtain ⟨hm, rfl, -⟩ := hcell m' ua' _ hw' hcq
              rw [← hm, hsg] at hs'
              cases hs'
        · rw [if_neg heq] at ran
          rw [support_map] at ran
          obtain ⟨y, _, rfl⟩ := ran
          refine cap_walkInv_cacheIt s1 q y inv hun ?_ ?_
          · intro m' ua' c' hw' _ hcq hc'
            obtain ⟨-, rfl, rfl⟩ := hcell m' ua' c' hw' hcq
            rw [hs] at hc'
            simp only [Option.all_some, decide_eq_true_eq] at hc'
            exact absurd hc' hlt
          · intro m' ua' k' hw' _ hk' hcq
            obtain ⟨-, rfl, hck⟩ := hcell m' ua' _ hw' hcq
            rw [hs] at hk'
            cases hk'
            have hcv : c.val = k := by
              rw [hck]
              simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hk25]
            exact heq hcv

theorem walkInv_raw97 (q : Query) (s : State97 Salt) (inv : WalkInv tgt s) (out : BitVec 256 × State97 Salt)
    (ran : out ∈ support (raw97 tgt q s)) : WalkInv tgt out.2 := by
  unfold raw97 at ran
  cases hc : s.base.cache q with
  | some y =>
    rw [hc] at ran
    dsimp only at ran
    rw [mem_support_pure_iff] at ran
    subst ran
    exact inv
  | none =>
    rw [hc] at ran
    dsimp only at ran
    cases hq : cellOf q with
    | none =>
      rw [hq] at ran
      dsimp only at ran
      rw [support_map] at ran
      obtain ⟨y, _, rfl⟩ := ran
      refine cap_walkInv_cacheIt s q y inv (fun m x h => absurd h (cap_not_cell q hq m x)) ?_ ?_
      · intro m ua c _ _ hcq _
        exact absurd hcq (by rw [cap_cellQuery]; exact cap_not_cell q hq m _)
      · intro m ua k _ _ _ hcq
        exact cap_not_cell q hq m _ (by rw [← cap_cellQuery]; exact hcq)
    | some mx =>
      rw [hq] at ran
      dsimp only at ran
      rw [mem_support_bind_iff] at ran
      obtain ⟨p, hp, ran⟩ := ran
      obtain ⟨-, -, -, -, -, -, hwm, -, -, -⟩ := cap_touch_fields s mx.1 p hp
      exact cap_walkInv_cellStep q mx.1 mx.2 p.1 p.2 (cap_walkInv_touch s mx.1 p hp inv) hwm
        (cap_cellOf_spec q mx.1 mx.2 hq) out ran

/-! ### `WalkInv` along the signing step -/

theorem cap_signStep_cases (m : Message) (t : List (BitVec 256)) (ua : SecAdvance.Row × BitVec 256)
    (s1 : State97 Salt) (out : SecAdvance.Row × State97 Salt × List (BitVec 256))
    (ran : out ∈ support (signStep97 tgt m t ua s1)) :
    out.2.1 = installIt tgt s1 m out.1 ∧
      ((SecAdvance.stop tgt ua.1 = none ∧ out.1 = ua.1 ∧ out.2.2 = t) ∨
       (∃ k x e, SecAdvance.stop tgt ua.1 = some k ∧ s1.flags m = some (x, e) ∧ out.1 = fillRow tgt ua.1 e ∧
          out.2.2 = t) ∨
       (∃ k d, SecAdvance.stop tgt ua.1 = some k ∧ s1.flags m = none ∧ t = d :: out.2.2 ∧
          out.1 = fillRow tgt ua.1 d) ∨
       (∃ k, SecAdvance.stop tgt ua.1 = some k ∧ s1.flags m = none ∧ t = [] ∧ out.2.2 = [] ∧
          out.1 = fillRow tgt ua.1 ua.2)) := by
  unfold signStep97 at ran
  cases hst : SecAdvance.stop tgt ua.1 with
  | none =>
    rw [hst] at ran
    dsimp only at ran
    rw [mem_support_pure_iff] at ran
    subst ran
    exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | some k =>
    rw [hst] at ran
    dsimp only at ran
    cases hfl : s1.flags m with
    | some xe =>
      rw [hfl] at ran
      dsimp only at ran
      rw [mem_support_pure_iff] at ran
      subst ran
      exact ⟨rfl, Or.inr (Or.inl ⟨k, xe.1, xe.2, rfl, rfl, rfl, rfl⟩)⟩
    | none =>
      rw [hfl] at ran
      dsimp only at ran
      cases t with
      | cons d ds =>
        dsimp only at ran
        rw [mem_support_pure_iff] at ran
        subst ran
        exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨k, d, rfl, rfl, rfl, rfl⟩))⟩
      | nil =>
        dsimp only at ran
        rw [mem_support_pure_iff] at ran
        subst ran
        exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨k, rfl, rfl, rfl, rfl, rfl⟩))⟩

theorem walkInv_sign97 (s : State97 Salt) (m : Message) (t : List (BitVec 256)) (inv : WalkInv tgt s)
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256)) (ran : out ∈ support (sign97 tgt s m t)) :
    WalkInv tgt out.2.1 := by
  unfold sign97 at ran
  cases hs : s.base.signed m with
  | some r =>
    rw [hs] at ran
    dsimp only at ran
    rw [mem_support_pure_iff] at ran
    subst ran
    exact inv
  | none =>
    rw [hs] at ran
    dsimp only at ran
    rw [mem_support_bind_iff] at ran
    obtain ⟨p, hp, ran⟩ := ran
    obtain ⟨-, -, -, -, -, -, hwm, -, -, -⟩ := cap_touch_fields s m p hp
    have inv1 := cap_walkInv_touch s m p hp inv
    have hw1 : p.2.walk m ≠ none := by
      rw [hwm]
      exact Option.some_ne_none _
    rw [(cap_signStep_cases m t p.1 p.2 out ran).1]
    exact cap_walkInv_installIt p.2 m _ inv1 hw1

/-! ### The cap-set invariant along a run (`accepted_on_cap`) -/

theorem cap_acc_nonempty : (Finset.univ.filter fun a : BitVec 256 => hmsgAcceptT tgt a = true).Nonempty := by
  rw [← Finset.card_pos, card_hmsgAcceptT_eq tgt, card_hmsgAccept]
  decide

theorem cap_drawAcc_acc (a : BitVec 256) (ran : a ∈ support (drawAcc tgt)) : hmsgAcceptT tgt a = true := by
  unfold drawAcc uniformOf at ran
  rw [dif_pos (cap_acc_nonempty (tgt := tgt)), support_map] at ran
  obtain ⟨z, _, rfl⟩ := ran
  exact (Finset.mem_filter.mp z.2).2

theorem cap_sampleEarly_acc : ∀ (n : Nat) (es : List (BitVec 256)), es ∈ support (sampleEarly tgt n) →
    ∀ y ∈ es, hmsgAcceptT tgt y = true := by
  intro n
  induction n with
  | zero =>
    intro es h y hy
    simp only [sampleEarly, support_pure, Set.mem_singleton_iff] at h
    subst h
    cases hy
  | succ n ih =>
    intro es h y hy
    simp only [sampleEarly, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨e, he, es', hes', rfl⟩ := h
    rcases List.mem_cons.mp hy with h1 | h1
    · rw [h1]
      exact cap_drawAcc_acc e he
    · exact ih es' hes' y h1

theorem cap_stop_eq_of (r : SecAdvance.Row) (k : Nat) (hk : k < 2 ^ 25)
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
    · rw [rej x h1] at px
      cases px
    · have := hlt k (Nat.zero_le _) h1
      rw [acc_k] at this
      cases this

theorem cap_stop_fillRow (u : SecAdvance.Row) (k : Nat) (hk : SecAdvance.stop tgt u = some k) (d : BitVec 256)
    (hd : hmsgAcceptT tgt d = true) :
    SecAdvance.stop tgt (fillRow tgt u d) = some k ∧ (fillRow tgt u d).2 (Fin.ofNat _ k) = d := by
  have spec := Selective.findCtrAux_spec' _ _ _ _ (show findCtrAux (fun ctr => hmsgAcceptT tgt (u.2 (Fin.ofNat _ ctr)))
    (2 ^ 25) 0 = some k from hk)
  obtain ⟨-, -, hklt, hrej⟩ := spec
  have hk25 : k < 2 ^ 25 := by omega
  have hval : (Fin.ofNat (2 ^ 25) k : SecAdvance.Counter).val = k := Nat.mod_eq_of_lt hk25
  have hrow : fillRow tgt u d =
      (u.1, fun c => if c.val < k then u.2 c else if c.val = k then d else 0) := by
    unfold fillRow
    rw [hk]
  rw [hrow]
  refine ⟨cap_stop_eq_of _ k hk25 ?_ ?_, ?_⟩
  · simp only [hval, lt_irrefl, if_false, if_true, hd]
  · intro c hc
    have hcv : (Fin.ofNat (2 ^ 25) c : SecAdvance.Counter).val = c := Nat.mod_eq_of_lt (hc.trans hk25)
    simp only [hcv, hc, if_true]
    exact hrej c (Nat.zero_le _) hc
  · simp only [hval, lt_irrefl, if_false, if_true]

theorem cap_signedCount_congr {s s' : State97 Salt} (h : s'.base.signed = s.base.signed) :
    signedCount s' = signedCount s := by
  unfold signedCount
  rw [h]

theorem cap_signedCount_install (s1 : State97 Salt) (m : Message) (r : SecAdvance.Row)
    (hs : s1.base.signed m = none) : signedCount (installIt tgt s1 m r) = signedCount s1 + 1 := by
  have key : (Finset.univ.filter fun m' : Message => (Function.update s1.base.signed m (some r) m').isSome) =
      insert m (Finset.univ.filter fun m' : Message => (s1.base.signed m').isSome) := by
    ext m'
    by_cases h : m' = m
    · subst h
      simp [Function.update_self]
    · simp [Function.update_of_ne h, h]
  have hnot : m ∉ (Finset.univ.filter fun m' : Message => (s1.base.signed m').isSome) := by
    simp [hs]
  have hcard := Finset.card_insert_of_notMem hnot
  rw [← key] at hcard
  unfold signedCount
  convert hcard using 3
  exact Iff.rfl

/-- The cap-set bookkeeping of a flagged tape state: the early tape is the unread suffix of `early0`, the digest tape a
suffix of `digest0` read at most once per signed message, every cap / pending / flagged cell is accepted, and every
installed honest cell is a cap cell unless a tape overflowed. -/
structure CapRunInv (tgt : Nat → Nat) (s : TapeState97) : Prop where
  elen : s.1.early0.length = Salt97.EARLY_CAP
  dlen : s.1.digest0.length = LIFETIME
  early_tape : s.1.early = s.1.early0.drop s.1.count
  digest_tape : ∃ j, j ≤ signedCount s.1 ∧ s.2 = s.1.digest0.drop j
  acc0 : ∀ y, (y ∈ s.1.digest0 ∨ y ∈ s.1.early0) → hmsgAcceptT tgt y = true
  pending : ∀ m ua, s.1.walk m = some ua → hmsgAcceptT tgt ua.2 = true
  flagged : ∀ m x e, s.1.flags m = some (x, e) →
    hmsgAcceptT tgt e = true ∧ (e ∈ s.1.early0 ∨ Salt97.EARLY_CAP < s.1.count)
  installed : ∀ m r k, s.1.base.signed m = some r → SecAdvance.stop tgt r = some k →
    (r.2 (Fin.ofNat _ k) ∈ s.1.digest0 ∨ r.2 (Fin.ofNat _ k) ∈ s.1.early0) ∨
      Salt97.EARLY_CAP < s.1.count ∨ LIFETIME < signedCount s.1

theorem cap_cellStep_fields (q : Query) (m : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256)
    (s1 : State97 Salt) (out : BitVec 256 × State97 Salt) (ran : out ∈ support (cellStep97 tgt q m x ua s1)) :
    out.2.base.signed = s1.base.signed ∧ out.2.digest0 = s1.digest0 ∧ out.2.early0 = s1.early0 ∧
      out.2.walk = s1.walk ∧
      ((out.2.count = s1.count ∧ out.2.early = s1.early ∧ out.2.flags = s1.flags) ∨
       (out.2.count = s1.count + 1 ∧ out.2.flags = Function.update s1.flags m (some (x, out.1)) ∧
         (s1.early = out.1 :: out.2.early ∨ (s1.early = [] ∧ out.2.early = [] ∧ out.1 = ua.2)))) := by
  unfold cellStep97 at ran
  cases hwk : walkIdx ua.1.1 x with
  | none =>
    rw [hwk] at ran
    dsimp only at ran
    rw [support_map] at ran
    obtain ⟨y, _, rfl⟩ := ran
    exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | some c =>
    rw [hwk] at ran
    dsimp only at ran
    cases hs : SecAdvance.stop tgt ua.1 with
    | none =>
      rw [hs] at ran
      dsimp only at ran
      rw [mem_support_pure_iff] at ran
      subst ran
      exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | some k =>
      rw [hs] at ran
      dsimp only at ran
      by_cases hlt : c.val < k
      · rw [if_pos hlt] at ran
        rw [mem_support_pure_iff] at ran
        subst ran
        exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · rw [if_neg hlt] at ran
        by_cases heq : c.val = k
        · rw [if_pos heq] at ran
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
              exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, Or.inl rfl⟩⟩
            | nil =>
              rw [he] at ran
              dsimp only at ran
              rw [mem_support_pure_iff] at ran
              subst ran
              exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩
          | some r =>
            rw [hsg] at ran
            dsimp only at ran
            rw [support_map] at ran
            obtain ⟨y, _, rfl⟩ := ran
            exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · rw [if_neg heq] at ran
          rw [support_map] at ran
          obtain ⟨y, _, rfl⟩ := ran
          exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩

theorem cap_raw97_fields (q : Query) (s : State97 Salt) (out : BitVec 256 × State97 Salt)
    (ran : out ∈ support (raw97 tgt q s)) :
    out.2.base.signed = s.base.signed ∧ out.2.digest0 = s.digest0 ∧ out.2.early0 = s.early0 ∧
      (∀ m ua, out.2.walk m = some ua → s.walk m = some ua ∨ ua.2 ∈ support (drawAcc tgt)) ∧
      ((out.2.count = s.count ∧ out.2.early = s.early ∧ out.2.flags = s.flags) ∨
       (∃ m x, out.2.count = s.count + 1 ∧ out.2.flags = Function.update s.flags m (some (x, out.1)) ∧
         (s.early = out.1 :: out.2.early ∨
           (s.early = [] ∧ out.2.early = [] ∧ ∃ ua, out.2.walk m = some ua ∧ out.1 = ua.2)))) := by
  unfold raw97 at ran
  cases hc : s.base.cache q with
  | some y =>
    rw [hc] at ran
    dsimp only at ran
    rw [mem_support_pure_iff] at ran
    subst ran
    exact ⟨rfl, rfl, rfl, fun m ua h => Or.inl h, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | none =>
    rw [hc] at ran
    dsimp only at ran
    cases hq : cellOf q with
    | none =>
      rw [hq] at ran
      dsimp only at ran
      rw [support_map] at ran
      obtain ⟨y, _, rfl⟩ := ran
      exact ⟨rfl, rfl, rfl, fun m ua h => Or.inl h, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | some mx =>
      rw [hq] at ran
      dsimp only at ran
      rw [mem_support_bind_iff] at ran
      obtain ⟨p, hp, ran⟩ := ran
      obtain ⟨hb, he, hf, hcnt, hd, he0, hwm, hwo, hold, hfresh⟩ := cap_touch_fields s mx.1 p hp
      obtain ⟨hsg, hd1, he1, hw1, hcase⟩ := cap_cellStep_fields q mx.1 mx.2 p.1 p.2 out ran
      have hwalk : ∀ m ua, out.2.walk m = some ua → s.walk m = some ua ∨ ua.2 ∈ support (drawAcc tgt) := by
        intro m ua h
        rw [hw1] at h
        by_cases hm : m = mx.1
        · rw [hm, hwm] at h
          cases h
          cases hw : s.walk mx.1 with
          | some ua0 =>
            left
            rw [hold ua0 hw, hm]
            exact hw
          | none =>
            right
            exact hfresh hw
        · left
          rw [← hwo m hm]
          exact h
      refine ⟨hsg.trans (by rw [hb]), hd1.trans hd, he1.trans he0, hwalk, ?_⟩
      rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1.trans hcnt, h2.trans he, h3.trans hf⟩
      · refine Or.inr ⟨mx.1, mx.2, h1.trans (by rw [hcnt]), by rw [h2, hf], ?_⟩
        rcases h3 with h3 | ⟨h3, h4, h5⟩
        · exact Or.inl (he ▸ h3)
        · exact Or.inr ⟨he ▸ h3, h4, p.1, by rw [hw1]; exact hwm, h5⟩

theorem cap_drop_succ {α : Type} (l : List α) (n : Nat) (a : α) (rest : List α) (h : l.drop n = a :: rest) :
    l.drop (n + 1) = rest := by
  rw [← List.tail_drop, h]
  rfl

theorem cap_drop_nil {α : Type} (l : List α) (n : Nat) (h : l.drop n = []) : l.drop (n + 1) = [] := by
  rw [← List.tail_drop, h]
  rfl

theorem cap_inv_raw97 (q : Query) (s : TapeState97) (inv : CapRunInv tgt s) (out : BitVec 256 × State97 Salt)
    (ran : out ∈ support (raw97 tgt q s.1)) : CapRunInv tgt (out.2, s.2) := by
  obtain ⟨hsg, hd, he0, hwalk, hcase⟩ := cap_raw97_fields q s.1 out ran
  have hsc : signedCount out.2 = signedCount s.1 := cap_signedCount_congr hsg
  have hpend : ∀ m ua, out.2.walk m = some ua → hmsgAcceptT tgt ua.2 = true := by
    intro m ua h
    rcases hwalk m ua h with h1 | h1
    · exact inv.pending m ua h1
    · exact cap_drawAcc_acc _ h1
  have hcnt : s.1.count ≤ out.2.count := by
    rcases hcase with ⟨h1, -, -⟩ | ⟨m, x, h1, -, -⟩ <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, hpend, ?_, ?_⟩
  · show out.2.early0.length = _
    rw [he0]
    exact inv.elen
  · show out.2.digest0.length = _
    rw [hd]
    exact inv.dlen
  · show out.2.early = out.2.early0.drop out.2.count
    rw [he0]
    rcases hcase with ⟨h1, h2, -⟩ | ⟨m, x, h1, -, h3⟩
    · rw [h1, h2]
      exact inv.early_tape
    · rw [h1]
      rcases h3 with h3 | ⟨h3, h4, -⟩
      · rw [inv.early_tape] at h3
        exact (cap_drop_succ _ _ _ _ h3).symm
      · rw [inv.early_tape] at h3
        rw [h4]
        exact (cap_drop_nil _ _ h3).symm
  · obtain ⟨j, hj, ht⟩ := inv.digest_tape
    refine ⟨j, ?_, ?_⟩
    · show j ≤ signedCount out.2
      rw [hsc]
      exact hj
    · show s.2 = out.2.digest0.drop j
      rw [hd]
      exact ht
  · intro y hy
    rw [hd, he0] at hy
    exact inv.acc0 y hy
  · intro m x e hfl
    change out.2.flags m = some (x, e) at hfl
    change hmsgAcceptT tgt e = true ∧ (e ∈ out.2.early0 ∨ Salt97.EARLY_CAP < out.2.count)
    rcases hcase with ⟨h1, -, h3⟩ | ⟨m0, x0, h1, h2, h3⟩
    · rw [h3] at hfl
      obtain ⟨ha, hm⟩ := inv.flagged m x e hfl
      refine ⟨ha, ?_⟩
      rw [he0, h1]
      exact hm
    · rw [h2] at hfl
      by_cases hm : m = m0
      · rw [hm, Function.update_self] at hfl
        cases hfl
        rcases h3 with h3 | ⟨h3, -, ua, hua, h5⟩
        · have hmem : out.1 ∈ s.1.early0 := by
            have : out.1 ∈ s.1.early := by rw [h3]; exact List.mem_cons_self ..
            rw [inv.early_tape] at this
            exact List.mem_of_mem_drop this
          refine ⟨inv.acc0 _ (Or.inr hmem), Or.inl ?_⟩
          rw [he0]
          exact hmem
        · refine ⟨by rw [h5]; exact hpend m0 ua hua, Or.inr ?_⟩
          rw [inv.early_tape] at h3
          have hlen := List.drop_eq_nil_iff.mp h3
          rw [inv.elen] at hlen
          rw [h1]
          omega
      · rw [Function.update_of_ne hm] at hfl
        obtain ⟨ha, hm'⟩ := inv.flagged m x e hfl
        refine ⟨ha, ?_⟩
        rw [he0]
        rcases hm' with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
  · intro m r k hr hk
    change out.2.base.signed m = some r at hr
    change (r.2 (Fin.ofNat _ k) ∈ out.2.digest0 ∨ r.2 (Fin.ofNat _ k) ∈ out.2.early0) ∨
      Salt97.EARLY_CAP < out.2.count ∨ LIFETIME < signedCount out.2
    rw [hsg] at hr
    rcases inv.installed m r k hr hk with h | h | h
    · left
      rw [hd, he0]
      exact h
    · right; left
      omega
    · right; right
      rw [hsc]
      exact h

theorem cap_raw_signed (b : SecAdvance.State) (q : Query) (w : BitVec 256 × SecAdvance.State)
    (hw : w ∈ support (SecAdvance.raw q b)) : w.2.signed = b.signed := by
  rw [SecAdvance.raw, support_map] at hw
  obtain ⟨_, _, rfl⟩ := hw
  rfl

theorem cap_inv_base (s : TapeState97) (inv : CapRunInv tgt s) (b : SecAdvance.State)
    (hb : b.signed = s.1.base.signed) : CapRunInv tgt ({ s.1 with base := b }, s.2) := by
  have hsc : signedCount { s.1 with base := b } = signedCount s.1 := cap_signedCount_congr hb
  refine ⟨inv.elen, inv.dlen, inv.early_tape, ?_, inv.acc0, inv.pending, inv.flagged, ?_⟩
  · obtain ⟨j, hj, ht⟩ := inv.digest_tape
    exact ⟨j, by rw [hsc]; exact hj, ht⟩
  · intro m r k hr hk
    change b.signed m = some r at hr
    rw [hb] at hr
    rcases inv.installed m r k hr hk with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by rw [hsc]; exact h))

theorem cap_installIt_fields (s : State97 Salt) (m : Message) (r : SecAdvance.Row) :
    (installIt tgt s m r).early0 = s.early0 ∧ (installIt tgt s m r).digest0 = s.digest0 ∧
      (installIt tgt s m r).early = s.early ∧ (installIt tgt s m r).count = s.count ∧
      (installIt tgt s m r).flags = s.flags ∧ (installIt tgt s m r).walk = s.walk := by
  obtain ⟨b, w, e, f, c, d0, e0⟩ := s
  show (installIt tgt ⟨b, w, e, f, c, d0, e0⟩ m r).early0 = e0 ∧
    (installIt tgt ⟨b, w, e, f, c, d0, e0⟩ m r).digest0 = d0 ∧
    (installIt tgt ⟨b, w, e, f, c, d0, e0⟩ m r).early = e ∧
    (installIt tgt ⟨b, w, e, f, c, d0, e0⟩ m r).count = c ∧
    (installIt tgt ⟨b, w, e, f, c, d0, e0⟩ m r).flags = f ∧
    (installIt tgt ⟨b, w, e, f, c, d0, e0⟩ m r).walk = w
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cap_installIt_base (s : State97 Salt) (m : Message) (r : SecAdvance.Row) :
    (installIt tgt s m r).base = SecAdvance.install tgt s.base m r := by
  obtain ⟨b, w, e, f, c, d0, e0⟩ := s
  show (installIt tgt ⟨b, w, e, f, c, d0, e0⟩ m r).base = SecAdvance.install tgt b m r
  rfl

theorem cap_inv_sign97 (m : Message) (s : TapeState97) (inv : CapRunInv tgt s)
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256)) (ran : out ∈ support (sign97 tgt s.1 m s.2)) :
    CapRunInv tgt (out.2.1, out.2.2) := by
  unfold sign97 at ran
  cases hs : s.1.base.signed m with
  | some r =>
    rw [hs] at ran
    dsimp only at ran
    rw [mem_support_pure_iff] at ran
    subst ran
    exact inv
  | none =>
    rw [hs] at ran
    dsimp only at ran
    rw [mem_support_bind_iff] at ran
    obtain ⟨p, hp, ran⟩ := ran
    obtain ⟨hb, he, hf, hcnt, hd, he0, hwm, hwo, hold, hfresh⟩ := cap_touch_fields s.1 m p hp
    obtain ⟨hinst, hcase⟩ := cap_signStep_cases m s.2 p.1 p.2 out ran
    have hpa : hmsgAcceptT tgt p.1.2 = true := by
      cases hw : s.1.walk m with
      | some ua0 =>
        rw [hold ua0 hw]
        exact inv.pending m ua0 hw
      | none => exact cap_drawAcc_acc _ (hfresh hw)
    have hs1 : p.2.base.signed m = none := by rw [hb]; exact hs
    have hsc : signedCount out.2.1 = signedCount s.1 + 1 := by
      rw [hinst, cap_signedCount_install p.2 m out.1 hs1, cap_signedCount_congr (s := s.1) (s' := p.2) (by rw [hb])]
    have hfi := cap_installIt_fields (tgt := tgt) p.2 m out.1
    have f_e0 : out.2.1.early0 = s.1.early0 := by rw [hinst, hfi.1]; exact he0
    have f_d0 : out.2.1.digest0 = s.1.digest0 := by rw [hinst, hfi.2.1]; exact hd
    have f_early : out.2.1.early = s.1.early := by rw [hinst, hfi.2.2.1]; exact he
    have f_cnt : out.2.1.count = s.1.count := by rw [hinst, hfi.2.2.2.1]; exact hcnt
    have f_flags : out.2.1.flags = s.1.flags := by rw [hinst, hfi.2.2.2.2.1]; exact hf
    have f_walk : out.2.1.walk = p.2.walk := by rw [hinst, hfi.2.2.2.2.2]
    have f_sm : out.2.1.base.signed m = some out.1 := by
      rw [hinst, cap_installIt_base]
      exact Function.update_self ..
    have f_so : ∀ m', m' ≠ m → out.2.1.base.signed m' = s.1.base.signed m' := by
      intro m' hm
      rw [hinst, cap_installIt_base]
      show Function.update p.2.base.signed m (some out.1) m' = _
      rw [Function.update_of_ne hm, hb]
    obtain ⟨j, hj, ht⟩ := inv.digest_tape
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show out.2.1.early0.length = _
      rw [f_e0]
      exact inv.elen
    · show out.2.1.digest0.length = _
      rw [f_d0]
      exact inv.dlen
    · show out.2.1.early = out.2.1.early0.drop out.2.1.count
      rw [f_early, f_e0, f_cnt]
      exact inv.early_tape
    · show ∃ j, j ≤ signedCount out.2.1 ∧ out.2.2 = out.2.1.digest0.drop j
      rw [hsc, f_d0]
      rcases hcase with ⟨-, -, h3⟩ | ⟨-, -, -, -, -, -, h4⟩ | ⟨-, d, -, -, h3, -⟩ | ⟨-, -, -, h3, h4, -⟩
      · exact ⟨j, by omega, by rw [h3]; exact ht⟩
      · exact ⟨j, by omega, by rw [h4]; exact ht⟩
      · rw [h3] at ht
        exact ⟨j + 1, by omega, (cap_drop_succ _ _ _ _ ht.symm).symm⟩
      · rw [h3] at ht
        exact ⟨j, by omega, by rw [h4]; exact ht⟩
    · intro y hy
      change y ∈ out.2.1.digest0 ∨ y ∈ out.2.1.early0 at hy
      rw [f_d0, f_e0] at hy
      exact inv.acc0 y hy
    · intro m' ua h
      change out.2.1.walk m' = some ua at h
      rw [f_walk] at h
      by_cases hm : m' = m
      · rw [hm, hwm] at h
        cases h
        exact hpa
      · rw [hwo m' hm] at h
        exact inv.pending m' ua h
    · intro m' x e h
      change out.2.1.flags m' = some (x, e) at h
      change hmsgAcceptT tgt e = true ∧ (e ∈ out.2.1.early0 ∨ Salt97.EARLY_CAP < out.2.1.count)
      rw [f_flags] at h
      rw [f_e0, f_cnt]
      exact inv.flagged m' x e h
    · intro m' r k hr hk
      change out.2.1.base.signed m' = some r at hr
      change (r.2 (Fin.ofNat _ k) ∈ out.2.1.digest0 ∨ r.2 (Fin.ofNat _ k) ∈ out.2.1.early0) ∨
        Salt97.EARLY_CAP < out.2.1.count ∨ LIFETIME < signedCount out.2.1
      rw [f_d0, f_e0, f_cnt, hsc]
      by_cases hm : m' = m
      · rw [hm, f_sm] at hr
        cases hr
        rcases hcase with ⟨h1, h2, -⟩ | ⟨k0, x, e, h1, h2, h3, -⟩ | ⟨k0, d, h1, -, h3, h4⟩ |
            ⟨k0, h1, -, h3, -, h4⟩
        · rw [h2, h1] at hk
          cases hk
        · rw [hf] at h2
          obtain ⟨hacc, hmem⟩ := inv.flagged m x e h2
          obtain ⟨hst, hcell⟩ := cap_stop_fillRow p.1.1 k0 h1 e hacc
          rw [h3] at hk ⊢
          rw [hst] at hk
          cases hk
          rw [hcell]
          rcases hmem with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl h)
        · rw [h3] at ht
          have hdm : d ∈ s.1.digest0 := by
            have : d ∈ s.1.digest0.drop j := by rw [← ht]; exact List.mem_cons_self ..
            exact List.mem_of_mem_drop this
          obtain ⟨hst, hcell⟩ := cap_stop_fillRow p.1.1 k0 h1 d (inv.acc0 d (Or.inl hdm))
          rw [h4] at hk ⊢
          rw [hst] at hk
          cases hk
          rw [hcell]
          exact Or.inl (Or.inl hdm)
        · rw [h3] at ht
          have hlen := List.drop_eq_nil_iff.mp ht.symm
          rw [inv.dlen] at hlen
          exact Or.inr (Or.inr (by omega))
      · rw [f_so m' hm] at hr
        rcases inv.installed m' r k hr hk with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by omega))

theorem cap_step_inv (q : SecAdvance.TapeSpec.Domain) (s : TapeState97) (inv : CapRunInv tgt s)
    (out : SecAdvance.TapeSpec.Range q × TapeState97) (ran : out ∈ support ((step97 tgt) q s)) :
    CapRunInv tgt out.2 := by
  rcases q with ((n | q) | m)
  · simp only [step97, programmed97, StateT.run] at ran
    rw [support_map] at ran
    obtain ⟨z, hz, rfl⟩ := ran
    rw [support_map] at hz
    obtain ⟨x, _, rfl⟩ := hz
    exact inv
  · by_cases htag : tagOf q = 3
    · simp only [step97, programmed97, htag, if_true, StateT.run] at ran
      rw [support_map] at ran
      obtain ⟨z, hz, rfl⟩ := ran
      exact cap_inv_raw97 q s inv z hz
    · simp only [step97, programmed97, htag, if_false, StateT.run] at ran
      rw [support_map] at ran
      obtain ⟨z, hz, rfl⟩ := ran
      rw [support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact cap_inv_base s inv w.2 (cap_raw_signed s.1.base q w hw)
  · exact cap_inv_sign97 m s inv out ran

theorem cap_observe97_inv {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α)
    (s : TapeState97) (hs : CapRunInv tgt s) (z : Observed97 α) (ran : z ∈ support ((observe97 tgt) h p s)) :
    CapRunInv tgt z.state := by
  induction p using OracleComp.inductionOn generalizing s z with
  | pure a =>
    rw [observe97_pure, mem_support_pure_iff] at ran
    subst ran
    exact hs
  | query_bind q k ih =>
    rw [observe97_query_bind, mem_support_bind_iff] at ran
    obtain ⟨x, hx, ran⟩ := ran
    rw [support_map] at ran
    obtain ⟨w, hw, rfl⟩ := ran
    exact ih x.1 x.2 (cap_step_inv q s hs x hx) w hw

theorem cap_init (d e : List (BitVec 256)) (hd : d ∈ support (sampleEarly tgt LIFETIME))
    (he : e ∈ support (sampleEarly tgt Salt97.EARLY_CAP)) : CapRunInv tgt (init97 d e, d) := by
  refine ⟨sampleEarly_length tgt he, sampleEarly_length tgt hd, rfl, ⟨0, Nat.zero_le _, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases hy with hy | hy
    · exact cap_sampleEarly_acc _ d hd y hy
    · exact cap_sampleEarly_acc _ e he y hy
  · intro m ua h
    cases h
  · intro m x e' h
    cases h
  · intro m r k h
    cases h

/-- **I1 / S6, run level** (FromTape / onTape_sign counterpart). On every run of the observed game with at most
`EARLY_CAP` early hits and at most `LIFETIME` signed messages, the accepted cell of every installed row is in the cap
set `capHistory digest0 early0`. -/
theorem accepted_on_cap (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address) (a : F5Adversary)
    (Q : Nat) (z : ObservedGame97) (ran : z ∈ support ((sampleObservedGame97 tgt) g hi a Q))
    (flags : flagCount z ≤ Salt97.EARLY_CAP) (signs : signedCount z.state.1 ≤ LIFETIME) :
    ∀ m r k, z.state.1.base.signed m = some r → SecAdvance.stop tgt r = some k →
      decodeHMsg (r.2 (Fin.ofNat _ k)) ∈ capHistory z.state.1.digest0 z.state.1.early0 := by
  intro m r k hsig hstop
  rw [sampleObservedGame97, mem_support_bind_iff] at ran
  obtain ⟨d, hd, ran⟩ := ran
  rw [mem_support_bind_iff] at ran
  obtain ⟨e, he, ran⟩ := ran
  have inv := cap_observe97_inv (capHistory d e) (tapeBlindGame g hi a Q) (init97 d e, d) (cap_init d e hd he) z ran
  have hflags : ¬ Salt97.EARLY_CAP < z.state.1.count := not_lt.mpr flags
  have hsigns : ¬ LIFETIME < signedCount z.state.1 := not_lt.mpr signs
  rcases inv.installed m r k hsig hstop with (h | h) | h | h
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  · exact absurd h hflags
  · exact absurd h hsigns


end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Laws
