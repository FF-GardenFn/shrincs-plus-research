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

/-! ### Local helpers -/

private theorem p5_touch_fields {G : Type} (s : State97 G) (m : Message) (x : (SecAdvance.Row × BitVec 256) × State97 G)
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

/-- The installed row of a touched message stops at its eager honest index and carries the digest there. -/
private theorem p5_stop_fillRow (u : SecAdvance.Row) (k : Nat) (hk : SecAdvance.stop tgt u = some k) (d : BitVec 256)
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

/-- The post-touch body of `raw97` keeps the flag bookkeeping, or records one early hit. -/
private theorem p5_cellStep_flag (q : Query) (m : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256)
    (s1 : State97 Salt) (out : BitVec 256 × State97 Salt) (ran : out ∈ support (cellStep97 tgt q m x ua s1)) :
    (out.2.count = s1.count ∧ out.2.early = s1.early ∧ out.2.flags = s1.flags) ∨
    (out.2.count = s1.count + 1 ∧
      ((s1.early = out.1 :: out.2.early) ∨ (s1.early = [] ∧ out.2.early = []))) := by
  have fresh : ∀ (p : ProbComp (BitVec 256)), out ∈ support ((fun y => (y, cacheIt s1 q y)) <$> p) →
      out.2.count = s1.count ∧ out.2.early = s1.early ∧ out.2.flags = s1.flags := by
    intro p h
    rw [support_map] at h
    obtain ⟨y, _, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  have cached : ∀ (y : BitVec 256),
      out ∈ support (pure (y, cacheIt s1 q y) : ProbComp (BitVec 256 × State97 Salt)) →
      out.2.count = s1.count ∧ out.2.early = s1.early ∧ out.2.flags = s1.flags := by
    intro y h
    simp only [support_pure, Set.mem_singleton_iff] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  unfold cellStep97 at ran
  cases hw : walkIdx ua.1.1 x with
  | none =>
    rw [hw] at ran
    dsimp only at ran
    exact Or.inl (fresh _ ran)
  | some c =>
    rw [hw] at ran
    dsimp only at ran
    cases hk : SecAdvance.stop tgt ua.1 with
    | none =>
      rw [hk] at ran
      dsimp only at ran
      exact Or.inl (cached _ ran)
    | some k =>
      rw [hk] at ran
      dsimp only at ran
      by_cases h1 : c.val < k
      · rw [if_pos h1] at ran
        exact Or.inl (cached _ ran)
      · rw [if_neg h1] at ran
        by_cases h2 : c.val = k
        · rw [if_pos h2] at ran
          cases hsg : s1.base.signed m with
          | some r =>
            rw [hsg] at ran
            dsimp only at ran
            exact Or.inl (fresh _ ran)
          | none =>
            rw [hsg] at ran
            dsimp only at ran
            cases hes : s1.early with
            | cons e es =>
              rw [hes] at ran
              dsimp only at ran
              simp only [support_pure, Set.mem_singleton_iff] at ran
              subst ran
              exact Or.inr ⟨rfl, Or.inl rfl⟩
            | nil =>
              rw [hes] at ran
              dsimp only at ran
              simp only [support_pure, Set.mem_singleton_iff] at ran
              subst ran
              exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
        · rw [if_neg h2] at ran
          exact Or.inl (fresh _ ran)

theorem walkInv_init (d e : List (BitVec 256)) : WalkInv tgt (init97 d e) := by
  refine ⟨fun m _ => ⟨rfl, rfl, fun x => rfl⟩, fun m ua h => ?_, fun m ua k h => ?_⟩
  · simp [init97] at h
  · simp [init97] at h

/-- **I2** (TapeWithin length clause): a first signing reads at most one digest cell. -/
theorem sign97_tape (s : State97 Salt) (m : Message) (t : List (BitVec 256))
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256)) (ran : out ∈ support (sign97 tgt s m t)) :
    out.2.2 = t ∨ ∃ d, t = d :: out.2.2 := by
  unfold sign97 at ran
  cases hsg : s.base.signed m with
  | some r =>
    rw [hsg] at ran
    simp only [support_pure, Set.mem_singleton_iff] at ran
    subst ran; exact Or.inl rfl
  | none =>
    rw [hsg] at ran
    dsimp only at ran
    rw [mem_support_bind_iff] at ran
    obtain ⟨p, _, ran⟩ := ran
    unfold signStep97 at ran
    cases hk : SecAdvance.stop tgt p.1.1 with
    | none =>
      rw [hk] at ran
      simp only [support_pure, Set.mem_singleton_iff] at ran
      subst ran; exact Or.inl rfl
    | some k =>
      rw [hk] at ran
      dsimp only at ran
      cases hfl : p.2.flags m with
      | some xe =>
        rw [hfl] at ran
        simp only [support_pure, Set.mem_singleton_iff] at ran
        subst ran; exact Or.inl rfl
      | none =>
        rw [hfl] at ran
        dsimp only at ran
        cases t with
        | cons d ds =>
          dsimp only at ran
          simp only [support_pure, Set.mem_singleton_iff] at ran
          subst ran; exact Or.inr ⟨d, rfl⟩
        | nil =>
          dsimp only at ran
          simp only [support_pure, Set.mem_singleton_iff] at ran
          subst ran; exact Or.inl rfl

/-- **I1, one step** (Q1 / Q2): under `WalkInv`, with accepted flagged cells and an accepted digest tape (both hold on
the observed game: every tape cell is a `drawAcc` sample), the accepted cell installed by a first signing (at the row's
stop index) is the flagged early cell, or the head of the digest tape (consumed), or, only when the digest tape is
empty, a fresh accepted draw. -/
theorem sign97_digest (s : State97 Salt) (m : Message) (t : List (BitVec 256)) (inv : WalkInv tgt s)
    (unsigned : s.base.signed m = none)
    (flagAcc : ∀ x e, s.flags m = some (x, e) → hmsgAcceptT tgt e = true)
    (tapeAcc : ∀ d ∈ t, hmsgAcceptT tgt d = true)
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256)) (ran : out ∈ support (sign97 tgt s m t))
    (k : Nat) (hk : SecAdvance.stop tgt out.1 = some k) :
    (∃ x, s.flags m = some (x, out.1.2 (Fin.ofNat _ k)) ∧ out.2.2 = t) ∨
    (s.flags m = none ∧ t = out.1.2 (Fin.ofNat _ k) :: out.2.2) ∨
    (s.flags m = none ∧ t = [] ∧ out.2.2 = []) := by
  unfold sign97 at ran
  rw [unsigned] at ran
  dsimp only at ran
  rw [mem_support_bind_iff] at ran
  obtain ⟨p, hts, ran⟩ := ran
  obtain ⟨-, -, hf, -, -, -, -, -, -⟩ := p5_touch_fields s m p hts
  unfold signStep97 at ran
  cases hstop : SecAdvance.stop tgt p.1.1 with
  | none =>
    rw [hstop] at ran
    simp only [support_pure, Set.mem_singleton_iff] at ran
    subst ran
    simp only at hk
    rw [hstop] at hk
    cases hk
  | some k0 =>
    rw [hstop] at ran
    dsimp only at ran
    cases hfl : p.2.flags m with
    | some xe =>
      obtain ⟨x, e⟩ := xe
      rw [hfl] at ran
      simp only [support_pure, Set.mem_singleton_iff] at ran
      subst ran
      have he : hmsgAcceptT tgt e = true := flagAcc x e (by rw [← hf]; exact hfl)
      obtain ⟨hs, hd⟩ := p5_stop_fillRow p.1.1 k0 hstop e he
      simp only at hk
      rw [hs] at hk
      cases hk
      exact Or.inl ⟨x, by rw [← hf, hfl, hd], rfl⟩
    | none =>
      rw [hfl] at ran
      dsimp only at ran
      cases t with
      | cons d ds =>
        dsimp only at ran
        simp only [support_pure, Set.mem_singleton_iff] at ran
        subst ran
        obtain ⟨hs, hd⟩ := p5_stop_fillRow p.1.1 k0 hstop d (tapeAcc d (List.mem_cons_self ..))
        simp only at hk
        rw [hs] at hk
        cases hk
        exact Or.inr (Or.inl ⟨by rw [← hf, hfl], by simp only [hd]⟩)
      | nil =>
        dsimp only at ran
        simp only [support_pure, Set.mem_singleton_iff] at ran
        subst ran
        exact Or.inr (Or.inr ⟨by rw [← hf, hfl], rfl, rfl⟩)

/-- **I1, raw step** (Q2): an early hit reads the head of the early tape, or, only when the early tape is empty, a
fresh accepted draw (that hit then makes `count > EARLY_CAP` on the presampled game). Other steps keep the count. -/
theorem raw97_flag (q : Query) (s : State97 Salt) (out : BitVec 256 × State97 Salt)
    (ran : out ∈ support (raw97 tgt q s)) :
    (out.2.count = s.count ∧ out.2.early = s.early ∧ out.2.flags = s.flags) ∨
    (out.2.count = s.count + 1 ∧
      ((s.early = out.1 :: out.2.early) ∨ (s.early = [] ∧ out.2.early = []))) := by
  unfold raw97 at ran
  cases hc : s.base.cache q with
  | some y =>
    rw [hc] at ran
    simp only [support_pure, Set.mem_singleton_iff] at ran
    subst ran; exact Or.inl ⟨rfl, rfl, rfl⟩
  | none =>
    rw [hc] at ran
    dsimp only at ran
    cases hq : cellOf q with
    | none =>
      rw [hq] at ran
      dsimp only at ran
      rw [support_map] at ran
      obtain ⟨y, _, rfl⟩ := ran
      exact Or.inl ⟨rfl, rfl, rfl⟩
    | some mx =>
      rw [hq] at ran
      dsimp only at ran
      rw [mem_support_bind_iff] at ran
      obtain ⟨p, hts, ran⟩ := ran
      obtain ⟨-, he, hf, hcnt, -, -, -, -, -⟩ := p5_touch_fields s mx.1 p hts
      rcases p5_cellStep_flag q mx.1 mx.2 p.1 p.2 out ran with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.trans hcnt, h2.trans he, h3.trans hf⟩
      · refine Or.inr ⟨by rw [h1, hcnt], ?_⟩
        rw [← he]; exact h2


end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Laws
