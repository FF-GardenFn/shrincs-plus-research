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

/-! ## Helpers for `presample97`. Every `walkIdx` / `stop` discriminant stays opaque: the matches of
`cellStep97` / `signStep97` are exposed once, through `cellStep97_nf` / `signStep97_nf`, with variable
discriminants. -/

namespace Presample97A

/-! ### A. One-step normal forms -/

/-- Early-hit predicate of the cell `(m, x)` of a touched message with eager row `u`. -/
def hitC (tgt : Nat → Nat) (u : SecAdvance.Row) (x : Salt) (sg : Option SecAdvance.Row) : Prop :=
  sg = none ∧ ∃ c : SecAdvance.Counter, walkIdx u.1 x = some c ∧ SecAdvance.stop tgt u = some c.val

/-- Non-hit answer, variable discriminants. -/
noncomputable def ansAux (u : SecAdvance.Row) (o : Option SecAdvance.Counter) (st : Option Nat) :
    ProbComp (BitVec 256) :=
  match o with
  | none => $ᵗ BitVec 256
  | some c =>
    match st with
    | none => pure (u.2 c)
    | some k => if c.val < k then pure (u.2 c) else $ᵗ BitVec 256

/-- The non-hit answer of the cell `(m, x)` of a touched message with eager row `u`. -/
noncomputable def cellAns (tgt : Nat → Nat) (u : SecAdvance.Row) (x : Salt) : ProbComp (BitVec 256) :=
  ansAux u (walkIdx u.1 x) (SecAdvance.stop tgt u)

/-- The early-hit step: the next early cell, else the pending value `a`. -/
def hitStep (q : Query) (m : Message) (x : Salt) (a : BitVec 256) (s1 : State97 Salt) :
    ProbComp (BitVec 256 × State97 Salt) :=
  match s1.early with
  | e :: es => pure (e, flagIt s1 q m x e es)
  | [] => pure (a, flagIt s1 q m x a [])

theorem cellStep97_nf (tgt : Nat → Nat) (q : Query) (m : Message) (x : Salt)
    (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt) :
    cellStep97 tgt q m x ua s1 =
      @ite _ (hitC tgt ua.1 x (s1.base.signed m)) (Classical.propDecidable _) (hitStep q m x ua.2 s1)
        ((fun y => (y, cacheIt s1 q y)) <$> cellAns tgt ua.1 x) := by
  unfold cellStep97
  cases hw : walkIdx ua.1.1 x with
  | none =>
    dsimp only
    rw [if_neg (by rintro ⟨_, c, hc, _⟩; rw [hw] at hc; cases hc)]
    unfold cellAns
    rw [hw]
    rfl
  | some c =>
    dsimp only
    cases hk : SecAdvance.stop tgt ua.1 with
    | none =>
      dsimp only
      rw [if_neg (by rintro ⟨_, c', hc, hs⟩; rw [hk] at hs; cases hs)]
      unfold cellAns
      rw [hw, hk]
      rfl
    | some k =>
      dsimp only
      by_cases hlt : c.val < k
      · rw [if_pos hlt]
        rw [if_neg (by
          rintro ⟨_, c', hc, hs⟩
          rw [hw] at hc; cases hc
          rw [hk] at hs; cases hs
          exact absurd hlt (lt_irrefl _))]
        unfold cellAns
        rw [hw, hk]
        simp only [ansAux, if_pos hlt, map_pure]
      · rw [if_neg hlt]
        by_cases heq : c.val = k
        · rw [if_pos heq]
          cases hsg : s1.base.signed m with
          | none =>
            dsimp only
            rw [if_pos ⟨rfl, c, hw, by rw [hk, heq]⟩]
            unfold hitStep
            rfl
          | some r =>
            dsimp only
            rw [if_neg (by rintro ⟨h0, _⟩; cases h0)]
            unfold cellAns
            rw [hw, hk]
            simp only [ansAux, if_neg hlt]
        · rw [if_neg heq]
          rw [if_neg (by
            rintro ⟨_, c', hc, hs⟩
            rw [hw] at hc; cases hc
            rw [hk] at hs; cases hs
            exact heq rfl)]
          unfold cellAns
          rw [hw, hk]
          simp only [ansAux, if_neg hlt]

/-- Signing reads the pending value / digest tape exactly when the honest index exists and `m` is unflagged. -/
def useS (tgt : Nat → Nat) (u : SecAdvance.Row) (fl : Option (Salt × BitVec 256)) : Prop :=
  SecAdvance.stop tgt u ≠ none ∧ fl = none

/-- The reading signing step: the next digest cell, else the pending value. -/
noncomputable def useStep (tgt : Nat → Nat) (m : Message) (t : List (BitVec 256))
    (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt) :
    ProbComp (SecAdvance.Row × State97 Salt × List (BitVec 256)) :=
  match t with
  | d :: ds => pure (fillRow tgt ua.1 d, installIt tgt s1 m (fillRow tgt ua.1 d), ds)
  | [] => pure (fillRow tgt ua.1 ua.2, installIt tgt s1 m (fillRow tgt ua.1 ua.2), [])

/-- The installed row of a non-reading signing step. -/
def srow (tgt : Nat → Nat) (u : SecAdvance.Row) (fl : Option (Salt × BitVec 256)) : SecAdvance.Row :=
  match fl with
  | some xe => fillRow tgt u xe.2
  | none => u

theorem signStep97_nf (tgt : Nat → Nat) (m : Message) (t : List (BitVec 256))
    (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt) :
    signStep97 tgt m t ua s1 =
      @ite _ (useS tgt ua.1 (s1.flags m)) (Classical.propDecidable _) (useStep tgt m t ua s1)
        (pure (srow tgt ua.1 (s1.flags m), installIt tgt s1 m (srow tgt ua.1 (s1.flags m)), t)) := by
  unfold signStep97
  cases hk : SecAdvance.stop tgt ua.1 with
  | none =>
    dsimp only
    rw [if_neg (by rintro ⟨h0, _⟩; exact h0 hk)]
    have hrow : srow tgt ua.1 (s1.flags m) = ua.1 := by
      unfold srow
      cases s1.flags m with
      | none => rfl
      | some xe =>
        dsimp only
        unfold fillRow
        rw [hk]
    rw [hrow]
  | some k =>
    dsimp only
    cases hf : s1.flags m with
    | some xe =>
      dsimp only
      rw [if_neg (by rintro ⟨_, h1⟩; cases h1)]
      rfl
    | none =>
      dsimp only
      rw [if_pos ⟨(fun h => by rw [hk] at h; cases h), rfl⟩]
      unfold useStep
      cases t <;> rfl

theorem cellOf_spec {q : Query} {m : Message} {x : Salt} (h : cellOf q = some (m, x)) : cell97 m x = q := by
  unfold cellOf at h
  by_cases hq : ∃ p : Message × Salt, cell97 p.1 p.2 = q
  · rw [dif_pos hq] at h
    have hs := Classical.choose_spec hq
    rw [Option.some.injEq] at h
    rw [h] at hs
    exact hs
  · rw [dif_neg hq] at h
    cases h

theorem walkIdx_spec {y : BitVec 256} {x : Salt} {c : SecAdvance.Counter} (h : walkIdx y x = some c) :
    foldSalt (saltOf y) c.val = x := by
  unfold walkIdx at h
  by_cases hq : ∃ c : SecAdvance.Counter, foldSalt (saltOf y) c.val = x
  · rw [dif_pos hq] at h
    have hs := Classical.choose_spec hq
    rw [Option.some.injEq] at h
    rw [h] at hs
    exact hs
  · rw [dif_neg hq] at h
    cases h

/-- The query of an early hit is the honest cell. -/
theorem hit_query {q : Query} {m : Message} {x : Salt} {u : SecAdvance.Row} {sg : Option SecAdvance.Row}
    (hco : cellOf q = some (m, x)) (hh : hitC tgt u x sg) {k : Nat} (hk : SecAdvance.stop tgt u = some k) :
    cell97 m (foldSalt (saltOf u.1) k) = q := by
  obtain ⟨_, c, hc, hs⟩ := hh
  rw [hk] at hs
  cases hs
  rw [walkIdx_spec hc]
  exact cellOf_spec hco

theorem raw97_cached {q : Query} {S : State97 Salt} {y : BitVec 256} (h : S.base.cache q = some y) :
    raw97 tgt q S = pure (y, S) := by
  unfold raw97
  rw [h]

theorem raw97_fresh {q : Query} {S : State97 Salt} (h : S.base.cache q = none) (h2 : cellOf q = none) :
    raw97 tgt q S = (fun y => (y, cacheIt S q y)) <$> ($ᵗ BitVec 256) := by
  unfold raw97
  rw [h]
  dsimp only
  rw [h2]

theorem raw97_cell {q : Query} {S : State97 Salt} {m : Message} {x : Salt} (h : S.base.cache q = none)
    (h2 : cellOf q = some (m, x)) :
    raw97 tgt q S = touch S m tgt >>= fun p => cellStep97 tgt q m x p.1 p.2 := by
  unfold raw97
  rw [h]
  dsimp only
  rw [h2]

theorem touch_some {S : State97 Salt} {m : Message} {ua : SecAdvance.Row × BitVec 256} (h : S.walk m = some ua) :
    touch S m tgt = pure (ua, S) := by
  unfold touch
  rw [h]

theorem touch_none {S : State97 Salt} {m : Message} (h : S.walk m = none) :
    touch S m tgt = SecAdvance.draw >>= fun u => drawAcc tgt >>= fun a => pure ((u, a), touchIt S m u a) := by
  unfold touch
  rw [h]

theorem sign97_signed {S : State97 Salt} {m : Message} {t : List (BitVec 256)} {r : SecAdvance.Row}
    (h : S.base.signed m = some r) : sign97 tgt S m t = pure (r, S, t) := by
  unfold sign97
  rw [h]

theorem sign97_unsigned {S : State97 Salt} {m : Message} {t : List (BitVec 256)} (h : S.base.signed m = none) :
    sign97 tgt S m t = touch S m tgt >>= fun p => signStep97 tgt m t p.1 p.2 := by
  unfold sign97
  rw [h]

theorem step97_coin (n0 : Nat) (S : State97 Salt) (t : List (BitVec 256)) :
    step97 tgt (.inl (.inl n0)) (S, t) = (fun x => (x, S, t)) <$> (query (spec := unifSpec) n0 : ProbComp _) := by
  simp only [step97, programmed97, StateT.run, Functor.map_map]
  rfl

theorem step97_hash {q : Query} (hq : tagOf q ≠ 3) (S : State97 Salt) (t : List (BitVec 256)) :
    step97 tgt (.inl (.inr q)) (S, t) = (fun z => (z.1, { S with base := z.2 }, t)) <$> SecAdvance.raw q S.base := by
  simp only [step97, programmed97, StateT.run, if_neg hq, Functor.map_map]

theorem step97_raw3 {q : Query} (hq : tagOf q = 3) (S : State97 Salt) (t : List (BitVec 256)) :
    step97 tgt (.inl (.inr q)) (S, t) = (fun z => (z.1, z.2, t)) <$> raw97 tgt q S := by
  simp only [step97, programmed97, StateT.run, if_pos hq]
  rfl

theorem step97_sign (m : Message) (S : State97 Salt) (t : List (BitVec 256)) :
    step97 tgt (.inr m) (S, t) = sign97 tgt S m t := rfl

/-! ### B. Redrawing pending values -/

/-- A walk table (`State97.walk`). -/
abbrev Walk97 := Message → Option (SecAdvance.Row × BitVec 256)

/-- Set the pending value of `m` (if touched) to `r`. -/
def setAw (m : Message) (r : BitVec 256) (w : Walk97) : Walk97 :=
  Function.update w m ((w m).map fun ua => (ua.1, r))

theorem setAw_self (m : Message) (r : BitVec 256) (w : Walk97) :
    setAw m r w m = (w m).map fun ua => (ua.1, r) :=
  Function.update_self _ _ _

theorem setAw_ne {m m' : Message} (h : m' ≠ m) (r : BitVec 256) (w : Walk97) : setAw m r w m' = w m' :=
  Function.update_of_ne h _ _

theorem setAw_setAw_same (m : Message) (r r' : BitVec 256) (w : Walk97) :
    setAw m r (setAw m r' w) = setAw m r w := by
  funext m'
  by_cases h : m' = m
  · subst h
    rw [setAw_self, setAw_self, setAw_self, Option.map_map]
    rfl
  · rw [setAw_ne h, setAw_ne h, setAw_ne h]

theorem setAw_comm {m m' : Message} (h : m ≠ m') (r r' : BitVec 256) (w : Walk97) :
    setAw m r (setAw m' r' w) = setAw m' r' (setAw m r w) := by
  funext m''
  by_cases h1 : m'' = m
  · subst h1
    rw [setAw_self, setAw_ne h, setAw_ne h, setAw_self]
  · by_cases h2 : m'' = m'
    · subst h2
      rw [setAw_ne h1, setAw_self, setAw_self, setAw_ne h1]
    · rw [setAw_ne h1, setAw_ne h2, setAw_ne h2, setAw_ne h1]

theorem setAw_update_ne {m m0 : Message} (h : m ≠ m0) (r : BitVec 256)
    (z : Option (SecAdvance.Row × BitVec 256)) (w : Walk97) :
    setAw m r (Function.update w m0 z) = Function.update (setAw m r w) m0 z := by
  funext m'
  by_cases h1 : m' = m
  · subst h1
    rw [setAw_self, Function.update_of_ne h, Function.update_of_ne h, setAw_self]
  · by_cases h2 : m' = m0
    · subst h2
      rw [setAw_ne h1, Function.update_self, Function.update_self]
    · rw [setAw_ne h1, Function.update_of_ne h2, Function.update_of_ne h2, setAw_ne h1]

theorem setAw_update_self (m : Message) (r : BitVec 256) (u : SecAdvance.Row) (a : BitVec 256) (w : Walk97) :
    setAw m r (Function.update w m (some (u, a))) = Function.update w m (some (u, r)) := by
  funext m'
  by_cases h1 : m' = m
  · subst h1
    rw [setAw_self, Function.update_self, Function.update_self]
    rfl
  · rw [setAw_ne h1, Function.update_of_ne h1, Function.update_of_ne h1]

/-- Redraw the pending values of the messages `ms` (in order) as fresh accepted draws. -/
noncomputable def repW (tgt : Nat → Nat) : List Message → Walk97 → ProbComp Walk97
  | [], w => pure w
  | m :: ms, w => drawAcc tgt >>= fun r => repW tgt ms (setAw m r w)

theorem repW_rows {ms : List Message} {w w1 : Walk97} (h : w1 ∈ support (repW tgt ms w)) (m : Message) :
    (w1 m).map Prod.fst = (w m).map Prod.fst := by
  induction ms generalizing w with
  | nil =>
    simp only [repW, support_pure, Set.mem_singleton_iff] at h
    rw [h]
  | cons a l ih =>
    simp only [repW, mem_support_bind_iff] at h
    obtain ⟨r, _, h1⟩ := h
    rw [ih h1]
    by_cases hm : m = a
    · subst hm
      rw [setAw_self, Option.map_map]
      rfl
    · rw [setAw_ne hm]

theorem repW_some {ms : List Message} {w w1 : Walk97} (h : w1 ∈ support (repW tgt ms w)) {m : Message}
    {u : SecAdvance.Row} {a : BitVec 256} (hw : w m = some (u, a)) : ∃ a1, w1 m = some (u, a1) := by
  have hr := repW_rows h m
  rw [hw] at hr
  cases h1 : w1 m with
  | none => rw [h1] at hr; cases hr
  | some ua =>
    rw [h1] at hr
    refine ⟨ua.2, ?_⟩
    have : ua.1 = u := Option.some.inj hr
    rw [← this]

theorem repW_none {ms : List Message} {w w1 : Walk97} (h : w1 ∈ support (repW tgt ms w)) {m : Message}
    (hw : w m = none) : w1 m = none := by
  have hr := repW_rows h m
  rw [hw] at hr
  cases h1 : w1 m with
  | none => rfl
  | some ua => rw [h1] at hr; cases hr

theorem repW_comm (g : Walk97 → Walk97) {ms : List Message}
    (hg : ∀ m ∈ ms, ∀ (r : BitVec 256) (w : Walk97), g (setAw m r w) = setAw m r (g w)) (w : Walk97) :
    repW tgt ms (g w) = g <$> repW tgt ms w := by
  induction ms generalizing w with
  | nil => simp only [repW, map_pure]
  | cons a l ih =>
    simp only [repW, map_bind]
    congr 1
    funext r
    rw [← hg a (List.mem_cons_self ..) r w, ih (fun m hm => hg m (List.mem_cons_of_mem _ hm))]

theorem repW_extract {β : Type} {ms : List Message} (hnd : ms.Nodup) {m : Message} (hm : m ∈ ms) (w : Walk97)
    (f : Walk97 → ProbComp β) :
    𝒮[repW tgt ms w >>= f] =
      𝒮[repW tgt (ms.erase m) w >>= fun w1 => drawAcc tgt >>= fun r => f (setAw m r w1)] := by
  induction ms generalizing w with
  | nil => cases hm
  | cons a l ih =>
    by_cases ha : a = m
    · subst ha
      rw [List.erase_cons_head]
      have hl : a ∉ l := (List.nodup_cons.mp hnd).1
      have hc : ∀ r, repW tgt l (setAw a r w) = setAw a r <$> repW tgt l w := fun r =>
        repW_comm (setAw a r) (fun m' hm' r' w' => setAw_comm (fun (h : a = m') => hl (by rw [h]; exact hm')) r r' w') w
      simp only [repW, bind_assoc, hc, bind_map_left]
      exact evalSPMF_bind_bind_swap _ _ _
    · have hml : m ∈ l := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h.symm ha
        · exact h
      rw [List.erase_cons_tail (by simpa using ha)]
      simp only [repW, bind_assoc]
      exact evalSPMF_bind_congr' _ fun r => ih (List.nodup_cons.mp hnd).2 hml (setAw a r w)

/-! ### C. The presampled prefix -/

theorem swap_pre {β γ : Type} (n k : Nat) (ms : List Message) (W : Walk97) (c : ProbComp β)
    (K : List (BitVec 256) → List (BitVec 256) → Walk97 → β → ProbComp γ) :
    𝒮[sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => repW tgt ms W >>= fun w =>
        c >>= fun z => K d e w z] =
      𝒮[c >>= fun z => sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => repW tgt ms W >>= fun w =>
        K d e w z] := by
  have h2 : ∀ d, 𝒮[sampleEarly tgt k >>= fun e => repW tgt ms W >>= fun w => c >>= fun z => K d e w z] =
      𝒮[c >>= fun z => sampleEarly tgt k >>= fun e => repW tgt ms W >>= fun w => K d e w z] := by
    intro d
    refine (evalSPMF_bind_congr' _ fun e => ?_).trans (evalSPMF_bind_bind_swap _ _ _)
    exact evalSPMF_bind_bind_swap _ _ _
  exact (evalSPMF_bind_congr' _ h2).trans (evalSPMF_bind_bind_swap _ _ _)

theorem congr_pre {γ : Type} (n k : Nat) (ms : List Message) (W : Walk97)
    {K1 K2 : List (BitVec 256) → List (BitVec 256) → Walk97 → ProbComp γ}
    (h : ∀ d e w, w ∈ support (repW tgt ms W) → 𝒮[K1 d e w] = 𝒮[K2 d e w]) :
    𝒮[sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => repW tgt ms W >>= fun w => K1 d e w] =
      𝒮[sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => repW tgt ms W >>= fun w => K2 d e w] :=
  evalSPMF_bind_congr' _ fun d => evalSPMF_bind_congr' _ fun e => evalSPMF_bind_congr fun w hw => h d e w hw

theorem extract_pre {γ : Type} (n k : Nat) {ms : List Message} (hnd : ms.Nodup) {m : Message} (hm : m ∈ ms)
    (W : Walk97) (K : List (BitVec 256) → List (BitVec 256) → Walk97 → ProbComp γ) :
    𝒮[sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => repW tgt ms W >>= fun w => K d e w] =
      𝒮[sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => repW tgt (ms.erase m) W >>= fun w1 =>
        drawAcc tgt >>= fun r => K d e (setAw m r w1)] :=
  evalSPMF_bind_congr' _ fun d => evalSPMF_bind_congr' _ fun e => repW_extract hnd hm W (K d e)

theorem const_pre {γ : Type} (n k : Nat) (ms : List Message) (W : Walk97) (c : ProbComp γ) :
    𝒮[sampleEarly tgt n >>= fun _ => sampleEarly tgt k >>= fun _ => repW tgt ms W >>= fun _ => c] = 𝒮[c] := by
  have h1 : ∀ {δ : Type} (mx : ProbComp δ), 𝒮[mx >>= fun _ => c] = 𝒮[c] := by
    intro δ mx
    apply evalSPMF_ext
    intro x
    rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  rw [evalSPMF_bind_congr' _ fun _ => (evalSPMF_bind_congr' _ fun _ => h1 _).trans (h1 _), h1]

theorem const_draw {γ : Type} {δ : Type} (mx : ProbComp δ) (c : ProbComp γ) : 𝒮[mx >>= fun _ => c] = 𝒮[c] := by
  apply evalSPMF_ext
  intro x
  rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

theorem sampleEarly_succ (k : Nat) :
    sampleEarly tgt (k + 1) = drawAcc tgt >>= fun e1 => sampleEarly tgt k >>= fun es => pure (e1 :: es) := rfl

theorem sampleEarly_zero : sampleEarly tgt 0 = pure [] := rfl

/-! ### D. A dead pending value is never read -/

/-- The observation of `presample97`. -/
abbrev Fgt := SecAdvance.State × (Message → Option (BitVec 256 × Option Nat)) ×
  (Message → Option (Salt × BitVec 256)) × Nat

/-- The projected run from `(S, t)`. -/
noncomputable def G {α : Type} (tgt : Nat → Nat) (p : OracleComp SecAdvance.TapeSpec α) (S : State97 Salt)
    (t : List (BitVec 256)) : ProbComp (α × Fgt) :=
  (fun z : α × TapeState97 => (z.1, forget97 tgt z.2.1)) <$> (simulateQ (tapeImpl97 tgt) p).run (S, t)

theorem tapeImpl97_run (t0 : SecAdvance.TapeSpec.Domain) (s : TapeState97) :
    (tapeImpl97 tgt t0).run s = step97 tgt t0 s := rfl

/-- Overwrite the pending value of `m`. -/
def setS (m : Message) (r : BitVec 256) (S : State97 Salt) : State97 Salt :=
  { S with walk := setAw m r S.walk }

/-- The pending value of `m` is dead: no step reads it any more. -/
def Dead (tgt : Nat → Nat) (S : State97 Salt) (m : Message) : Prop :=
  ∃ u a, S.walk m = some (u, a) ∧ (SecAdvance.stop tgt u = none ∨ S.base.signed m ≠ none ∨
    (S.flags m ≠ none ∧ ∀ k, SecAdvance.stop tgt u = some k →
      S.base.cache (cell97 m (foldSalt (saltOf u.1) k)) ≠ none))

/-- What a step never takes back: touched rows, signatures, flags, cache entries. -/
def MonoS (S S' : State97 Salt) : Prop :=
  (∀ m ua, S.walk m = some ua → S'.walk m = some ua) ∧
  (∀ m, S.base.signed m ≠ none → S'.base.signed m ≠ none) ∧
  (∀ m, S.flags m ≠ none → S'.flags m ≠ none) ∧
  (∀ q, S.base.cache q ≠ none → S'.base.cache q ≠ none)

theorem MonoS.rfl' (S : State97 Salt) : MonoS S S :=
  ⟨fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem MonoS.trans {A B C : State97 Salt} (h1 : MonoS A B) (h2 : MonoS B C) : MonoS A C :=
  ⟨fun m ua h => h2.1 m ua (h1.1 m ua h), fun m h => h2.2.1 m (h1.2.1 m h),
    fun m h => h2.2.2.1 m (h1.2.2.1 m h), fun q h => h2.2.2.2 q (h1.2.2.2 q h)⟩

theorem Dead.mono {S S' : State97 Salt} {m : Message} (h : Dead tgt S m) (hM : MonoS S S') : Dead tgt S' m := by
  obtain ⟨u, a, hw, hd⟩ := h
  refine ⟨u, a, hM.1 m _ hw, ?_⟩
  rcases hd with h1 | h2 | ⟨h3, h4⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl (hM.2.1 m h2))
  · exact Or.inr (Or.inr ⟨hM.2.2.1 m h3, fun k hk => hM.2.2.2 _ (h4 k hk)⟩)

theorem cacheQuery_ne_none (c : QueryCache HashSpec) (q : Query) (y : BitVec 256) (q' : Query)
    (h : c q' ≠ none) : (c.cacheQuery q y) q' ≠ none := by
  by_cases hq : q' = q
  · subst hq
    rw [QueryCache.cacheQuery_self]
    exact Option.some_ne_none _
  · rw [QueryCache.cacheQuery_of_ne _ _ hq]
    exact h

theorem MonoS_cacheIt (S : State97 Salt) (q : Query) (y : BitVec 256) : MonoS S (cacheIt S q y) :=
  ⟨fun _ _ h => h, fun _ h => h, fun _ h => h, fun q' h => cacheQuery_ne_none _ _ _ q' h⟩

theorem MonoS_flagIt (S : State97 Salt) (q : Query) (m : Message) (x : Salt) (e : BitVec 256)
    (es : List (BitVec 256)) : MonoS S (flagIt S q m x e es) := by
  refine ⟨fun _ _ h => h, fun _ h => h, fun m' h => ?_, fun q' h => cacheQuery_ne_none _ _ _ q' h⟩
  show Function.update S.flags m (some (x, e)) m' ≠ none
  by_cases hm : m' = m
  · subst hm
    rw [Function.update_self]
    exact Option.some_ne_none _
  · rw [Function.update_of_ne hm]
    exact h

theorem MonoS_installIt (S : State97 Salt) (m : Message) (row : SecAdvance.Row) :
    MonoS S (installIt tgt S m row) := by
  refine ⟨fun _ _ h => h, fun m' h => ?_, fun _ h => h, fun q' h => ?_⟩
  · show Function.update S.base.signed m (some row) m' ≠ none
    by_cases hm : m' = m
    · subst hm
      rw [Function.update_self]
      exact Option.some_ne_none _
    · rw [Function.update_of_ne hm]
      exact h
  · show (SecAdvance.install tgt S.base m row).cache q' ≠ none
    rw [SecAdvance.install_cache]
    cases hp : SecAdvance.programmedAnswer tgt m row q' with
    | some v => exact Option.some_ne_none _
    | none => exact h

theorem MonoS_touchIt {S : State97 Salt} {m : Message} (h : S.walk m = none) (u : SecAdvance.Row)
    (a : BitVec 256) : MonoS S (touchIt S m u a) := by
  refine ⟨fun m' ua hm' => ?_, fun _ h => h, fun _ h => h, fun _ h => h⟩
  show Function.update S.walk m (some (u, a)) m' = some ua
  have hne : m' ≠ m := by
    rintro rfl
    rw [h] at hm'
    cases hm'
  rw [Function.update_of_ne hne]
  exact hm'

theorem raw_mono {q : Query} {b : SecAdvance.State} {z : BitVec 256 × SecAdvance.State}
    (hz : z ∈ support (SecAdvance.raw q b)) :
    z.2.signed = b.signed ∧ ∀ q', b.cache q' ≠ none → z.2.cache q' ≠ none := by
  refine ⟨?_, ?_⟩
  · unfold SecAdvance.raw at hz
    rw [support_map] at hz
    obtain ⟨w, _, rfl⟩ := hz
    rfl
  · intro q' h
    have hx := (SecAdvance.raw_extends b q z hz).1
    cases hc : b.cache q' with
    | none => exact absurd hc h
    | some y =>
      rw [hx q' y hc]
      exact Option.some_ne_none _

theorem touch_mono {S : State97 Salt} {m : Message} {p : (SecAdvance.Row × BitVec 256) × State97 Salt}
    (hp : p ∈ support (touch S m tgt)) : MonoS S p.2 := by
  cases hw : S.walk m with
  | some ua =>
    rw [touch_some hw, support_pure, Set.mem_singleton_iff] at hp
    rw [hp]
    exact MonoS.rfl' S
  | none =>
    rw [touch_none hw] at hp
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨u, _, a, _, rfl⟩ := hp
    exact MonoS_touchIt hw u a

theorem cellStep97_mono {q : Query} {m : Message} {x : Salt} {ua : SecAdvance.Row × BitVec 256}
    {S1 : State97 Salt} {z : BitVec 256 × State97 Salt} (hz : z ∈ support (cellStep97 tgt q m x ua S1)) :
    MonoS S1 z.2 := by
  rw [cellStep97_nf] at hz
  by_cases hh : hitC tgt ua.1 x (S1.base.signed m)
  · rw [if_pos hh] at hz
    unfold hitStep at hz
    revert hz
    cases S1.early with
    | nil =>
      intro hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact MonoS_flagIt ..
    | cons e es =>
      intro hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact MonoS_flagIt ..
  · rw [if_neg hh, support_map] at hz
    obtain ⟨y, _, rfl⟩ := hz
    exact MonoS_cacheIt ..

theorem signStep97_mono {m : Message} {t : List (BitVec 256)} {ua : SecAdvance.Row × BitVec 256}
    {S1 : State97 Salt} {z : SecAdvance.Row × State97 Salt × List (BitVec 256)}
    (hz : z ∈ support (signStep97 tgt m t ua S1)) : MonoS S1 z.2.1 := by
  rw [signStep97_nf] at hz
  by_cases hu : useS tgt ua.1 (S1.flags m)
  · rw [if_pos hu] at hz
    unfold useStep at hz
    revert hz
    cases t with
    | nil =>
      intro hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact MonoS_installIt ..
    | cons d ds =>
      intro hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact MonoS_installIt ..
  · rw [if_neg hu, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact MonoS_installIt ..

theorem raw97_mono {q : Query} {S : State97 Salt} {z : BitVec 256 × State97 Salt}
    (hz : z ∈ support (raw97 tgt q S)) : MonoS S z.2 := by
  cases hc : S.base.cache q with
  | some y =>
    rw [raw97_cached hc, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact MonoS.rfl' S
  | none =>
    cases hco : cellOf q with
    | none =>
      rw [raw97_fresh hc hco, support_map] at hz
      obtain ⟨y, _, rfl⟩ := hz
      exact MonoS_cacheIt ..
    | some mx =>
      rw [raw97_cell hc hco, mem_support_bind_iff] at hz
      obtain ⟨p, hp, ran⟩ := hz
      exact (touch_mono hp).trans (cellStep97_mono ran)

theorem sign97_mono {S : State97 Salt} {m : Message} {t : List (BitVec 256)}
    {z : SecAdvance.Row × State97 Salt × List (BitVec 256)} (hz : z ∈ support (sign97 tgt S m t)) :
    MonoS S z.2.1 := by
  cases hs : S.base.signed m with
  | some r =>
    rw [sign97_signed hs, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact MonoS.rfl' S
  | none =>
    rw [sign97_unsigned hs, mem_support_bind_iff] at hz
    obtain ⟨p, hp, ran⟩ := hz
    exact (touch_mono hp).trans (signStep97_mono ran)

theorem step97_mono (t0 : SecAdvance.TapeSpec.Domain) (S : State97 Salt) (t : List (BitVec 256)) :
    ∀ us ∈ support (step97 tgt t0 (S, t)), MonoS S us.2.1 := by
  intro us hus
  rcases t0 with (n0 | q0) | m0
  · rw [step97_coin, support_map] at hus
    obtain ⟨x, _, rfl⟩ := hus
    exact MonoS.rfl' S
  · by_cases hq : tagOf q0 = 3
    · rw [step97_raw3 hq, support_map] at hus
      obtain ⟨z, hz, rfl⟩ := hus
      exact raw97_mono hz
    · rw [step97_hash hq, support_map] at hus
      obtain ⟨z, hz, rfl⟩ := hus
      obtain ⟨hs, hc⟩ := raw_mono hz
      exact ⟨fun _ _ h => h, fun m h => by show z.2.signed m ≠ none; rw [hs]; exact h, fun _ h => h, hc⟩
  · rw [step97_sign] at hus
    exact sign97_mono hus

theorem forget97_setS (m : Message) (r : BitVec 256) (S : State97 Salt) :
    forget97 tgt (setS m r S) = forget97 tgt S := by
  have h : (fun m' => ((setAw m r S.walk) m').map fun ua => (ua.1.1, SecAdvance.stop tgt ua.1)) =
      (fun m' => (S.walk m').map fun ua => (ua.1.1, SecAdvance.stop tgt ua.1)) := by
    funext m'
    by_cases hm : m' = m
    · subst hm
      rw [setAw_self, Option.map_map]
      rfl
    · rw [setAw_ne hm]
  unfold forget97 setS
  dsimp only
  rw [h]

theorem hitStep_setS (q : Query) (m0 : Message) (x : Salt) (a : BitVec 256) (S1 : State97 Salt) (m : Message)
    (r : BitVec 256) :
    hitStep q m0 x a (setS m r S1) = (fun z => (z.1, setS m r z.2)) <$> hitStep q m0 x a S1 := by
  obtain ⟨b, w, early, fl, cnt, d0, e0⟩ := S1
  cases early <;> simp only [hitStep, setS, map_pure] <;> rfl

theorem cellStep97_setS (q : Query) (m0 : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256)
    (S1 : State97 Salt) (m : Message) (r : BitVec 256) :
    cellStep97 tgt q m0 x ua (setS m r S1) = (fun z => (z.1, setS m r z.2)) <$> cellStep97 tgt q m0 x ua S1 := by
  rw [cellStep97_nf, cellStep97_nf]
  show @ite _ (hitC tgt ua.1 x (S1.base.signed m0)) (Classical.propDecidable _) _ _ = _
  by_cases hh : hitC tgt ua.1 x (S1.base.signed m0)
  · rw [if_pos hh, if_pos hh, hitStep_setS]
  · rw [if_neg hh, if_neg hh, Functor.map_map]
    rfl

theorem installIt_setS (S1 : State97 Salt) (m0 : Message) (row : SecAdvance.Row) (m : Message)
    (r : BitVec 256) : installIt tgt (setS m r S1) m0 row = setS m r (installIt tgt S1 m0 row) := by
  obtain ⟨b, w, e, fl, c, d0, e0⟩ := S1
  rfl

theorem setS_flags (S1 : State97 Salt) (m : Message) (r : BitVec 256) : (setS m r S1).flags = S1.flags := rfl

theorem signStep97_setS (m0 : Message) (t : List (BitVec 256)) (ua : SecAdvance.Row × BitVec 256)
    (S1 : State97 Salt) (m : Message) (r : BitVec 256) :
    signStep97 tgt m0 t ua (setS m r S1) =
      (fun z => (z.1, setS m r z.2.1, z.2.2)) <$> signStep97 tgt m0 t ua S1 := by
  rw [signStep97_nf, signStep97_nf, setS_flags]
  by_cases hu : useS tgt ua.1 (S1.flags m0)
  · rw [if_pos hu, if_pos hu]
    cases t <;> simp only [useStep, map_pure, installIt_setS]
  · rw [if_neg hu, if_neg hu, map_pure, installIt_setS]

theorem touchIt_setS {m0 m : Message} (hne : m0 ≠ m) (r : BitVec 256) (S : State97 Salt) (u : SecAdvance.Row)
    (a : BitVec 256) : touchIt (setS m r S) m0 u a = setS m r (touchIt S m0 u a) := by
  unfold touchIt setS
  dsimp only
  rw [setAw_update_ne (Ne.symm hne)]

/-- The dead pending value is not read by a step. -/
theorem nohit_of_dead {S : State97 Salt} {m : Message} {u : SecAdvance.Row}
    (hd : SecAdvance.stop tgt u = none ∨ S.base.signed m ≠ none ∨
      (S.flags m ≠ none ∧ ∀ k, SecAdvance.stop tgt u = some k →
        S.base.cache (cell97 m (foldSalt (saltOf u.1) k)) ≠ none))
    {q : Query} {x : Salt} (hc : S.base.cache q = none) (hco : cellOf q = some (m, x)) :
    ¬hitC tgt u x (S.base.signed m) := by
  intro hh
  rcases hd with h1 | h2 | ⟨_, h4⟩
  · obtain ⟨_, c, _, hs⟩ := hh
    rw [h1] at hs
    cases hs
  · exact h2 hh.1
  · rcases hh with ⟨h0, c, hc', hs⟩
    have hq := hit_query hco ⟨h0, c, hc', hs⟩ hs
    exact h4 _ hs (hq ▸ hc)

theorem raw97_setS_dead {S : State97 Salt} {m : Message} {u : SecAdvance.Row} {a : BitVec 256}
    (hw : S.walk m = some (u, a))
    (hd : SecAdvance.stop tgt u = none ∨ S.base.signed m ≠ none ∨
      (S.flags m ≠ none ∧ ∀ k, SecAdvance.stop tgt u = some k →
        S.base.cache (cell97 m (foldSalt (saltOf u.1) k)) ≠ none))
    (r : BitVec 256) (q : Query) :
    raw97 tgt q (setS m r S) = (fun z => (z.1, setS m r z.2)) <$> raw97 tgt q S := by
  cases hc : S.base.cache q with
  | some y =>
    rw [raw97_cached (S := setS m r S) hc, raw97_cached hc, map_pure]
  | none =>
    cases hco : cellOf q with
    | none =>
      rw [raw97_fresh (S := setS m r S) hc hco, raw97_fresh hc hco, Functor.map_map]
      rfl
    | some mx =>
      obtain ⟨m0, x⟩ := mx
      rw [raw97_cell (S := setS m r S) hc hco, raw97_cell hc hco]
      by_cases hm : m0 = m
      · subst hm
        have hw' : (setS m0 r S).walk m0 = some (u, r) := by
          show setAw m0 r S.walk m0 = some (u, r)
          rw [setAw_self, hw]
          rfl
        rw [touch_some hw', touch_some hw, pure_bind, pure_bind]
        have hnh := nohit_of_dead hd hc hco
        rw [cellStep97_nf, cellStep97_nf]
        show @ite _ (hitC tgt u x (S.base.signed m0)) (Classical.propDecidable _) _ _ =
          _ <$> @ite _ (hitC tgt u x (S.base.signed m0)) (Classical.propDecidable _) _ _
        rw [if_neg hnh, if_neg hnh, Functor.map_map]
        rfl
      · cases hw0 : S.walk m0 with
        | some ua0 =>
          have hw0' : (setS m r S).walk m0 = some ua0 := by
            show setAw m r S.walk m0 = some ua0
            rw [setAw_ne hm, hw0]
          rw [touch_some hw0', touch_some hw0, pure_bind, pure_bind, cellStep97_setS]
        | none =>
          have hw0' : (setS m r S).walk m0 = none := by
            show setAw m r S.walk m0 = none
            rw [setAw_ne hm, hw0]
          rw [touch_none hw0', touch_none hw0]
          simp only [bind_assoc, pure_bind, map_bind]
          refine congrArg (SecAdvance.draw >>= ·) (funext fun u0 => ?_)
          refine congrArg (drawAcc tgt >>= ·) (funext fun a0 => ?_)
          rw [touchIt_setS hm, cellStep97_setS]

theorem sign97_setS_dead {S : State97 Salt} {m : Message} {u : SecAdvance.Row} {a : BitVec 256}
    (hw : S.walk m = some (u, a))
    (hd : SecAdvance.stop tgt u = none ∨ S.base.signed m ≠ none ∨
      (S.flags m ≠ none ∧ ∀ k, SecAdvance.stop tgt u = some k →
        S.base.cache (cell97 m (foldSalt (saltOf u.1) k)) ≠ none))
    (r : BitVec 256) (m0 : Message) (t : List (BitVec 256)) :
    sign97 tgt (setS m r S) m0 t = (fun z => (z.1, setS m r z.2.1, z.2.2)) <$> sign97 tgt S m0 t := by
  cases hs : S.base.signed m0 with
  | some r0 =>
    rw [sign97_signed (S := setS m r S) hs, sign97_signed hs, map_pure]
  | none =>
    rw [sign97_unsigned (S := setS m r S) hs, sign97_unsigned hs]
    by_cases hm : m0 = m
    · subst hm
      have hw' : (setS m0 r S).walk m0 = some (u, r) := by
        show setAw m0 r S.walk m0 = some (u, r)
        rw [setAw_self, hw]
        rfl
      rw [touch_some hw', touch_some hw, pure_bind, pure_bind]
      have hnu : ¬useS tgt u (S.flags m0) := by
        rintro ⟨h1, h2⟩
        rcases hd with h3 | h3 | ⟨h3, _⟩
        · exact h1 h3
        · exact h3 hs
        · exact h3 h2
      rw [signStep97_nf, signStep97_nf, setS_flags]
      show @ite _ (useS tgt u (S.flags m0)) (Classical.propDecidable _) _ _ =
        _ <$> @ite _ (useS tgt u (S.flags m0)) (Classical.propDecidable _) _ _
      rw [if_neg hnu, if_neg hnu, map_pure, installIt_setS]
    · cases hw0 : S.walk m0 with
      | some ua0 =>
        have hw0' : (setS m r S).walk m0 = some ua0 := by
          show setAw m r S.walk m0 = some ua0
          rw [setAw_ne hm, hw0]
        rw [touch_some hw0', touch_some hw0, pure_bind, pure_bind, signStep97_setS]
      | none =>
        have hw0' : (setS m r S).walk m0 = none := by
          show setAw m r S.walk m0 = none
          rw [setAw_ne hm, hw0]
        rw [touch_none hw0', touch_none hw0]
        simp only [bind_assoc, pure_bind, map_bind]
        refine congrArg (SecAdvance.draw >>= ·) (funext fun u0 => ?_)
        refine congrArg (drawAcc tgt >>= ·) (funext fun a0 => ?_)
        rw [touchIt_setS hm, signStep97_setS]

theorem step97_setS_dead {S : State97 Salt} {m : Message} (hd : Dead tgt S m) (r : BitVec 256)
    (t0 : SecAdvance.TapeSpec.Domain) (t : List (BitVec 256)) :
    step97 tgt t0 (setS m r S, t) = (fun us => (us.1, setS m r us.2.1, us.2.2)) <$> step97 tgt t0 (S, t) := by
  obtain ⟨u, a, hw, hdd⟩ := hd
  rcases t0 with (n0 | q0) | m0
  · rw [step97_coin, step97_coin, Functor.map_map]
  · by_cases hq : tagOf q0 = 3
    · rw [step97_raw3 hq, step97_raw3 hq, Functor.map_map, raw97_setS_dead hw hdd, Functor.map_map]
    · rw [step97_hash hq, step97_hash hq, Functor.map_map]
      rfl
  · rw [step97_sign, step97_sign]
    exact sign97_setS_dead hw hdd r m0 t

/-- **Irrelevance of a dead pending value.** -/
theorem irr {α : Type} (p : OracleComp SecAdvance.TapeSpec α) :
    ∀ (S : State97 Salt) (t : List (BitVec 256)) (m : Message) (r : BitVec 256), Dead tgt S m →
      𝒮[G tgt p (setS m r S) t] = 𝒮[G tgt p S t] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro S t m r _
    simp only [G, simulateQ_pure, StateT.run_pure, map_pure, forget97_setS]
  | query_bind t0 oa ih =>
    intro S t m r hd
    unfold G
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, map_bind, map_bind, tapeImpl97_run,
      tapeImpl97_run, step97_setS_dead hd, bind_map_left]
    refine evalSPMF_bind_congr fun us hus => ?_
    exact ih us.1 us.2.1 us.2.2 m r (hd.mono (step97_mono t0 S t us hus))

/-! ### E. The exchange -/

/-- The state `s` with walk table `w`, early tape `e` and the (never read) fields `digest0 := D`, `early0 := E`. -/
def stT (s : State97 Salt) (w : Walk97) (e D E : List (BitVec 256)) : State97 Salt :=
  { s with walk := w, early := e, digest0 := D, early0 := E }

theorem stT_base (s : State97 Salt) (w : Walk97) (e D E : List (BitVec 256)) : (stT s w e D E).base = s.base :=
  rfl

theorem cacheIt_stT (s : State97 Salt) (w : Walk97) (e D E : List (BitVec 256)) (q : Query) (y : BitVec 256) :
    cacheIt (stT s w e D E) q y = stT (cacheIt s q y) w e D E := by
  obtain ⟨b, w0, e0, fl, c, d0, ee⟩ := s
  rfl

theorem installIt_stT (s : State97 Salt) (w : Walk97) (e D E : List (BitVec 256)) (m : Message)
    (row : SecAdvance.Row) : installIt tgt (stT s w e D E) m row = stT (installIt tgt s m row) w e D E := by
  obtain ⟨b, w0, e0, fl, c, d0, ee⟩ := s
  rfl

theorem touchIt_stT (s : State97 Salt) (w : Walk97) (e D E : List (BitVec 256)) (m : Message)
    (u : SecAdvance.Row) (a : BitVec 256) :
    touchIt (stT s w e D E) m u a = stT s (Function.update w m (some (u, a))) e D E := by
  obtain ⟨b, w0, e0, fl, c, d0, ee⟩ := s
  rfl

theorem base_stT (s : State97 Salt) (w : Walk97) (e D E : List (BitVec 256)) (b : SecAdvance.State) :
    ({ stT s w e D E with base := b } : State97 Salt) = stT { s with base := b } w e D E := by
  obtain ⟨b0, w0, e0, fl, c, d0, ee⟩ := s
  rfl

theorem setS_stT (m : Message) (r : BitVec 256) (s : State97 Salt) (w : Walk97) (e D E : List (BitVec 256)) :
    setS m r (stT s w e D E) = stT s (setAw m r w) e D E := by
  obtain ⟨b0, w0, e0, fl, c, d0, ee⟩ := s
  rfl

theorem hitStep_nil_stT (q : Query) (m : Message) (x : Salt) (a : BitVec 256) (s : State97 Salt) (w : Walk97)
    (D E : List (BitVec 256)) :
    hitStep q m x a (stT s w [] D E) = pure (a, stT (flagIt s q m x a []) w [] D E) := by
  obtain ⟨b0, w0, e0, fl, c, d0, ee⟩ := s
  rfl

theorem hitStep_cons_stT (q : Query) (m : Message) (x : Salt) (a : BitVec 256) (s : State97 Salt) (w : Walk97)
    (e1 : BitVec 256) (es D E : List (BitVec 256)) :
    hitStep q m x a (stT s w (e1 :: es) D E) = pure (e1, stT (flagIt s q m x e1 []) w es D E) := by
  obtain ⟨b0, w0, e0, fl, c, d0, ee⟩ := s
  rfl

theorem useStep_nil_stT (m : Message) (u : SecAdvance.Row) (a : BitVec 256) (s : State97 Salt) (w : Walk97)
    (e D E : List (BitVec 256)) :
    useStep tgt m [] (u, a) (stT s w e D E) =
      pure (fillRow tgt u a, stT (installIt tgt s m (fillRow tgt u a)) w e D E, []) := by
  simp only [useStep, installIt_stT]

theorem useStep_cons_stT (m : Message) (u : SecAdvance.Row) (a d1 : BitVec 256) (ds : List (BitVec 256))
    (s : State97 Salt) (w : Walk97) (e D E : List (BitVec 256)) :
    useStep tgt m (d1 :: ds) (u, a) (stT s w e D E) =
      pure (fillRow tgt u d1, stT (installIt tgt s m (fillRow tgt u d1)) w e D E, ds) := by
  simp only [useStep, installIt_stT]

theorem raw97_cached_stT {s : State97 Salt} {q : Query} {y : BitVec 256} (hc : s.base.cache q = some y)
    (w : Walk97) (e D E : List (BitVec 256)) : raw97 tgt q (stT s w e D E) = pure (y, stT s w e D E) :=
  raw97_cached hc

theorem raw97_fresh_stT {s : State97 Salt} {q : Query} (hc : s.base.cache q = none) (hco : cellOf q = none)
    (w : Walk97) (e D E : List (BitVec 256)) :
    raw97 tgt q (stT s w e D E) = (fun y => (y, stT (cacheIt s q y) w e D E)) <$> ($ᵗ BitVec 256) := by
  rw [raw97_fresh (S := stT s w e D E) hc hco]
  simp only [cacheIt_stT]

theorem raw97_cell_stT {s : State97 Salt} {q : Query} {m : Message} {x : Salt} (hc : s.base.cache q = none)
    (hco : cellOf q = some (m, x)) (w : Walk97) (e D E : List (BitVec 256)) :
    raw97 tgt q (stT s w e D E) = touch (stT s w e D E) m tgt >>= fun p => cellStep97 tgt q m x p.1 p.2 :=
  raw97_cell hc hco

theorem sign97_signed_stT {s : State97 Salt} {m : Message} {r : SecAdvance.Row} (h : s.base.signed m = some r)
    (w : Walk97) (e D E t : List (BitVec 256)) : sign97 tgt (stT s w e D E) m t = pure (r, stT s w e D E, t) :=
  sign97_signed h

theorem sign97_unsigned_stT {s : State97 Salt} {m : Message} (h : s.base.signed m = none) (w : Walk97)
    (e D E t : List (BitVec 256)) :
    sign97 tgt (stT s w e D E) m t = touch (stT s w e D E) m tgt >>= fun p => signStep97 tgt m t p.1 p.2 :=
  sign97_unsigned h

theorem touch_stT_some {s : State97 Salt} {w : Walk97} {m : Message} {ua : SecAdvance.Row × BitVec 256}
    (h : w m = some ua) (e D E : List (BitVec 256)) :
    touch (stT s w e D E) m tgt = pure (ua, stT s w e D E) :=
  touch_some h

theorem touch_stT_update (s : State97 Salt) (w : Walk97) (m : Message) (ua : SecAdvance.Row × BitVec 256)
    (e D E : List (BitVec 256)) :
    touch (stT s (Function.update w m (some ua)) e D E) m tgt =
      pure (ua, stT s (Function.update w m (some ua)) e D E) :=
  touch_some (Function.update_self _ _ _)

theorem touch_stT_none {s : State97 Salt} {w : Walk97} {m : Message} (h : w m = none) (e D E : List (BitVec 256)) :
    touch (stT s w e D E) m tgt = SecAdvance.draw >>= fun u => drawAcc tgt >>= fun a =>
      pure ((u, a), stT s (Function.update w m (some (u, a))) e D E) := by
  rw [touch_none (S := stT s w e D E) h]
  simp only [touchIt_stT]

theorem cell_nonhit_stT {s : State97 Salt} {m : Message} {x : Salt} {u : SecAdvance.Row}
    (hnh : ¬hitC tgt u x (s.base.signed m)) (q : Query) (a : BitVec 256) (w : Walk97) (e D E : List (BitVec 256)) :
    cellStep97 tgt q m x (u, a) (stT s w e D E) = (fun y => (y, stT (cacheIt s q y) w e D E)) <$> cellAns tgt u x := by
  rw [cellStep97_nf]
  show @ite _ (hitC tgt u x (s.base.signed m)) (Classical.propDecidable _) _ _ = _
  rw [if_neg hnh]
  simp only [cacheIt_stT]

theorem cell_hit_stT {s : State97 Salt} {m : Message} {x : Salt} {u : SecAdvance.Row}
    (hh : hitC tgt u x (s.base.signed m)) (q : Query) (a : BitVec 256) (w : Walk97) (e D E : List (BitVec 256)) :
    cellStep97 tgt q m x (u, a) (stT s w e D E) = hitStep q m x a (stT s w e D E) := by
  rw [cellStep97_nf]
  show @ite _ (hitC tgt u x (s.base.signed m)) (Classical.propDecidable _) _ _ = _
  rw [if_pos hh]

theorem sign_nonuse_stT {s : State97 Salt} {m : Message} {u : SecAdvance.Row} (hnu : ¬useS tgt u (s.flags m))
    (t : List (BitVec 256)) (a : BitVec 256) (w : Walk97) (e D E : List (BitVec 256)) :
    signStep97 tgt m t (u, a) (stT s w e D E) =
      pure (srow tgt u (s.flags m), stT (installIt tgt s m (srow tgt u (s.flags m))) w e D E, t) := by
  rw [signStep97_nf]
  show @ite _ (useS tgt u (s.flags m)) (Classical.propDecidable _) _
    (pure (srow tgt u (s.flags m), installIt tgt (stT s w e D E) m (srow tgt u (s.flags m)), t)) = _
  rw [if_neg hnu, installIt_stT]

theorem sign_use_stT {s : State97 Salt} {m : Message} {u : SecAdvance.Row} (hu : useS tgt u (s.flags m))
    (t : List (BitVec 256)) (a : BitVec 256) (w : Walk97) (e D E : List (BitVec 256)) :
    signStep97 tgt m t (u, a) (stT s w e D E) = useStep tgt m t (u, a) (stT s w e D E) := by
  rw [signStep97_nf]
  show @ite _ (useS tgt u (s.flags m)) (Classical.propDecidable _) _ _ = _
  rw [if_pos hu]

/-- Tape-field functions. -/
abbrev TapeFn := List (BitVec 256) → List (BitVec 256) → List (BitVec 256)

/-- The empty tape-field function. -/
def Zf : TapeFn := fun _ _ => []

/-- The run on presampled tapes (`n` digest cells, `k` early cells) from `s`, the pending values of `ms` in the
walk table `W` redrawn. -/
noncomputable def PhiP {α : Type} (tgt : Nat → Nat) (p : OracleComp SecAdvance.TapeSpec α) (s : State97 Salt)
    (W : Walk97) (ms : List Message) (n k : Nat) (X Y : TapeFn) : ProbComp (α × Fgt) :=
  sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => repW tgt ms W >>= fun w =>
    G tgt p (stT s w e (X d e) (Y d e)) d

/-- `PhiP` of `query t0 >>= oa`, one step unfolded. -/
noncomputable def PhiQ {α : Type} (tgt : Nat → Nat) (t0 : SecAdvance.TapeSpec.Domain)
    (oa : SecAdvance.TapeSpec.Range t0 → OracleComp SecAdvance.TapeSpec α) (s : State97 Salt) (W : Walk97)
    (ms : List Message) (n k : Nat) (X Y : TapeFn) : ProbComp (α × Fgt) :=
  sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => repW tgt ms W >>= fun w =>
    step97 tgt t0 (stT s w e (X d e) (Y d e), d) >>= fun us => G tgt (oa us.1) us.2.1 us.2.2

/-- `ms` lists the touched messages of `W`, without repetition. -/
def Tch (W : Walk97) (ms : List Message) : Prop := ms.Nodup ∧ ∀ m, W m ≠ none ↔ m ∈ ms

theorem Tch_cons {W : Walk97} {ms : List Message} (hT : Tch W ms) {m : Message} (hw : W m = none)
    (z : SecAdvance.Row × BitVec 256) : Tch (Function.update W m (some z)) (m :: ms) := by
  refine ⟨List.nodup_cons.mpr ⟨fun h => ((hT.2 m).2 h) hw, hT.1⟩, fun m' => ?_⟩
  by_cases h : m' = m
  · subst h
    rw [Function.update_self]
    exact ⟨fun _ => List.mem_cons_self .., fun _ => Option.some_ne_none _⟩
  · rw [Function.update_of_ne h, List.mem_cons]
    exact ⟨fun h1 => Or.inr ((hT.2 m').1 h1), fun h1 => h1.elim (fun h2 => absurd h2 h) (hT.2 m').2⟩

/-- The induction hypothesis on the continuation. -/
def IHyp {α β : Type} (tgt : Nat → Nat) (oa : β → OracleComp SecAdvance.TapeSpec α) : Prop :=
  ∀ z s W ms n k X Y, Tch W ms → 𝒮[PhiP tgt (oa z) s W ms n k X Y] = 𝒮[PhiP tgt (oa z) s W ms 0 0 Zf Zf]

theorem PhiP_pure {α : Type} (a : α) (s : State97 Salt) (W : Walk97) (ms : List Message) (n k : Nat)
    (X Y : TapeFn) :
    𝒮[PhiP tgt (pure a) s W ms n k X Y] =
      𝒮[(pure (a, (s.base, fun m => (W m).map fun ua => (ua.1.1, SecAdvance.stop tgt ua.1), s.flags, s.count)) :
        ProbComp (α × Fgt))] := by
  unfold PhiP
  rw [← const_pre n k ms W (pure (a, (s.base, fun m => (W m).map fun ua => (ua.1.1, SecAdvance.stop tgt ua.1),
    s.flags, s.count)) : ProbComp (α × Fgt))]
  refine congr_pre n k ms W fun d e w hw => ?_
  have hf : (fun m => (w m).map fun ua => (ua.1.1, SecAdvance.stop tgt ua.1)) =
      (fun m => (W m).map fun ua => (ua.1.1, SecAdvance.stop tgt ua.1)) := by
    funext m
    have h1 : (w m).map (fun ua => (ua.1.1, SecAdvance.stop tgt ua.1)) =
        ((w m).map Prod.fst).map (fun u => (u.1, SecAdvance.stop tgt u)) := by
      rw [Option.map_map]
      rfl
    have h2 : (W m).map (fun ua => (ua.1.1, SecAdvance.stop tgt ua.1)) =
        ((W m).map Prod.fst).map (fun u => (u.1, SecAdvance.stop tgt u)) := by
      rw [Option.map_map]
      rfl
    rw [h1, h2, repW_rows hw m]
  have hF : forget97 tgt (stT s w e (X d e) (Y d e)) =
      (s.base, fun m => (w m).map fun ua => (ua.1.1, SecAdvance.stop tgt ua.1), s.flags, s.count) := rfl
  simp only [G, simulateQ_pure, StateT.run_pure, map_pure, hF, hf]

theorem case_coin {α : Type} (n0 : Nat)
    (oa : SecAdvance.TapeSpec.Range (.inl (.inl n0)) → OracleComp SecAdvance.TapeSpec α) (ih : IHyp tgt oa)
    (s : State97 Salt) (W : Walk97) (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt (.inl (.inl n0)) oa s W ms n k X Y] =
      𝒮[(query (spec := unifSpec) n0 : ProbComp _) >>= fun x => PhiP tgt (oa x) s W ms 0 0 Zf Zf] := by
  have h1 : PhiQ tgt (.inl (.inl n0)) oa s W ms n k X Y = sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e =>
      repW tgt ms W >>= fun w => (query (spec := unifSpec) n0 : ProbComp _) >>= fun x =>
        G tgt (oa x) (stT s w e (X d e) (Y d e)) d := by
    unfold PhiQ
    simp only [step97_coin, bind_map_left]
  rw [h1, swap_pre]
  exact evalSPMF_bind_congr' _ fun x => ih x s W ms n k X Y hT

theorem case_hash {α : Type} {q0 : Query} (hq : tagOf q0 ≠ 3)
    (oa : SecAdvance.TapeSpec.Range (.inl (.inr q0)) → OracleComp SecAdvance.TapeSpec α) (ih : IHyp tgt oa)
    (s : State97 Salt) (W : Walk97) (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt (.inl (.inr q0)) oa s W ms n k X Y] =
      𝒮[SecAdvance.raw q0 s.base >>= fun z => PhiP tgt (oa z.1) { s with base := z.2 } W ms 0 0 Zf Zf] := by
  have h1 : PhiQ tgt (.inl (.inr q0)) oa s W ms n k X Y = sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e =>
      repW tgt ms W >>= fun w => SecAdvance.raw q0 s.base >>= fun z =>
        G tgt (oa z.1) (stT { s with base := z.2 } w e (X d e) (Y d e)) d := by
    unfold PhiQ
    simp only [step97_hash hq, bind_map_left, base_stT, stT_base]
  rw [h1, swap_pre]
  exact evalSPMF_bind_congr' _ fun z => ih z.1 { s with base := z.2 } W ms n k X Y hT

theorem case_cached {α : Type} {q0 : Query} (hq3 : tagOf q0 = 3) {s : State97 Salt} {y : BitVec 256}
    (hc : s.base.cache q0 = some y)
    (oa : SecAdvance.TapeSpec.Range (.inl (.inr q0)) → OracleComp SecAdvance.TapeSpec α) (ih : IHyp tgt oa)
    (W : Walk97) (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt (.inl (.inr q0)) oa s W ms n k X Y] = 𝒮[PhiP tgt (oa y) s W ms 0 0 Zf Zf] := by
  have h1 : PhiQ tgt (.inl (.inr q0)) oa s W ms n k X Y = PhiP tgt (oa y) s W ms n k X Y := by
    unfold PhiQ PhiP
    simp only [step97_raw3 hq3, raw97_cached_stT hc, map_pure, pure_bind]
  rw [h1]
  exact ih y s W ms n k X Y hT

theorem case_fresh {α : Type} {q0 : Query} (hq3 : tagOf q0 = 3) {s : State97 Salt}
    (hc : s.base.cache q0 = none) (hco : cellOf q0 = none)
    (oa : SecAdvance.TapeSpec.Range (.inl (.inr q0)) → OracleComp SecAdvance.TapeSpec α) (ih : IHyp tgt oa)
    (W : Walk97) (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt (.inl (.inr q0)) oa s W ms n k X Y] =
      𝒮[($ᵗ BitVec 256) >>= fun y => PhiP tgt (oa y) (cacheIt s q0 y) W ms 0 0 Zf Zf] := by
  have h1 : PhiQ tgt (.inl (.inr q0)) oa s W ms n k X Y = sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e =>
      repW tgt ms W >>= fun w => ($ᵗ BitVec 256) >>= fun y =>
        G tgt (oa y) (stT (cacheIt s q0 y) w e (X d e) (Y d e)) d := by
    unfold PhiQ
    simp only [step97_raw3 hq3, raw97_fresh_stT hc hco, Functor.map_map, bind_map_left]
  rw [h1, swap_pre]
  exact evalSPMF_bind_congr' _ fun y => ih y (cacheIt s q0 y) W ms n k X Y hT

theorem case_nonhit {α : Type} {q0 : Query} (hq3 : tagOf q0 = 3) {s : State97 Salt} (hc : s.base.cache q0 = none)
    {m : Message} {x : Salt} (hco : cellOf q0 = some (m, x)) {W : Walk97} {u : SecAdvance.Row} {a0 : BitVec 256}
    (hw : W m = some (u, a0)) (hnh : ¬hitC tgt u x (s.base.signed m))
    (oa : SecAdvance.TapeSpec.Range (.inl (.inr q0)) → OracleComp SecAdvance.TapeSpec α) (ih : IHyp tgt oa)
    (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt (.inl (.inr q0)) oa s W ms n k X Y] =
      𝒮[cellAns tgt u x >>= fun y => PhiP tgt (oa y) (cacheIt s q0 y) W ms 0 0 Zf Zf] := by
  have h1 : 𝒮[PhiQ tgt (.inl (.inr q0)) oa s W ms n k X Y] =
      𝒮[sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => repW tgt ms W >>= fun w =>
        cellAns tgt u x >>= fun y => G tgt (oa y) (stT (cacheIt s q0 y) w e (X d e) (Y d e)) d] := by
    unfold PhiQ
    refine congr_pre n k ms W fun d e w hw1 => ?_
    obtain ⟨aw, hwa⟩ := repW_some hw1 hw
    rw [step97_raw3 hq3, raw97_cell_stT hc hco, touch_stT_some hwa]
    simp only [pure_bind, cell_nonhit_stT hnh, Functor.map_map, bind_map_left]
  rw [h1, swap_pre]
  exact evalSPMF_bind_congr' _ fun y => ih y (cacheIt s q0 y) W ms n k X Y hT

theorem dead_flag {s : State97 Salt} {q0 : Query} {m : Message} {x : Salt} (hco : cellOf q0 = some (m, x))
    {u : SecAdvance.Row} (hh : hitC tgt u x (s.base.signed m)) {w : Walk97} {v : BitVec 256}
    (hwv : w m = some (u, v)) (e D E : List (BitVec 256)) :
    Dead tgt (stT (flagIt s q0 m x v []) w e D E) m := by
  refine ⟨u, v, hwv, Or.inr (Or.inr ⟨?_, fun k hk => ?_⟩)⟩
  · show Function.update s.flags m (some (x, v)) m ≠ none
    rw [Function.update_self]
    exact Option.some_ne_none _
  · rw [hit_query hco hh hk]
    show (s.base.cache.cacheQuery q0 v) q0 ≠ none
    rw [QueryCache.cacheQuery_self]
    exact Option.some_ne_none _

theorem case_hit {α : Type} {q0 : Query} (hq3 : tagOf q0 = 3) {s : State97 Salt} (hc : s.base.cache q0 = none)
    {m : Message} {x : Salt} (hco : cellOf q0 = some (m, x)) {W : Walk97} {u : SecAdvance.Row} {a0 : BitVec 256}
    (hw : W m = some (u, a0)) (hh : hitC tgt u x (s.base.signed m))
    (oa : SecAdvance.TapeSpec.Range (.inl (.inr q0)) → OracleComp SecAdvance.TapeSpec α) (ih : IHyp tgt oa)
    (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt (.inl (.inr q0)) oa s W ms n k X Y] =
      𝒮[drawAcc tgt >>= fun v => PhiP tgt (oa v) (flagIt s q0 m x v []) W ms 0 0 Zf Zf] := by
  have hm : m ∈ ms := (hT.2 m).1 (by rw [hw]; exact Option.some_ne_none _)
  have h1 : 𝒮[PhiQ tgt (.inl (.inr q0)) oa s W ms n k X Y] =
      𝒮[sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => repW tgt (ms.erase m) W >>= fun w1 =>
        drawAcc tgt >>= fun r => hitStep q0 m x r (stT s (setAw m r w1) e (X d e) (Y d e)) >>= fun z =>
          G tgt (oa z.1) z.2 d] := by
    unfold PhiQ
    rw [extract_pre n k hT.1 hm W]
    refine evalSPMF_bind_congr' _ fun d => evalSPMF_bind_congr' _ fun e =>
      evalSPMF_bind_congr fun w1 hw1 => evalSPMF_bind_congr' _ fun r => ?_
    obtain ⟨a1, hwa⟩ := repW_some hw1 hw
    have hwr : setAw m r w1 m = some (u, r) := by
      rw [setAw_self, hwa]
      rfl
    rw [step97_raw3 hq3, raw97_cell_stT hc hco, touch_stT_some hwr]
    simp only [pure_bind, bind_map_left, cell_hit_stT hh]
  rw [h1]
  cases k with
  | zero =>
    have h2 : 𝒮[sampleEarly tgt n >>= fun d => sampleEarly tgt 0 >>= fun e => repW tgt (ms.erase m) W >>= fun w1 =>
        drawAcc tgt >>= fun r => hitStep q0 m x r (stT s (setAw m r w1) e (X d e) (Y d e)) >>= fun z =>
          G tgt (oa z.1) z.2 d] =
        𝒮[sampleEarly tgt n >>= fun d => sampleEarly tgt 0 >>= fun e => repW tgt (ms.erase m) W >>= fun w1 =>
          drawAcc tgt >>= fun v => drawAcc tgt >>= fun r =>
            G tgt (oa v) (stT (flagIt s q0 m x v []) (setAw m r w1) e (X d e) (Y d e)) d] := by
      refine evalSPMF_bind_congr' _ fun d => evalSPMF_bind_congr fun e he => ?_
      have he0 : e = [] := by
        rw [sampleEarly_zero, support_pure, Set.mem_singleton_iff] at he
        exact he
      subst he0
      refine evalSPMF_bind_congr fun w1 hw1 => evalSPMF_bind_congr' _ fun v => ?_
      obtain ⟨a1, hwa⟩ := repW_some hw1 hw
      have hwv : setAw m v w1 m = some (u, v) := by
        rw [setAw_self, hwa]
        rfl
      simp only [hitStep_nil_stT, pure_bind]
      rw [← const_draw (drawAcc tgt)
        (G tgt (oa v) (stT (flagIt s q0 m x v []) (setAw m v w1) [] (X d []) (Y d [])) d)]
      refine evalSPMF_bind_congr' _ fun r => ?_
      have hirr := irr (oa v) (stT (flagIt s q0 m x v []) (setAw m v w1) [] (X d []) (Y d [])) d m r
        (dead_flag hco hh hwv [] (X d []) (Y d []))
      rw [setS_stT, setAw_setAw_same] at hirr
      exact hirr.symm
    rw [h2, swap_pre]
    refine evalSPMF_bind_congr' _ fun v => ?_
    exact (extract_pre n 0 hT.1 hm W (fun d e w => G tgt (oa v)
      (stT (flagIt s q0 m x v []) w e (X d e) (Y d e)) d)).symm.trans
      (ih v (flagIt s q0 m x v []) W ms n 0 X Y hT)
  | succ k' =>
    rw [sampleEarly_succ]
    simp only [bind_assoc, pure_bind, hitStep_cons_stT]
    refine (evalSPMF_bind_bind_swap _ _ _).trans (evalSPMF_bind_congr' _ fun e1 => ?_)
    exact (extract_pre n k' hT.1 hm W (fun d es w => G tgt (oa e1)
      (stT (flagIt s q0 m x e1 []) w es (X d (e1 :: es)) (Y d (e1 :: es))) d)).symm.trans
      (ih e1 (flagIt s q0 m x e1 []) W ms n k' (fun d es => X d (e1 :: es)) (fun d es => Y d (e1 :: es)) hT)

theorem touch_first_raw {α : Type} {q0 : Query} (hq3 : tagOf q0 = 3) {s : State97 Salt}
    (hc : s.base.cache q0 = none) {m : Message} {x : Salt} (hco : cellOf q0 = some (m, x)) {W : Walk97}
    (hw : W m = none) (oa : SecAdvance.TapeSpec.Range (.inl (.inr q0)) → OracleComp SecAdvance.TapeSpec α)
    (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt (.inl (.inr q0)) oa s W ms n k X Y] =
      𝒮[SecAdvance.draw >>= fun u =>
        PhiQ tgt (.inl (.inr q0)) oa s (Function.update W m (some (u, 0))) (m :: ms) n k X Y] := by
  have hm : m ∉ ms := fun h => ((hT.2 m).2 h) hw
  have h1 : 𝒮[PhiQ tgt (.inl (.inr q0)) oa s W ms n k X Y] =
      𝒮[sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => repW tgt ms W >>= fun w =>
        SecAdvance.draw >>= fun u => drawAcc tgt >>= fun a =>
          cellStep97 tgt q0 m x (u, a) (stT s (Function.update w m (some (u, a))) e (X d e) (Y d e)) >>= fun z =>
            G tgt (oa z.1) z.2 d] := by
    unfold PhiQ
    refine congr_pre n k ms W fun d e w hw1 => ?_
    have hwn : w m = none := repW_none hw1 hw
    rw [step97_raw3 hq3, raw97_cell_stT hc hco, touch_stT_none hwn]
    simp only [bind_assoc, pure_bind, bind_map_left]
  have h2 : ∀ u, PhiQ tgt (.inl (.inr q0)) oa s (Function.update W m (some (u, 0))) (m :: ms) n k X Y =
      sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => drawAcc tgt >>= fun a =>
        repW tgt ms W >>= fun w =>
          cellStep97 tgt q0 m x (u, a) (stT s (Function.update w m (some (u, a))) e (X d e) (Y d e)) >>= fun z =>
            G tgt (oa z.1) z.2 d := by
    intro u
    unfold PhiQ
    have hr : ∀ a, repW tgt ms (setAw m a (Function.update W m (some (u, 0)))) =
        (fun w => Function.update w m (some (u, a))) <$> repW tgt ms W := by
      intro a
      rw [setAw_update_self]
      exact repW_comm (fun w => Function.update w m (some (u, a)))
        (fun m' hm' r' w' => (setAw_update_ne (fun (h : m' = m) => hm (h ▸ hm')) r' _ w').symm) W
    simp only [repW, bind_assoc, hr, bind_map_left, step97_raw3 hq3, raw97_cell_stT hc hco, touch_stT_update,
      pure_bind]
  rw [h1, swap_pre]
  refine evalSPMF_bind_congr' _ fun u => ?_
  rw [h2 u]
  exact evalSPMF_bind_congr' _ fun d => evalSPMF_bind_congr' _ fun e => evalSPMF_bind_bind_swap _ _ _

theorem case_signed {α : Type} {m : Message} {s : State97 Salt} {r0 : SecAdvance.Row}
    (hs : s.base.signed m = some r0)
    (oa : SecAdvance.TapeSpec.Range (.inr m) → OracleComp SecAdvance.TapeSpec α) (ih : IHyp tgt oa)
    (W : Walk97) (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt (.inr m) oa s W ms n k X Y] = 𝒮[PhiP tgt (oa r0) s W ms 0 0 Zf Zf] := by
  have h1 : PhiQ tgt (.inr m) oa s W ms n k X Y = PhiP tgt (oa r0) s W ms n k X Y := by
    unfold PhiQ PhiP
    simp only [step97_sign, sign97_signed_stT hs, pure_bind]
  rw [h1]
  exact ih r0 s W ms n k X Y hT

theorem touch_first_sign {α : Type} {m : Message} {s : State97 Salt} (hs : s.base.signed m = none)
    {W : Walk97} (hw : W m = none)
    (oa : SecAdvance.TapeSpec.Range (.inr m) → OracleComp SecAdvance.TapeSpec α)
    (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt (.inr m) oa s W ms n k X Y] =
      𝒮[SecAdvance.draw >>= fun u =>
        PhiQ tgt (.inr m) oa s (Function.update W m (some (u, 0))) (m :: ms) n k X Y] := by
  have hm : m ∉ ms := fun h => ((hT.2 m).2 h) hw
  have h1 : 𝒮[PhiQ tgt (.inr m) oa s W ms n k X Y] =
      𝒮[sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => repW tgt ms W >>= fun w =>
        SecAdvance.draw >>= fun u => drawAcc tgt >>= fun a =>
          signStep97 tgt m d (u, a) (stT s (Function.update w m (some (u, a))) e (X d e) (Y d e)) >>= fun z =>
            G tgt (oa z.1) z.2.1 z.2.2] := by
    unfold PhiQ
    refine congr_pre n k ms W fun d e w hw1 => ?_
    have hwn : w m = none := repW_none hw1 hw
    rw [step97_sign, sign97_unsigned_stT hs, touch_stT_none hwn]
    simp only [bind_assoc, pure_bind]
    rfl
  have h2 : ∀ u, PhiQ tgt (.inr m) oa s (Function.update W m (some (u, 0))) (m :: ms) n k X Y =
      sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => drawAcc tgt >>= fun a =>
        repW tgt ms W >>= fun w =>
          signStep97 tgt m d (u, a) (stT s (Function.update w m (some (u, a))) e (X d e) (Y d e)) >>= fun z =>
            G tgt (oa z.1) z.2.1 z.2.2 := by
    intro u
    unfold PhiQ
    have hr : ∀ a, repW tgt ms (setAw m a (Function.update W m (some (u, 0)))) =
        (fun w => Function.update w m (some (u, a))) <$> repW tgt ms W := by
      intro a
      rw [setAw_update_self]
      exact repW_comm (fun w => Function.update w m (some (u, a)))
        (fun m' hm' r' w' => (setAw_update_ne (fun (h : m' = m) => hm (h ▸ hm')) r' _ w').symm) W
    simp only [repW, bind_assoc, hr, bind_map_left, step97_sign, sign97_unsigned_stT hs, touch_stT_update,
      pure_bind]
    rfl
  rw [h1, swap_pre]
  refine evalSPMF_bind_congr' _ fun u => ?_
  rw [h2 u]
  exact evalSPMF_bind_congr' _ fun d => evalSPMF_bind_congr' _ fun e => evalSPMF_bind_bind_swap _ _ _

theorem case_nonuse {α : Type} {m : Message} {s : State97 Salt} (hs : s.base.signed m = none)
    {W : Walk97} {u : SecAdvance.Row} {a0 : BitVec 256} (hw : W m = some (u, a0))
    (hnu : ¬useS tgt u (s.flags m))
    (oa : SecAdvance.TapeSpec.Range (.inr m) → OracleComp SecAdvance.TapeSpec α) (ih : IHyp tgt oa)
    (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt (.inr m) oa s W ms n k X Y] =
      𝒮[PhiP tgt (oa (srow tgt u (s.flags m))) (installIt tgt s m (srow tgt u (s.flags m))) W ms 0 0 Zf Zf] := by
  have h1 : 𝒮[PhiQ tgt (.inr m) oa s W ms n k X Y] =
      𝒮[PhiP tgt (oa (srow tgt u (s.flags m))) (installIt tgt s m (srow tgt u (s.flags m))) W ms n k X Y] := by
    unfold PhiQ PhiP
    refine congr_pre n k ms W fun d e w hw1 => ?_
    obtain ⟨aw, hwa⟩ := repW_some hw1 hw
    rw [step97_sign, sign97_unsigned_stT hs, touch_stT_some hwa]
    simp only [pure_bind, sign_nonuse_stT hnu]
  rw [h1]
  exact ih _ _ W ms n k X Y hT

theorem case_use {α : Type} {m : Message} {s : State97 Salt} (hs : s.base.signed m = none)
    {W : Walk97} {u : SecAdvance.Row} {a0 : BitVec 256} (hw : W m = some (u, a0)) (hu : useS tgt u (s.flags m))
    (oa : SecAdvance.TapeSpec.Range (.inr m) → OracleComp SecAdvance.TapeSpec α) (ih : IHyp tgt oa)
    (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt (.inr m) oa s W ms n k X Y] =
      𝒮[drawAcc tgt >>= fun v =>
        PhiP tgt (oa (fillRow tgt u v)) (installIt tgt s m (fillRow tgt u v)) W ms 0 0 Zf Zf] := by
  have hm : m ∈ ms := (hT.2 m).1 (by rw [hw]; exact Option.some_ne_none _)
  have h1 : 𝒮[PhiQ tgt (.inr m) oa s W ms n k X Y] =
      𝒮[sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => repW tgt (ms.erase m) W >>= fun w1 =>
        drawAcc tgt >>= fun r => useStep tgt m d (u, r) (stT s (setAw m r w1) e (X d e) (Y d e)) >>= fun z =>
          G tgt (oa z.1) z.2.1 z.2.2] := by
    unfold PhiQ
    rw [extract_pre n k hT.1 hm W]
    refine evalSPMF_bind_congr' _ fun d => evalSPMF_bind_congr' _ fun e =>
      evalSPMF_bind_congr fun w1 hw1 => evalSPMF_bind_congr' _ fun r => ?_
    obtain ⟨a1, hwa⟩ := repW_some hw1 hw
    have hwr : setAw m r w1 m = some (u, r) := by
      rw [setAw_self, hwa]
      rfl
    rw [step97_sign, sign97_unsigned_stT hs, touch_stT_some hwr]
    simp only [pure_bind, sign_use_stT hu]
    rfl
  rw [h1]
  cases n with
  | zero =>
    have h2 : 𝒮[sampleEarly tgt 0 >>= fun d => sampleEarly tgt k >>= fun e => repW tgt (ms.erase m) W >>= fun w1 =>
        drawAcc tgt >>= fun r => useStep tgt m d (u, r) (stT s (setAw m r w1) e (X d e) (Y d e)) >>= fun z =>
          G tgt (oa z.1) z.2.1 z.2.2] =
        𝒮[sampleEarly tgt 0 >>= fun d => sampleEarly tgt k >>= fun e => repW tgt (ms.erase m) W >>= fun w1 =>
          drawAcc tgt >>= fun v => drawAcc tgt >>= fun r =>
            G tgt (oa (fillRow tgt u v)) (stT (installIt tgt s m (fillRow tgt u v)) (setAw m r w1) e (X d e) (Y d e)) d] := by
      refine evalSPMF_bind_congr fun d hd => ?_
      have hd0 : d = [] := by
        rw [sampleEarly_zero, support_pure, Set.mem_singleton_iff] at hd
        exact hd
      subst hd0
      refine evalSPMF_bind_congr' _ fun e => evalSPMF_bind_congr fun w1 hw1 => evalSPMF_bind_congr' _ fun v => ?_
      obtain ⟨a1, hwa⟩ := repW_some hw1 hw
      have hwv : setAw m v w1 m = some (u, v) := by
        rw [setAw_self, hwa]
        rfl
      simp only [useStep_nil_stT, pure_bind]
      have hdead : Dead tgt (stT (installIt tgt s m (fillRow tgt u v)) (setAw m v w1) e (X [] e) (Y [] e)) m := by
        refine ⟨u, v, hwv, Or.inr (Or.inl ?_)⟩
        show Function.update s.base.signed m (some (fillRow tgt u v)) m ≠ none
        rw [Function.update_self]
        exact Option.some_ne_none _
      rw [← const_draw (drawAcc tgt) (G tgt (oa (fillRow tgt u v))
        (stT (installIt tgt s m (fillRow tgt u v)) (setAw m v w1) e (X [] e) (Y [] e)) [])]
      refine evalSPMF_bind_congr' _ fun r => ?_
      have hirr := irr (oa (fillRow tgt u v))
        (stT (installIt tgt s m (fillRow tgt u v)) (setAw m v w1) e (X [] e) (Y [] e)) [] m r hdead
      rw [setS_stT, setAw_setAw_same] at hirr
      exact hirr.symm
    rw [h2, swap_pre]
    refine evalSPMF_bind_congr' _ fun v => ?_
    exact (extract_pre 0 k hT.1 hm W (fun d e w => G tgt (oa (fillRow tgt u v))
      (stT (installIt tgt s m (fillRow tgt u v)) w e (X d e) (Y d e)) d)).symm.trans
      (ih (fillRow tgt u v) (installIt tgt s m (fillRow tgt u v)) W ms 0 k X Y hT)
  | succ n' =>
    rw [sampleEarly_succ]
    simp only [bind_assoc, pure_bind, useStep_cons_stT]
    refine evalSPMF_bind_congr' _ fun d1 => ?_
    exact (extract_pre n' k hT.1 hm W (fun ds e w => G tgt (oa (fillRow tgt u d1))
      (stT (installIt tgt s m (fillRow tgt u d1)) w e (X (d1 :: ds) e) (Y (d1 :: ds) e)) ds)).symm.trans
      (ih (fillRow tgt u d1) (installIt tgt s m (fillRow tgt u d1)) W ms n' k
        (fun ds e => X (d1 :: ds) e) (fun ds e => Y (d1 :: ds) e) hT)

theorem stepQ_raw {α : Type} {q0 : Query} (hq3 : tagOf q0 = 3)
    (oa : SecAdvance.TapeSpec.Range (.inl (.inr q0)) → OracleComp SecAdvance.TapeSpec α) (ih : IHyp tgt oa)
    (s : State97 Salt) (W : Walk97) (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt (.inl (.inr q0)) oa s W ms n k X Y] = 𝒮[PhiQ tgt (.inl (.inr q0)) oa s W ms 0 0 Zf Zf] := by
  cases hc : s.base.cache q0 with
  | some y => rw [case_cached hq3 hc oa ih W ms hT, case_cached hq3 hc oa ih W ms hT]
  | none =>
    cases hco : cellOf q0 with
    | none => rw [case_fresh hq3 hc hco oa ih W ms hT, case_fresh hq3 hc hco oa ih W ms hT]
    | some mx =>
      obtain ⟨m, x⟩ := mx
      have touched : ∀ (W' : Walk97) (ms' : List Message), Tch W' ms' → ∀ u a0, W' m = some (u, a0) →
          ∀ n k (X Y : TapeFn), 𝒮[PhiQ tgt (.inl (.inr q0)) oa s W' ms' n k X Y] =
            𝒮[PhiQ tgt (.inl (.inr q0)) oa s W' ms' 0 0 Zf Zf] := by
        intro W' ms' hT' u a0 hw' n k X Y
        by_cases hh : hitC tgt u x (s.base.signed m)
        · rw [case_hit hq3 hc hco hw' hh oa ih ms' hT', case_hit hq3 hc hco hw' hh oa ih ms' hT']
        · rw [case_nonhit hq3 hc hco hw' hh oa ih ms' hT', case_nonhit hq3 hc hco hw' hh oa ih ms' hT']
      cases hw : W m with
      | some ua => exact touched W ms hT ua.1 ua.2 hw n k X Y
      | none =>
        rw [touch_first_raw hq3 hc hco hw oa ms hT n k X Y, touch_first_raw hq3 hc hco hw oa ms hT 0 0 Zf Zf]
        refine evalSPMF_bind_congr' _ fun u => ?_
        exact touched _ _ (Tch_cons hT hw (u, 0)) u 0 (Function.update_self _ _ _) n k X Y

theorem stepQ_sign {α : Type} (m : Message)
    (oa : SecAdvance.TapeSpec.Range (.inr m) → OracleComp SecAdvance.TapeSpec α) (ih : IHyp tgt oa)
    (s : State97 Salt) (W : Walk97) (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt (.inr m) oa s W ms n k X Y] = 𝒮[PhiQ tgt (.inr m) oa s W ms 0 0 Zf Zf] := by
  cases hs : s.base.signed m with
  | some r0 => rw [case_signed hs oa ih W ms hT, case_signed hs oa ih W ms hT]
  | none =>
    have touched : ∀ (W' : Walk97) (ms' : List Message), Tch W' ms' → ∀ u a0, W' m = some (u, a0) →
        ∀ n k (X Y : TapeFn), 𝒮[PhiQ tgt (.inr m) oa s W' ms' n k X Y] =
          𝒮[PhiQ tgt (.inr m) oa s W' ms' 0 0 Zf Zf] := by
      intro W' ms' hT' u a0 hw' n k X Y
      by_cases hu : useS tgt u (s.flags m)
      · rw [case_use hs hw' hu oa ih ms' hT', case_use hs hw' hu oa ih ms' hT']
      · rw [case_nonuse hs hw' hu oa ih ms' hT', case_nonuse hs hw' hu oa ih ms' hT']
    cases hw : W m with
    | some ua => exact touched W ms hT ua.1 ua.2 hw n k X Y
    | none =>
      rw [touch_first_sign hs hw oa ms hT n k X Y, touch_first_sign hs hw oa ms hT 0 0 Zf Zf]
      refine evalSPMF_bind_congr' _ fun u => ?_
      exact touched _ _ (Tch_cons hT hw (u, 0)) u 0 (Function.update_self _ _ _) n k X Y

theorem stepQ {α : Type} (t0 : SecAdvance.TapeSpec.Domain)
    (oa : SecAdvance.TapeSpec.Range t0 → OracleComp SecAdvance.TapeSpec α) (ih : IHyp tgt oa)
    (s : State97 Salt) (W : Walk97) (ms : List Message) (hT : Tch W ms) (n k : Nat) (X Y : TapeFn) :
    𝒮[PhiQ tgt t0 oa s W ms n k X Y] = 𝒮[PhiQ tgt t0 oa s W ms 0 0 Zf Zf] := by
  rcases t0 with (n0 | q0) | m0
  · rw [case_coin n0 oa ih s W ms hT, case_coin n0 oa ih s W ms hT]
  · by_cases hq : tagOf q0 = 3
    · exact stepQ_raw hq oa ih s W ms hT n k X Y
    · rw [case_hash hq oa ih s W ms hT, case_hash hq oa ih s W ms hT]
  · exact stepQ_sign m0 oa ih s W ms hT n k X Y

/-- **The exchange.** On presampled tapes, with the pending values of the touched messages redrawn, the law of
the observation does not depend on the tapes. -/
theorem main_gen {α : Type} (p : OracleComp SecAdvance.TapeSpec α) :
    ∀ (s : State97 Salt) (W : Walk97) (ms : List Message) (n k : Nat) (X Y : TapeFn), Tch W ms →
      𝒮[PhiP tgt p s W ms n k X Y] = 𝒮[PhiP tgt p s W ms 0 0 Zf Zf] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro s W ms n k X Y _
    rw [PhiP_pure, PhiP_pure]
  | query_bind t0 oa ih =>
    intro s W ms n k X Y hT
    have key := stepQ t0 oa (fun z s W ms n k X Y hT => ih z s W ms n k X Y hT) s W ms hT n k X Y
    unfold PhiQ G at key
    unfold PhiP G
    simp only [run_simulateQ_query_bind, map_bind, tapeImpl97_run]
    exact key

end Presample97A

/-- **S2'.** Running on presampled digest / early tapes has the law of the pending game (empty tapes: every honest value
is the pending value drawn at first touch), with the tape bookkeeping forgotten. Two exchanges: pending values =
fresh accepted draws at their first use (they are unread until then), and presampled tape cells = fresh draws at use
(`digest_presample`-style). -/
theorem presample97 {α : Type} (p : OracleComp SecAdvance.TapeSpec α) (n k : Nat) :
    𝒮[(fun z : α × TapeState97 => (z.1, forget97 tgt z.2.1)) <$>
          (simulateQ (tapeImpl97 tgt) p).run (init97 [] [], [])] =
    𝒮[sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e =>
        (fun z : α × TapeState97 => (z.1, forget97 tgt z.2.1)) <$>
          (simulateQ (tapeImpl97 tgt) p).run (init97 d e, d)] := by
  have hT : Presample97A.Tch (fun _ => none) [] :=
    ⟨List.nodup_nil, fun m => ⟨fun h => absurd rfl h, fun h => absurd h (List.not_mem_nil)⟩⟩
  have h := Presample97A.main_gen (tgt := tgt) p (init97 [] []) (fun _ => none) [] n k (fun d _ => d)
    (fun _ e => e) hT
  unfold Presample97A.PhiP at h
  simp only [Presample97A.repW, pure_bind, Presample97A.sampleEarly_zero] at h
  exact h.symm


end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Laws
