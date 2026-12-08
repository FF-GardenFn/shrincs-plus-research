import ShrincsGolfCandidate.F5_2871.SecCoverage
import ShrincsGolfCandidate.F5_2871.Completeness
import ShrincsGolfCandidate.F5_2871.Salt97.Program97

/-!
# SALT97 observed tape game: the flagged counterpart of `SecCoverage.step` / `SecCoverage.observe`

`step97` answers one `TapeSpec` query against the flagged state with the presampled signing tape: coins as today, raw
tag-3 `H_MSG` queries through `FlagStep.raw97` (flag coin, early-tape read), other hash queries through `SecAdvance.raw`,
and first signings through `Sign97.sign97` on the tape. `observe97` records the probes and the coverage marks of fresh
unflagged raw answers exactly as `SecCoverage.observe` does; the flag count and the flags are read from the final state.
-/

namespace ShrincsGolfCandidate.F5_2871.SecObserve97

open ShrincsGolf Requests BgsCode BgsCover OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open Salt97.FlagStep Salt97.Sign97 Salt97.Program97
open scoped ENNReal

variable {tgt : Nat → Nat}

/-- The flagged tape state: the flagged game state and the unread digest tape. -/
abbrev TapeState97 := State97 Salt × List (BitVec 256)

variable (tgt) in
/-- One flagged tape step (counterpart of `SecCoverage.step`). -/
noncomputable def step97 (q : SecAdvance.TapeSpec.Domain) (s : TapeState97) :
    ProbComp (SecAdvance.TapeSpec.Range q × TapeState97) :=
  match q with
  | .inl q => (fun z => (z.1, z.2, s.2)) <$> ((programmed97 tgt) (.inl q)).run s.1
  | .inr m => sign97 tgt s.1 m s.2

variable (tgt) in
/-- A fresh raw `H_MSG` answer that is not an early hit and lands on the covered set (counterpart of
`SecCoverage.marked`, read on the base cache). The post-state `s'` excludes early hits (`s'.1.count = s.1.count`):
an early-hit answer is a cap cell, covered by the cap set trivially, and is charged by C3 (`Laws.coverF`) instead. -/
def marked97 (h : List HMsgDecoded) (s s' : TapeState97) :
    (q : SecAdvance.TapeSpec.Domain) → SecAdvance.TapeSpec.Range q → Prop
  | .inl (.inr q), x => tagOf q = 3 ∧ s.1.base.cache q = none ∧ s'.1.count = s.1.count ∧
      ((hmsgAcceptT tgt) x = true ∧ bgsCoveredList h (decodeHMsg x))
  | _, _ => False

/-- The record of a flagged run (counterpart of `SecCoverage.Observed`). -/
structure Observed97 (α : Type) where
  value : α
  state : TapeState97
  calls : List Query
  hit : Bool

variable (tgt) in
noncomputable def record97 {α : Type} (h : List HMsgDecoded) (s s' : TapeState97)
    (q : SecAdvance.TapeSpec.Domain) (v : SecAdvance.TapeSpec.Range q) (z : Observed97 α) : Observed97 α := by
  classical
  exact {z with calls := SecCoverage.probes q ++ z.calls, hit := decide ((marked97 tgt) h s s' q v) || z.hit}

variable (tgt) in
/-- The flagged observer (counterpart of `SecCoverage.observe`). -/
noncomputable def observe97 {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α) :
    TapeState97 → ProbComp (Observed97 α) :=
  OracleComp.construct (fun a s => pure ⟨a, s, [], false⟩) (fun q _ rec s => do
    let (v, s') ← (step97 tgt) q s
    (record97 tgt) h s s' q v <$> rec v s') p

/-- The flag count of a flagged run. -/
def flagCount {α : Type} (z : Observed97 α) : Nat := z.state.1.count

theorem observe97_pure {α : Type} (h : List HMsgDecoded) (a : α) (s : TapeState97) :
    (observe97 tgt) h (pure a : OracleComp SecAdvance.TapeSpec α) s = pure ⟨a, s, [], false⟩ := by
  simp [observe97, construct_pure]

theorem observe97_query_bind {α : Type} (h : List HMsgDecoded) (q : SecAdvance.TapeSpec.Domain)
    (k : SecAdvance.TapeSpec.Range q → OracleComp SecAdvance.TapeSpec α) (s : TapeState97) :
    (observe97 tgt) h ((SecAdvance.TapeSpec.query q : OracleComp SecAdvance.TapeSpec _) >>= k) s =
      ((step97 tgt) q s >>= fun x => (record97 tgt) h s x.2 q x.1 <$> (observe97 tgt) h (k x.1) x.2) := by
  simp only [observe97, construct_query_bind]

/-! ### Coverage charge of the flagged observer (given the one-step charge of `step97`) -/

variable (tgt) in
/-- The one-step coverage charge of the flagged step: a marked answer (post-state aware) costs at most the step's probe
rate. -/
def StepCharge97 (h : List HMsgDecoded) : Prop :=
  ∀ (q : SecAdvance.TapeSpec.Domain) (s : TapeState97),
    Pr[fun z => (marked97 tgt) h s z.2 q z.1 | (step97 tgt) q s] ≤
      ((SecCoverage.probes q).map ((SecCoverage.rate tgt) h)).sum

/-- **Run charge** (counterpart of `SecCoverage.coverage_charge`): given the one-step charge, a covered fresh
non-early answer occurs with probability at most the expected probe rate of the run. -/
theorem coverage97_charge {α : Type} (h : List HMsgDecoded) (charge : StepCharge97 tgt h)
    (p : OracleComp SecAdvance.TapeSpec α) (s : TapeState97) :
    Pr[fun z => z.hit = true | (observe97 tgt) h p s] ≤
      expectedValue ((observe97 tgt) h p s) (fun z => (z.calls.map ((SecCoverage.rate tgt) h)).sum) := by
  classical
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [observe97, construct_pure]
  | query_bind q k ih =>
    rw [observe97_query_bind]
    rw [probEvent_bind_eq_expectedValue, SecCoverage.mean_bind]
    have he (x : SecAdvance.TapeSpec.Range q × TapeState97) :
        expectedValue ((record97 tgt) h s x.2 q x.1 <$> (observe97 tgt) h (k x.1) x.2)
            (fun z => (z.calls.map ((SecCoverage.rate tgt) h)).sum) =
          ((SecCoverage.probes q).map ((SecCoverage.rate tgt) h)).sum +
            expectedValue ((observe97 tgt) h (k x.1) x.2) (fun z => (z.calls.map ((SecCoverage.rate tgt) h)).sum) := by
      simp only [map_eq_pure_bind, SecCoverage.mean_bind, SecCoverage.mean_pure, record97, List.map_append,
        List.sum_append, expectedValue_add, SecCoverage.mean_const]
    simp only [he, expectedValue_add, SecCoverage.mean_const]
    refine le_trans ?_ (add_le_add (charge q s) le_rfl)
    rw [← SecCoverage.mean_indicator, ← expectedValue_add]
    apply expectedValue_mono
    intro x
    rw [probEvent_map]
    by_cases hx : (marked97 tgt) h s x.2 q x.1
    · simp only [hx, if_true]
      exact probEvent_le_one.trans le_self_add
    · simp only [Function.comp_def, record97, hx, decide_false, Bool.false_or, if_false, zero_add]
      exact ih x.1 x.2

/-! ### The one-step charge of the flagged step -/

set_option linter.constructorNameAsVariable false

/-- The touch keeps the count. -/
theorem touch_count {s : State97 Salt} {m : Message} {z : (SecAdvance.Row × BitVec 256) × State97 Salt}
    (hz : z ∈ support (touch s m tgt)) : z.2.count = s.count := by
  cases hw : s.walk m with
  | some ua =>
    simp only [touch, hw, mem_support_pure_iff] at hz
    subst hz
    rfl
  | none =>
    simp only [touch, hw, mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨u, _, a, _, rfl⟩ := hz
    rfl

theorem counter_ofNat_val (c : SecAdvance.Counter) : (Fin.ofNat (2 ^ 25) c.val : SecAdvance.Counter) = c := by
  ext
  simp

/-- Walk cells before the first accepted index are rejected. -/
theorem stop_some_lt_rejected {u : SecAdvance.Row} {k : Nat} (hs : SecAdvance.stop tgt u = some k)
    (c : SecAdvance.Counter) (hc : c.val < k) : (hmsgAcceptT tgt) (u.2 c) = false := by
  have h1 := (Spec.findCtrAux_spec _ _ _ _ hs).2.2.2 c.val (Nat.zero_le _) hc
  simpa only [counter_ofNat_val] using h1

/-- With no accepted walk cell, every walk cell is rejected. -/
theorem stop_none_rejected {u : SecAdvance.Row} (hs : SecAdvance.stop tgt u = none) (c : SecAdvance.Counter) :
    (hmsgAcceptT tgt) (u.2 c) = false := by
  have h1 := (Completeness.findCtr_none _ _ _).mp hs c
  simpa only [Nat.zero_add, counter_ofNat_val] using h1

/-- The covered-and-accepted event of one answer. -/
def CovAcc (h : List HMsgDecoded) (y : BitVec 256) : Prop :=
  (hmsgAcceptT tgt) y = true ∧ bgsCoveredList h (decodeHMsg y)

/-- The marked event of a raw step from state `s`. -/
def RawMarked (h : List HMsgDecoded) (q : Query) (s : State97 Salt) (z : BitVec 256 × State97 Salt) : Prop :=
  s.base.cache q = none ∧ z.2.count = s.count ∧ CovAcc (tgt := tgt) h z.1

theorem uniform_rawMarked (h : List HMsgDecoded) (q : Query) (s : State97 Salt) (f : BitVec 256 → State97 Salt) :
    Pr[RawMarked (tgt := tgt) h q s | (fun y => (y, f y)) <$> ($ᵗ BitVec 256)] ≤ (SecCoverage.density tgt) h := by
  rw [probEvent_map]
  exact probEvent_mono (fun y _ hy => hy.2.2)

theorem rejected_rawMarked (h : List HMsgDecoded) (q : Query) (s : State97 Salt) (y : BitVec 256)
    (st : State97 Salt) (hy : (hmsgAcceptT tgt) y = false) :
    Pr[RawMarked (tgt := tgt) h q s | (pure (y, st) : ProbComp (BitVec 256 × State97 Salt))] ≤
      (SecCoverage.density tgt) h := by
  refine le_of_eq_of_le (probEvent_eq_zero (fun z hz hev => ?_)) zero_le
  rw [mem_support_pure_iff] at hz
  subst hz
  have hacc : (hmsgAcceptT tgt) y = true := hev.2.2.1
  rw [hy] at hacc
  exact Bool.false_ne_true hacc

theorem early_rawMarked (h : List HMsgDecoded) (q : Query) (s s1 : State97 Salt) (m : Message) (x : Salt)
    (e : BitVec 256) (es : List (BitVec 256)) (hcount : s1.count = s.count) :
    Pr[RawMarked (tgt := tgt) h q s | (pure (e, flagIt s1 q m x e es) : ProbComp (BitVec 256 × State97 Salt))] ≤
      (SecCoverage.density tgt) h := by
  refine le_of_eq_of_le (probEvent_eq_zero (fun z hz hev => ?_)) zero_le
  rw [mem_support_pure_iff] at hz
  subst hz
  have h2 : s1.count + 1 = s.count := hev.2.1
  omega

theorem cellStep97_marked_le (h : List HMsgDecoded) (q : Query) (s : State97 Salt) (m : Message) (x : Salt)
    (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt) (hcount : s1.count = s.count) :
    Pr[RawMarked (tgt := tgt) h q s | cellStep97 tgt q m x ua s1] ≤ (SecCoverage.density tgt) h := by
  unfold cellStep97
  cases hwk : walkIdx ua.1.1 x with
  | none =>
    dsimp only
    exact uniform_rawMarked h q s _
  | some c =>
    dsimp only
    cases hs : SecAdvance.stop tgt ua.1 with
    | none =>
      dsimp only
      exact rejected_rawMarked h q s _ _ (stop_none_rejected hs c)
    | some k =>
      dsimp only
      by_cases hlt : c.val < k
      · rw [if_pos hlt]
        exact rejected_rawMarked h q s _ _ (stop_some_lt_rejected hs c hlt)
      · rw [if_neg hlt]
        by_cases heq : c.val = k
        · rw [if_pos heq]
          cases hsg : s1.base.signed m with
          | none =>
            dsimp only
            cases he : s1.early with
            | cons e es =>
              dsimp only
              exact early_rawMarked h q s s1 m x e es hcount
            | nil =>
              dsimp only
              exact early_rawMarked h q s s1 m x ua.2 [] hcount
          | some r =>
            dsimp only
            exact uniform_rawMarked h q s _
        · rw [if_neg heq]
          exact uniform_rawMarked h q s _

/-- **The raw step's charge**: a fresh, non-early, accepted and covered answer has probability at most the density
of `h`. -/
theorem raw97_marked_le (h : List HMsgDecoded) (q : Query) (s : State97 Salt) :
    Pr[RawMarked (tgt := tgt) h q s | raw97 tgt q s] ≤ (SecCoverage.density tgt) h := by
  cases hc : s.base.cache q with
  | some y =>
    refine le_of_eq_of_le (probEvent_eq_zero (fun z _ hev => ?_)) zero_le
    have h1 : s.base.cache q = none := hev.1
    rw [hc] at h1
    exact Option.some_ne_none y h1
  | none =>
    cases hq : cellOf q with
    | none =>
      have e1 : raw97 tgt q s = (fun y => (y, cacheIt s q y)) <$> ($ᵗ BitVec 256) := by
        unfold raw97
        rw [hc]
        dsimp only
        rw [hq]
      rw [e1]
      exact uniform_rawMarked h q s _
    | some mx =>
      have e1 : raw97 tgt q s = touch s mx.1 tgt >>= fun p => cellStep97 tgt q mx.1 mx.2 p.1 p.2 := by
        unfold raw97
        rw [hc]
        dsimp only
        rw [hq]
      rw [e1, probEvent_bind_eq_expectedValue]
      exact expectedValue_le_of_support (fun p hp =>
        cellStep97_marked_le h q s mx.1 mx.2 p.1 p.2 (touch_count hp))

/-- **`StepCharge97` holds for every history**: coins and signings are never marked, non-`H_MSG`
hashes are not tag 3, and a tag-3 step is charged by `raw97_marked_le`. -/
theorem stepCharge97 (h : List HMsgDecoded) : StepCharge97 tgt h := by
  classical
  intro q s
  rcases q with ((n | q) | m)
  · refine le_of_eq_of_le (probEvent_eq_zero (fun z _ hev => ?_)) zero_le
    exact hev
  · by_cases htag : tagOf q = 3
    · simp only [SecCoverage.probes, SecCoverage.rate, htag, if_true, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      simp only [step97, programmed97, htag, if_true, StateT.run]
      rw [probEvent_map]
      refine le_trans (probEvent_mono (fun z _ hev => ?_)) (raw97_marked_le (tgt := tgt) h q s.1)
      exact ⟨hev.2.1, hev.2.2.1, hev.2.2.2⟩
    · refine le_of_eq_of_le (probEvent_eq_zero (fun z _ hev => ?_)) zero_le
      exact htag hev.1
  · refine le_of_eq_of_le (probEvent_eq_zero (fun z _ hev => ?_)) zero_le
    exact hev

end ShrincsGolfCandidate.F5_2871.SecObserve97
