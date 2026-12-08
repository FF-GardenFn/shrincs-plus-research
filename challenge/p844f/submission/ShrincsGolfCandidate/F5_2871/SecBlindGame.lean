import ShrincsGolfCandidate.F5_2871.BlindCore
import ShrincsGolfCandidate.F5_2871.SecTransfer
import ShrincsGolfCandidate.F5_2871.SecCodec
import ShrincsGolfCandidate.F5_2871.Rates

/-!
# F5_2871 Blind-Oracle Game and Public Frame Decoder

Generalizes the blind-oracle selective disclosure game to `F5_2871`'s 100% pure-additive
Fermat-5 scheme:
- 12-round Guardless/1-Guard Sparse De Bruijn FTS (`ALL11_1G_L3`, `u = 64` -> depth-6 `topAt`),
- Guarded leaves at `ri = 5` (binary: guard + child) and `ri = 11` (unary: guard),
- Guardless leaves at `ri ∈ {0..4, 6..10}` (unary: child in slot 1, canonical `guard = zeroNodeC`),
- 8B-header 6-block `WOTS_COMPRESS` (`kind = 7`, `htTree` packed in bits `24..63` of `word0`),
- 4-layer pure power-of-2 XMSS (`h = [10, 10, 9, 8]`, zero promoted trailing nodes),
- Per-query binding bill `≤ 8 * 2^128 + 45` in `baseUnit = (5 * 2^256)⁻¹`, i.e., `≤ Rates.rHi`.
-/

namespace ShrincsGolfCandidate.F5_2871.SecBlindGame

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open BlindCore (Blind Table Record Label)

/-- Unused in `F5_2871` (tables hold full 256-bit answers); kept for game-signature compatibility. -/
abbrev HighTable (D : Type) := D → BitVec 127

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- The output site and inputs decoded from an addressed public hash query. -/
structure Frame (D : Type) where
  site : D
  inputs : List (D × Label)

inductive Inspection (D : Type) where
  | known
  | different
  | guess (site : D) (value : Label)

def inspect {D : Type} (seen : Record D) : List (D × Label) → Inspection D
  | [] => .known
  | (d, x) :: rest =>
    match seen d with
    | none => .guess d x
    | some y => if x.Matches y then inspect seen rest else .different

variable {D : Type}

def Visible (seen : Record D) (p : D × Label) : Prop :=
  ∃ x, seen p.1 = some x ∧ p.2.Matches x

/-- Labels known to the blind interpreter are always their planted values. -/
def Sound (g : Table D) (seen : Record D) : Prop :=
  ∀ d x, seen d = some x → x = g d

def Frame.Matches (f : Frame D) (g : Table D) : Prop :=
  ∀ p ∈ f.inputs, p.2.Matches (g p.1)

private theorem inspect_known {g : Table D} {seen : Record D} (sound : Sound g seen)
    {xs : List (D × Label)} (h : inspect seen xs = .known) :
    ∀ p ∈ xs, Visible seen p ∧ p.2.Matches (g p.1) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨d, x⟩ := p
    cases hs : seen d with
    | none => simp [inspect, hs] at h
    | some y =>
      by_cases he : x.Matches y
      · simp only [inspect, hs, if_pos he] at h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | ht
        · exact ⟨⟨y, hs, he⟩, sound d y hs ▸ he⟩
        · exact ih h p ht
      · simp [inspect, hs, he] at h

private theorem inspect_different {g : Table D} {seen : Record D} (sound : Sound g seen)
    {xs : List (D × Label)} (h : inspect seen xs = .different) :
    ¬ ∀ p ∈ xs, p.2.Matches (g p.1) := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    obtain ⟨d, x⟩ := p
    cases hs : seen d with
    | none => simp [inspect, hs] at h
    | some y =>
      by_cases he : x.Matches y
      · simp only [inspect, hs, if_pos he] at h
        exact fun hall => ih h fun p hp => hall p (List.mem_cons_of_mem _ hp)
      · exact fun hall => he ((sound d y hs).symm ▸ hall _ (List.mem_cons_self ..))

private theorem inspect_guess {seen : Record D} {xs : List (D × Label)}
    {d : D} {x : Label} (h : inspect seen xs = .guess d x) :
    seen d = none ∧ (d, x) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    obtain ⟨e, y⟩ := p
    cases hs : seen e with
    | none =>
      simp only [inspect, hs, Inspection.guess.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hs, List.mem_cons_self ..⟩
    | some z =>
      by_cases he : y.Matches z
      · simp only [inspect, hs, if_pos he] at h
        exact ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩
      · simp [inspect, hs, he] at h

/-- Chain-form outputs (all chain steps, BGS leaves, and ALL BGS merges including round-0 roots). -/
def wideOutput (q : Query) : Bool :=
  [1, 2, 3, 4, 6].contains (Requests.kindOf q)

/-- The form in which the output of an addressed public query is consumed:
    chain (`NodeC`) for chain steps, BGS leaves, and ALL BGS merges (including round-0 roots);
    raw 256 bits for the internal tops (BGS level 0 and XMSS tops of layers `0..2`);
    and Merkle (`NodeM`) for BGS top merges (`lvl > 0`), `WOTS_COMPRESS`, and all remaining
    XMSS merges (including the layer-3 public-key root `ht = 8`). -/
def outputForm (q : Query) : BlindCore.Form :=
  let kind := Requests.kindOf q
  let header := (Requests.word0Of q).toNat
  let a := header / 2 ^ 8 % 16
  let ht := header / 2 ^ 12 % 16
  if wideOutput q then .chain
  else if kind = 5 ∧ a = 0 then .raw
  else if kind = 8 ∧ ((a = 0 ∧ ht = 10) ∨ (a = 1 ∧ ht = 10) ∨ (a = 2 ∧ ht = 9)) then .raw
  else .merkle

theorem outputForm_wide {q : Query} (wide : wideOutput q = true) : outputForm q = .chain := by
  simp [outputForm, wide]

theorem Form.weight_le (f : BlindCore.Form) : f.weight ≤ Rates.merkleWeight := by
  cases f <;> simp only [BlindCore.Form.weight] <;> decide

private def outputTarget (q : Query) (d : D) : BlindCore.Target D :=
  .inl (d, outputForm q)

def OutputHit (g : Table D) (q : Query) (d : D) (y : BitVec 256) : Prop :=
  (BlindCore.resolveTarget g (outputTarget q d)).Hit y

instance (g : Table D) (q : Query) (d : D) (y : BitVec 256) :
    Decidable (OutputHit g q d y) := by
  unfold OutputHit
  infer_instance

/-- Two distinct hidden sites appearing in the input frame. -/
def HiddenPair (seen : Record D) (inputs : List (D × Label)) : Prop :=
  ∃ a b, a ∈ inputs ∧ b ∈ inputs ∧ a.1 ≠ b.1 ∧ seen a.1 = none ∧ seen b.1 = none

private noncomputable def bindingProbe (wide : Bool) (seen : Record D) (inputs : List (D × Label))
    (d : D) (x : Label) : BlindCore.Test D := by
  classical
  exact if wide then BlindCore.labelTest d x
    else if h : HiddenPair seen inputs then
      .pair h.choose.1 h.choose_spec.choose.1 h.choose_spec.choose_spec.2.2.1
        h.choose.2 h.choose_spec.choose.2
    else BlindCore.labelTest d x

private theorem matching_probe (g : Table D) (seen : Record D) (f : Frame D) (wide : Bool)
    (d : D) (x : Label) (hd : seen d = none) (hx : (d, x) ∈ f.inputs) (matched : f.Matches g) :
    (bindingProbe wide seen f.inputs d x).Hit seen g := by
  classical
  have one : (BlindCore.labelTest d x).Hit seen g :=
    (BlindCore.labelTest_hit d x seen g).mpr ⟨by simp [hd], matched _ hx⟩
  unfold bindingProbe
  split
  · exact one
  · split
    · rename_i h
      obtain ⟨ha, hb, _, hs₁, hs₂⟩ := h.choose_spec.choose_spec
      exact ⟨hs₁, hs₂, matched _ ha, matched _ hb⟩
    · exact one

private theorem bindingProbe_weight_wide (seen : Record D) (inputs : List (D × Label))
    (d : D) (x : Requests.NodeC) :
    (bindingProbe true seen inputs d (.chain x)).weight = Rates.chainWeight := rfl

private theorem bindingProbe_weight_pair (seen : Record D) (inputs : List (D × Label))
    (d : D) (x : Label) (pair : HiddenPair seen inputs) :
    (bindingProbe false seen inputs d x).weight = Rates.pairWeight := by
  simp [bindingProbe, pair, BlindCore.Test.weight]

def BindingReady (q : Query) (seen : Record D) (f : Frame D) : Prop :=
  ∀ d x, inspect seen f.inputs = .guess d x →
    if wideOutput q then ∃ v, x = .chain v else HiddenPair seen f.inputs

theorem BindingReady.of_wide {q : Query} {seen : Record D} {f : Frame D}
    (wide : wideOutput q = true)
    (inputs : ∀ p ∈ f.inputs, ∃ v, p.2 = .chain v) : BindingReady q seen f := by
  intro d x guessed
  simpa only [wide, if_true] using inputs (d, x) (inspect_guess guessed).2

theorem BindingReady.of_symmetric {q : Query} {seen : Record D} {f : Frame D}
    (narrow : wideOutput q = false) {a b : D × Label}
    (ha : a ∈ f.inputs) (hb : b ∈ f.inputs) (distinct : a.1 ≠ b.1)
    (visible : ∀ p ∈ f.inputs, (seen p.1 = none ↔ seen a.1 = none) ∧
      (seen p.1 = none ↔ seen b.1 = none)) : BindingReady q seen f := by
  intro d x guessed
  obtain ⟨hidden, mem⟩ := inspect_guess guessed
  obtain ⟨left, right⟩ := visible (d, x) mem
  simpa only [narrow, Bool.false_eq_true, if_false] using
    (show HiddenPair seen f.inputs from ⟨a, b, ha, hb, distinct, left.mp hidden, right.mp hidden⟩)

/-- Only residual answers are cached here. Planted answers come from `g`. -/
structure State (D : Type) where
  seen : Record D
  cache : QueryCache HashSpec

def initial : State D := ⟨fun _ => none, ∅⟩

noncomputable def reference (decode : Query → Option (Frame D)) (g : Table D) (_hi : HighTable D)
    (residual : Hash) (q : Query) : BitVec 256 := by
  classical
  exact match decode q with
    | none => residual q
    | some f => if f.Matches g then g f.site else residual q

structure Coherent (decode : Query → Option (Frame D)) (g : Table D)
    (residual : Hash) (s : State D) : Prop where
  seen : Sound g s.seen
  cache : ∀ q y, s.cache q = some y → y = residual q
  separated : ∀ q y f, s.cache q = some y → decode q = some f →
    ¬ f.Matches g ∧ ¬ OutputHit g q f.site y

theorem initial_coherent (decode : Query → Option (Frame D)) (g : Table D) (residual : Hash) :
    Coherent decode g residual initial := by
  constructor <;> simp [initial, Sound]

variable [DecidableEq D]

def disclose (d : D) : OracleComp (Blind D) (BitVec 256) :=
  (Blind D).query (.inl (.inr (.inl d)))

def raw (q : Query) : OracleComp (Blind D) (BitVec 256) :=
  (Blind D).query (.inl (.inl (.inr q)))

def readResidual (q : Query) (target : Option D) (s : State D) :
    OracleComp (Blind D) (BitVec 256 × State D) := do
  let y ← match target with
    | none => raw q
    | some d => BlindCore.test q (outputTarget q d)
  return (y, {s with cache := s.cache.cacheQuery q y})

/-- Probe a hidden input claim, then check a fresh residual answer at the
    width used by the verifier. Both flags are private to the monitor. -/
noncomputable def request (decode : Query → Option (Frame D)) (_hi : HighTable D) (q : Query)
    (s : State D) : OracleComp (Blind D) (BitVec 256 × State D) :=
  match s.cache q with
  | some y => pure (y, s)
  | none =>
    match decode q with
    | none => readResidual q none s
    | some f =>
      match inspect s.seen f.inputs with
      | .known => do
        let y ← disclose f.site
        return (y, {s with seen := Function.update s.seen f.site (some y)})
      | .different => readResidual q (some f.site) s
      | .guess d x => do
        BlindCore.probe (bindingProbe (wideOutput q) s.seen f.inputs d x)
        readResidual q (some f.site) s

private theorem coherent_reveal {decode : Query → Option (Frame D)} {g : Table D}
    {residual : Hash} {s : State D} (h : Coherent decode g residual s) (d : D) :
    Coherent decode g residual {s with seen := Function.update s.seen d (some (g d))} := by
  refine ⟨?_, h.cache, h.separated⟩
  intro e x hx
  by_cases he : e = d
  · subst e
    simpa using hx.symm
  · exact h.seen e x (by simpa only [Function.update_of_ne he] using hx)

omit [DecidableEq D] in
private theorem coherent_store {decode : Query → Option (Frame D)} {g : Table D}
    {residual : Hash} {s : State D} (h : Coherent decode g residual s) (q : Query)
    (clear : ∀ f, decode q = some f → ¬ f.Matches g ∧ ¬ OutputHit g q f.site (residual q)) :
    Coherent decode g residual {s with cache := s.cache.cacheQuery q (residual q)} := by
  refine ⟨h.seen, ?_, ?_⟩
  · intro r y hr
    change s.cache.cacheQuery q (residual q) r = some y at hr
    by_cases e : r = q
    · subst r
      rw [QueryCache.cacheQuery_self, Option.some.injEq] at hr
      exact hr.symm
    · exact h.cache r y (by simpa only [QueryCache.cacheQuery_of_ne _ _ e] using hr)
  · intro r y f hr hf
    change s.cache.cacheQuery q (residual q) r = some y at hr
    by_cases e : r = q
    · subst r
      rw [QueryCache.cacheQuery_self, Option.some.injEq] at hr
      subst y
      exact clear f hf
    · exact h.separated r y f (by simpa only [QueryCache.cacheQuery_of_ne _ _ e] using hr) hf

private theorem readResidual_fixed (g : Table D) (residual : Hash) (q : Query)
    (target : Option D) (s : State D) (bad : Bool) :
    ((simulateQ (BlindCore.fixedMonitor g residual) (readResidual q target s)).run (s.seen, bad)) =
      pure ((residual q, {s with cache := s.cache.cacheQuery q (residual q)}), s.seen,
        bad || (target.map (fun d => decide (OutputHit g q d (residual q)))).getD false) := by
  cases target <;>
    simp only [readResidual, raw, BlindCore.test, simulateQ_bind, simulateQ_spec_query,
      simulateQ_pure, BlindCore.fixedMonitor, OutputHit, Option.map_none, Option.map_some,
      Option.getD_none, Option.getD_some, Bool.or_false] <;> rfl

/-- With clear flags, a raw step returns the same full answer as the planted oracle.
    A matching output label at an addressed site requires every input to have been seen. -/
theorem request_agrees (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (residual : Hash) (q : Query) (s : State D) (bad : Bool)
    (valid : Coherent decode g residual s)
    (out : (BitVec 256 × State D) × (Record D × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
      (request decode hi q s)).run (s.seen, bad))) (clear : out.2.2 = false) :
    bad = false ∧ out.1.1 = reference decode g hi residual q ∧
      out.2.1 = out.1.2.seen ∧ Coherent decode g residual out.1.2 ∧
      ∀ f, decode q = some f → OutputHit g q f.site out.1.1 →
        inspect s.seen f.inputs = .known := by
  classical
  have residualStep (target : Option D)
      (htarget : target = (decode q).map Frame.site)
      (noMatch : ∀ f, decode q = some f → ¬ f.Matches g)
      (b : Bool) (hb : b = false → bad = false)
      (hr : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
        (readResidual q target s)).run (s.seen, b))) :
      bad = false ∧ out.1.1 = reference decode g hi residual q ∧
        out.2.1 = out.1.2.seen ∧ Coherent decode g residual out.1.2 ∧
        ∀ f, decode q = some f → OutputHit g q f.site out.1.1 →
          inspect s.seen f.inputs = .known := by
    rw [readResidual_fixed, mem_support_pure_iff] at hr
    subst out
    have hb' := Bool.or_eq_false_iff.mp clear
    have separated (f : Frame D) (hf : decode q = some f) :
        ¬ f.Matches g ∧ ¬ OutputHit g q f.site (residual q) := by
      refine ⟨noMatch f hf, ?_⟩
      simpa only [htarget, hf, Option.map_some, Option.getD_some, decide_eq_false_iff_not] using hb'.2
    refine ⟨hb hb'.1, ?_, rfl, coherent_store valid q separated, ?_⟩
    · unfold reference
      cases hf : decode q with
      | none => rfl
      | some f => simp only [if_neg (noMatch f hf)]
    · intro f hf hit
      exact ((separated f hf).2 hit).elim
  cases hc : s.cache q with
  | some y =>
    simp only [request, hc, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run
    subst out
    refine ⟨clear, ?_, rfl, valid, ?_⟩
    · unfold reference
      cases hf : decode q with
      | none => exact valid.cache q y hc
      | some f =>
        simp only [if_neg (valid.separated q y f hc hf).1]
        exact valid.cache q y hc
    · intro f hf hit
      exact ((valid.separated q y f hc hf).2 hit).elim
  | none =>
    cases hf : decode q with
    | none =>
      simp only [request, hc, hf] at run
      simpa only [hf] using residualStep none (by rw [hf]; rfl) (by simp [hf]) bad id run
    | some f =>
      cases hs : inspect s.seen f.inputs with
      | known =>
        have hm : f.Matches g := fun p hp => (inspect_known valid.seen hs p hp).2
        simp only [request, hc, hf, hs, disclose, simulateQ_bind, simulateQ_spec_query,
          simulateQ_pure, BlindCore.fixedMonitor, BlindCore.records, StateT.run] at run
        subst out
        exact ⟨clear, by simp only [reference, hf, if_pos hm], rfl,
          coherent_reveal valid _, by intro f' he _; cases he; exact hs⟩
      | different =>
        simp only [request, hc, hf, hs] at run
        simpa only [hf] using residualStep (some f.site) (by rw [hf]; rfl)
          (by intro f' he; cases hf.symm.trans he; exact inspect_different valid.seen hs) bad id run
      | guess d x =>
        obtain ⟨hd, hin⟩ := inspect_guess hs
        let hit := (bindingProbe (wideOutput q) s.seen f.inputs d x).Hit s.seen g
        have ran : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
            (readResidual q (some f.site) s)).run (s.seen, bad || decide hit)) := by
          simp only [request, hc, hf, hs, BlindCore.probe, simulateQ_bind, simulateQ_spec_query,
            StateT.run_bind, BlindCore.fixedMonitor, BlindCore.records] at run
          simpa only [StateT.run, pure_bind] using run
        have eq := ran
        rw [readResidual_fixed, mem_support_pure_iff] at eq
        have hc' : (bad || decide hit) = false := by
          rw [eq] at clear
          exact (Bool.or_eq_false_iff.mp clear).1
        simpa only [hf] using residualStep (some f.site) (by rw [hf]; rfl)
          (by
            intro f' he hm
            cases hf.symm.trans he
            exact (of_decide_eq_false (Bool.or_eq_false_iff.mp hc').2)
              (matching_probe g s.seen f (wideOutput q) d x hd hin hm))
          _ (fun h => (Bool.or_eq_false_iff.mp h).1) ran

omit [DecidableEq D] in
private theorem billed_residual (g : Table D) (q : Query) (target : Option D) (s : State D) :
    BlindCore.billed g (readResidual q target s) =
      (fun y => ((y, {s with cache := s.cache.cacheQuery q y}),
        (target.map fun d => (outputTarget q d).weight).getD 0)) <$> ($ᵗ BitVec 256) := by
  cases target <;>
    simp only [readResidual, raw, BlindCore.test, BlindCore.billed, construct_query_bind, construct_pure,
      BlindCore.observe, map_eq_pure_bind, pure_bind, Option.map_none, Option.map_some,
      Option.getD_none, Option.getD_some, Nat.zero_add]
  rfl

theorem request_bill (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (q : Query) (s : State D) (out : (BitVec 256 × State D) × Nat)
    (ready : ∀ f, decode q = some f → BindingReady q s.seen f)
    (run : out ∈ support (BlindCore.billed g (request decode hi q s))) :
    out.2 ≤ if (decode q).isSome then Rates.rHiWeight else 0 := by
  cases hc : s.cache q with
  | some y =>
    simp only [request, hc, BlindCore.billed, construct_pure, mem_support_pure_iff] at run
    subst out
    exact Nat.zero_le _
  | none =>
    cases hf : decode q with
    | none =>
      simp only [request, hc, hf, billed_residual, Option.map_none, Option.getD_none, support_map] at run
      obtain ⟨_, _, rfl⟩ := run
      exact Nat.zero_le _
    | some f =>
      cases hs : inspect s.seen f.inputs with
      | known =>
        simp only [request, hc, hf, hs, disclose, BlindCore.billed, construct_query_bind, construct_pure,
          mem_support_pure_iff] at run
        subst out
        exact Nat.zero_le _
      | different =>
        simp only [request, hc, hf, hs, billed_residual, Option.map_some, Option.getD_some, support_map] at run
        obtain ⟨_, _, rfl⟩ := run
        simp only [outputTarget, BlindCore.Target.weight, Option.isSome_some, if_true]
        exact (Form.weight_le (outputForm q)).trans (by unfold Rates.rHiWeight; omega)
      | guess d x =>
        have hg (p : OracleComp (Blind D) (BitVec 256 × State D)) :
            BlindCore.billed g (BlindCore.probe (bindingProbe (wideOutput q) s.seen f.inputs d x) >>= fun _ => p) =
              (fun z => (z.1, z.2 + (bindingProbe (wideOutput q) s.seen f.inputs d x).weight)) <$>
                BlindCore.billed g p := rfl
        simp only [request, hc, hf, hs, hg, billed_residual, Option.map_some, Option.getD_some,
          Functor.map_map, support_map] at run
        obtain ⟨_, _, rfl⟩ := run
        have h := ready f hf d x hs
        cases hw : wideOutput q
        · simp only [hw, Bool.false_eq_true, if_false] at h
          simp only [outputTarget, BlindCore.Target.weight, Option.isSome_some, if_true,
            bindingProbe_weight_pair _ _ _ _ h]
          have hwf := Form.weight_le (outputForm q)
          unfold Rates.rHiWeight
          omega
        · simp only [hw, if_true] at h
          obtain ⟨v, rfl⟩ := h
          have w1 : (bindingProbe true s.seen f.inputs d (.chain v)).weight = Rates.chainWeight := rfl
          have w2 : (outputTarget q f.site).weight = Rates.chainWeight := by
            unfold outputTarget
            rw [outputForm_wide hw]
            rfl
          have h2c : 2 * Rates.chainWeight = Rates.merkleWeight := by decide
          simp only [Option.isSome_some, if_true]
          rw [w2, w1]
          unfold Rates.rHiWeight
          omega

theorem request_risk_rHi (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (q : Query) (s : State D) (out : (BitVec 256 × State D) × Nat)
    (tag_zero : (decode q).isSome → Requests.tagOf q = 0)
    (ready : ∀ f, decode q = some f → BindingReady q s.seen f)
    (run : out ∈ support (BlindCore.billed g (request decode hi q s))) :
    BlindCore.invoice out ≤ if Requests.tagOf q = 0 then Rates.rHi else 0 := by
  have bill := request_bill decode g hi q s out ready run
  cases h : decode q with
  | none =>
    simp only [h, Option.isSome_none, Bool.false_eq_true, if_false, Nat.le_zero] at bill
    rw [BlindCore.invoice, bill, Nat.cast_zero, zero_mul]
    exact zero_le
  | some f =>
    rw [if_pos (tag_zero (by simp [h]))]
    simp only [h, Option.isSome_some, if_true] at bill
    unfold BlindCore.invoice Rates.rHi
    exact mul_le_mul' (by exact_mod_cast bill) le_rfl

theorem request_risk (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (q : Query) (s : State D) (out : (BitVec 256 × State D) × Nat)
    (tag_zero : (decode q).isSome → Requests.tagOf q = 0)
    (ready : ∀ f, decode q = some f → BindingReady q s.seen f)
    (run : out ∈ support (BlindCore.billed g (request decode hi q s))) :
    BlindCore.invoice out ≤
      if Requests.tagOf q = 0 then Rates.rHi + Rates.pairRisk else 0 := by
  refine (request_risk_rHi decode g hi q s out tag_zero ready run).trans ?_
  split_ifs
  · exact le_self_add
  · exact le_rfl

/-- Abstract disclosure invariant. Only an explicit reveal or a query with
    all its input labels already known can extend the visible record. -/
def Within (allowed : D → Prop) (s : State D) : Prop :=
  ∀ d, s.seen d ≠ none → allowed d

omit [DecidableEq D] in
theorem inspect_seen {seen : Record D} {xs : List (D × Label)}
    (h : inspect seen xs = .known) : ∀ p ∈ xs, Visible seen p :=
  fun p hp => (inspect_known (g := fun d => (seen d).getD 0)
    (fun d x hx => by simp [hx]) h p hp).1

omit [DecidableEq D] in
private theorem residual_within (allowed : D → Prop) (q : Query) (target : Option D)
    (s : State D) (h : Within allowed s) (out : BitVec 256 × State D)
    (run : out ∈ support (readResidual q target s)) : Within allowed out.2 := by
  cases target <;>
    simp only [readResidual, mem_support_bind_iff, mem_support_pure_iff] at run <;>
    obtain ⟨_, _, rfl⟩ := run <;> exact h

theorem request_within_from_seen (decode : Query → Option (Frame D)) (hi : HighTable D) (q : Query)
    (s : State D) (allowed : D → Prop) (h : Within allowed s)
    (closed : ∀ f, decode q = some f → (∀ p ∈ f.inputs, Visible s.seen p) → allowed f.site)
    (out : BitVec 256 × State D) (run : out ∈ support (request decode hi q s)) : Within allowed out.2 := by
  cases hc : s.cache q with
  | some y =>
    simp only [request, hc, mem_support_pure_iff] at run
    subst out
    exact h
  | none =>
    cases hf : decode q with
    | none => exact residual_within allowed q none s h out (by simpa only [request, hc, hf] using run)
    | some f =>
      cases hs : inspect s.seen f.inputs with
      | known =>
        have label := closed f hf (inspect_seen hs)
        simp only [request, hc, hf, hs, mem_support_bind_iff, mem_support_pure_iff] at run
        obtain ⟨y, _, rfl⟩ := run
        intro d hd
        by_cases he : d = f.site
        · exact he ▸ label
        · exact h d (by simpa only [Function.update_of_ne he] using hd)
      | different =>
        exact residual_within allowed q (some f.site) s h out (by simpa only [request, hc, hf, hs] using run)
      | guess d x =>
        simp only [request, hc, hf, hs, mem_support_bind_iff] at run
        obtain ⟨_, _, run⟩ := run
        exact residual_within allowed q (some f.site) s h out run

theorem request_within (decode : Query → Option (Frame D)) (hi : HighTable D) (q : Query)
    (s : State D) (allowed : D → Prop) (h : Within allowed s)
    (closed : ∀ f, decode q = some f → (∀ p ∈ f.inputs, allowed p.1) → allowed f.site)
    (out : BitVec 256 × State D) (run : out ∈ support (request decode hi q s)) : Within allowed out.2 :=
  request_within_from_seen decode hi q s allowed h
    (fun f hf inputs => closed f hf fun p hp => h p.1 (by obtain ⟨x, hx, _⟩ := inputs p hp; rw [hx]; simp)) out run

/-- A residual response cannot be a second preimage of a planted response at
    the decoded site on a run whose binding flag is clear. -/
theorem request_no_collision (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (residual : Hash) (q canonical : Query) (s : State D) (bad : Bool)
    (valid : Coherent decode g residual s) (f : Frame D)
    (frame : decode q = some f) (unique : f.Matches g → q = canonical)
    (out : (BitVec 256 × State D) × (Record D × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
      (request decode hi q s)).run (s.seen, bad))) (clear : out.2.2 = false)
    (hit : OutputHit g q f.site (reference decode g hi residual q)) :
    q = canonical ∧ ∀ p ∈ f.inputs, Visible s.seen p := by
  obtain ⟨_, value, _, _, exposed⟩ := request_agrees decode g hi residual q s bad valid out run clear
  rw [← value] at hit
  have seen := inspect_known valid.seen (exposed f frame hit)
  exact ⟨unique (fun p hp => (seen p hp).2), fun p hp => (seen p hp).1⟩

/-- Compile a public computation by disclosing planted labels selectively and
    memoizing residual answers. The program itself sees only ordinary replies. -/
noncomputable def compile {α : Type} (decode : Query → Option (Frame D)) (hi : HighTable D)
    (p : OracleComp World α) : State D → OracleComp (Blind D) (α × State D) :=
  OracleComp.construct (fun x s => pure (x, s)) (fun q _ rec s =>
    match q with
    | .inl n => do
      let y ← (Blind D).query (.inl (.inl (.inl n)))
      rec y s
    | .inr q => do
      let (y, s') ← request decode hi q s
      rec y s') p

private theorem request_fixed (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (residual : Hash) (q : Query) (s : State D) (bad : Bool) :
    ∃ out, ((simulateQ (BlindCore.fixedMonitor g residual) (request decode hi q s)).run
      (s.seen, bad)) = pure out := by
  cases hc : s.cache q with
  | some y => exact ⟨((y, s), s.seen, bad), by simp only [request, hc, simulateQ_pure, StateT.run_pure]⟩
  | none =>
    cases hf : decode q with
    | none => exact ⟨_, by rw [request, hc, hf, readResidual_fixed]⟩
    | some f =>
      cases hs : inspect s.seen f.inputs with
      | known => exact ⟨_, by
          simp only [request, hc, hf, hs, disclose, simulateQ_bind, simulateQ_spec_query,
            simulateQ_pure, BlindCore.fixedMonitor, BlindCore.records]; rfl⟩
      | different => exact ⟨_, by simp only [request, hc, hf, hs, readResidual_fixed]; rfl⟩
      | guess d x =>
        let flag := bad || decide ((bindingProbe (wideOutput q) s.seen f.inputs d x).Hit s.seen g)
        refine ⟨((residual q, {s with cache := s.cache.cacheQuery q (residual q)}), s.seen,
          flag || decide (OutputHit g q f.site (residual q))), ?_⟩
        simp only [request, hc, hf, hs, BlindCore.probe, simulateQ_bind, simulateQ_spec_query,
          BlindCore.fixedMonitor, BlindCore.records, StateT.run]
        exact readResidual_fixed g residual q (some f.site) s flag

private theorem sticky {α : Type} (g : Table D) (residual : Hash)
    (p : OracleComp (Blind D) α) (s : Record D) (z : α × (Record D × Bool))
    (run : z ∈ support ((simulateQ (BlindCore.fixedMonitor g residual) p).run (s, true))) :
    z.2.2 = true := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure y =>
    have he : z = (y, s, true) := by simpa only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] using run
    rw [he]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨y, s', b'⟩, step, rest⟩ := run
    have hb : b' = true := by
      cases q with
      | inr request =>
        rcases request with ⟨r, t⟩
        simpa [BlindCore.fixedMonitor, StateT.run] using congrArg (fun z => z.2.2)
          ((mem_support_pure_iff _ _).mp step)
      | inl action =>
        cases action with
        | inr access =>
          cases access <;> simpa [BlindCore.fixedMonitor, BlindCore.records, StateT.run] using
            congrArg (fun z => z.2.2) ((mem_support_pure_iff _ _).mp step)
        | inl w =>
          cases w with
          | inr r => exact congrArg (fun z => z.2.2) ((mem_support_pure_iff _ _).mp step)
          | inl n =>
            change (y, s', b') ∈ support ((fun v => (v, s, true)) <$> query (spec := unifSpec) n) at step
            rw [support_map] at step
            obtain ⟨v, _, he⟩ := step
            exact (congrArg (fun z => z.2.2) he).symm
    subst b'
    exact ih y s' rest

/-- On fixed planted and residual tables, a public computation either agrees
    with its blind interpretation or trips a silent binding flag. -/
theorem public_transfer {α : Type} (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (residual : Hash) (p : OracleComp World α) (event : α → Prop)
    (s : State D) (valid : Coherent decode g residual s) :
    Pr[event | simulateQ (SecTransfer.fixed (reference decode g hi residual)) p] ≤
      Pr[fun z => event z.1.1 ∨ z.2.2 = true |
        (simulateQ (BlindCore.fixedMonitor g residual) (compile decode hi p s)).run (s.seen, false)] := by
  classical
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp [compile]
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    cases q with
    | inl n =>
      simp only [compile, construct_query_bind, SecTransfer.fixed, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, BlindCore.fixedMonitor, BlindCore.records, BlindCore.observe]
      change Pr[event | query (spec := unifSpec) n >>= fun x =>
        simulateQ (SecTransfer.fixed (reference decode g hi residual)) (k x)] ≤
        Pr[fun z => event z.1.1 ∨ z.2.2 = true |
          ((fun x => (x, s.seen, false)) <$> query (spec := unifSpec) n) >>= fun z =>
            (simulateQ (BlindCore.fixedMonitor g residual) (compile decode hi (k z.1) s)).run z.2]
      rw [bind_map_left, probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
      exact expectedValue_mono _ (fun x => ih x s valid)
    | inr q =>
      obtain ⟨out, step⟩ := request_fixed decode g hi residual q s false
      simp only [compile, construct_query_bind, SecTransfer.fixed, pure_bind, simulateQ_bind, StateT.run_bind]
      rw [step, pure_bind]
      cases hb : out.2.2 with
      | false =>
        have hit : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
            (request decode hi q s)).run (s.seen, false)) := by rw [step]; simp
        obtain ⟨_, hy, hh, hv, _⟩ := request_agrees decode g hi residual q s false valid out hit hb
        have hs : out.2 = (out.1.2.seen, false) := Prod.ext hh hb
        rw [← hy, hs]
        exact ih out.1.1 out.1.2 hv
      | true =>
        apply probEvent_le_one.trans
        have hs : out.2 = (out.2.1, true) := Prod.ext rfl hb
        rw [hs]
        have he : Pr[fun _ => True | (simulateQ (BlindCore.fixedMonitor g residual)
            (compile decode hi (k out.1.1) out.1.2)).run (out.2.1, true)] = 1 := by simp
        rw [← he]
        exact probEvent_mono (fun z hz _ => Or.inr (sticky g residual _ _ z hz))

section Planting

abbrev Cache := QueryCache HashSpec

/-- Each address's canonical wire is computed from the values already planted
    at its dependencies. -/
abbrev Plan := List (Cache → Query)

def Fresh : Plan → Cache → Prop
  | [], _ => True
  | next :: rest, c =>
    let q := next c
    c q = none ∧ ∀ y, Fresh rest (c.cacheQuery q y)

def readPlan : Plan → Cache → OracleComp World Cache
  | [], c => pure c
  | next :: rest, c => do
    let q := next c
    let y ← World.query (.inr q)
    readPlan rest (c.cacheQuery q y)

def drawPlan : Plan → Cache → ProbComp Cache
  | [], c => pure c
  | next :: rest, c => do
    let q := next c
    let y ← $ᵗ BitVec 256
    drawPlan rest (c.cacheQuery q y)

/-- An ordered plan with disjoint sites can be evaluated by independent draws
    and leaves the same initialized cache for every subsequent public program. -/
theorem readPlan_couples {α : Type} (plan : Plan) (c : Cache) (fresh : Fresh plan c)
    (rest : Cache → OracleComp World α) :
    (simulateQ SecTransfer.shared (readPlan plan c >>= rest)).run' c =
      (drawPlan plan c >>= fun cache => (simulateQ SecTransfer.shared (rest cache)).run' cache) := by
  induction plan generalizing c with
  | nil => simp only [readPlan, drawPlan, pure_bind]
  | cons next plan ih =>
    obtain ⟨unused, follow⟩ := fresh
    simp only [readPlan, drawPlan, bind_assoc]
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    change ((HashSpec.randomOracle (next c)).run c >>= fun z =>
      (simulateQ SecTransfer.shared (readPlan plan (c.cacheQuery (next c) z.1) >>= rest)).run' z.2) = _
    rw [randomOracle.run_eq, unused]
    simp only [bind_assoc, pure_bind]
    apply bind_congr
    intro y
    exact ih _ (follow y)

end Planting

section PublicFrames

open Requests Spec Digits BgsCode SecCodec

abbrev Address := BitVec 128

def address (header tree : BitVec 64) : Address := tree ++ header

def guardAt (ri ow lf step : Nat) (tree : BitVec 64) : Address :=
  if step = 0 then address (w0PrfBgs ri ow lf) tree
  else address (w0BgsGuard ri ow lf (step - 1)) tree

def ownerAt (ri ow d idx : Nat) (tree : BitVec 64) : Address :=
  if d = rowDepth ri then address (w0BgsLeaf ri ow idx) tree
  else address (w0BgsMerge ri ow d idx) tree

def edgeAt (ri ow d idx step : Nat) (tree : BitVec 64) : Address :=
  if step = 0 then ownerAt ri ow (d + 1) idx tree
  else address (w0BgsEdge ri ow d idx (step - 1)) tree

def topAt (lvl idx : Nat) (tree : BitVec 64) : Address :=
  if lvl = 5 then ownerAt 0 idx 0 0 tree
  else address (w0BgsTopMerge (if lvl = 4 then 5 else lvl) idx) tree

def chainAt (l lf c step : Nat) (tree : BitVec 64) : Address :=
  if step = 0 then address (w0PrfWots l lf c) tree
  else address (w0WotsStep l lf c (step - 1)) tree

/-- Pure power-of-2 XMSS site addressing (`ht = 0` is 8B-header `WOTS_COMPRESS`). -/
def xmssAt (l ht idx : Nat) (tree : BitVec 64) : Address :=
  if ht = 0 then address (w0WotsCompress l idx tree) tree
  else address (w0XmssNode l ht idx) tree

private def word (q : Query) (i : Nat) : BitVec 64 := q.2.extractLsb' (64 * i) 64

private def slot (q : Query) (start width : Nat) : Nat :=
  (word0Of q).toNat / 2 ^ start % 2 ^ width

/-- Tree address for a query: packed in bits `24..63` of `word0` for 8B-header `WOTS_COMPRESS`
    (`tag = 0, kind = 7`), and in `word 1` for all 1-block queries. -/
def queryTree (q : Query) : BitVec 64 :=
  if tagOf q = 0 ∧ kindOf q = 7 then BitVec.ofNat 64 (slot q 24 40)
  else word q 1

private def readNodeM (q : Query) (i : Nat) : NodeM :=
  let lo := word q (2 + 2 * i)
  let hiw := word q (3 + 2 * i)
  (lo, hiw.extractLsb' 0 58, ⟨(hiw.toNat / 2 ^ 58) % 35, Nat.mod_lt _ (by decide)⟩)

private def readNodeC1 (q : Query) (i : Nat) : NodeC :=
  let lo := word q (2 + 2 * i)
  let hiw := word q (3 + 2 * i)
  let qw := word q (6 + i)
  (lo, hiw.extractLsb' 0 59, ⟨qw.toNat % 35, Nat.mod_lt _ (by decide)⟩)

private def readNodeC6 (q : Query) (i : Nat) : NodeC :=
  let lo := word q (1 + 2 * i)
  let hiw := word q (2 + 2 * i)
  let qMod32 := hiw.toNat / 2 ^ 59
  let qDiv32 := ((word q 47).toNat / 2 ^ i) % 2
  (lo, hiw.extractLsb' 0 59, ⟨(qMod32 + 32 * qDiv32) % 35, Nat.mod_lt _ (by decide)⟩)

private inductive Format where
  | merkle
  | chainWords
  | chainRight
  | chainBlock6

private def Format.Payload : Format → Type
  | .merkle => NodeM
  | .chainWords | .chainRight | .chainBlock6 => NodeC

private def Format.read (format : Format) (q : Query) (i : Nat) : format.Payload :=
  match format with
  | .merkle => readNodeM q i
  | .chainWords => readNodeC1 q i
  | .chainRight => readNodeC1 q (i + 1)
  | .chainBlock6 => readNodeC6 q i

private def Format.label (format : Format) : format.Payload → Label :=
  match format with
  | .merkle => fun n => .merkle n
  | .chainWords | .chainRight | .chainBlock6 => fun n => .chain n

private theorem Format.same {format : Format} (x y : format.Payload) (v : BitVec 256)
    (hx : (format.label x).Matches v) (hy : (format.label y).Matches v) : x = y := by
  cases format with
  | merkle => exact hx.symm.trans hy
  | chainWords | chainRight | chainBlock6 => exact hx.symm.trans hy

/-- The address determines the payload format and the sites of its input labels. -/
private structure Layout where
  arity : Nat
  format : Format
  parent : Fin arity → Address
  serialize : (Fin arity → format.Payload) → Query

/-- Valid pure power-of-2 XMSS merge coordinates (`height ∈ 1..htH l`, `2*parent + 1 < 2^(htH l - (height - 1))`). -/
def ValidXmssMerge (layer height parent : Nat) : Prop :=
  if h : layer < 4 then
    0 < height ∧ height ≤ htH ⟨layer, h⟩ ∧
      2 * parent + 1 < 2 ^ (htH ⟨layer, h⟩ - (height - 1))
  else False

instance (layer height parent : Nat) : Decidable (ValidXmssMerge layer height parent) := by
  unfold ValidXmssMerge
  split <;> infer_instance

private def layoutAt (tag kind : Nat) (field : Nat → Nat → Nat) (tree : BitVec 64) : Option Layout :=
  if tag ≠ 0 then none
  else
    let a := field 8 4
    let ow := field 12 8
    let lf := field 12 12
    let b := field 20 4
    let d := field 20 3
    let idx := field 23 5
    match kind with
    | 1 =>
      let st := field 24 5
      some ⟨1, .chainWords, fun _ => guardAt a ow b st tree, fun xs => reqBgsGuard a ow b st tree (xs 0)⟩
    | 2 =>
      if a = 5 then
        some ⟨2, .chainWords,
          fun i => if i.val = 0 then guardAt 5 ow b (rowCap 5 4) tree
                   else ownerAt 6 ((ow % 16) * 16 + b) 0 0 tree,
          fun xs => reqBgsLeaf 5 ow b tree (xs 0) (xs 1)⟩
      else if a = 11 then
        some ⟨1, .chainWords, fun _ => guardAt 11 ow b (rowCap 11 3) tree,
          fun xs => reqBgsLeaf 11 ow b tree (xs 0) zeroNodeC⟩
      else if a < 11 then
        some ⟨1, .chainRight, fun _ => ownerAt (a + 1) ((ow % 16) * 16 + b) 0 0 tree,
          fun xs => reqBgsLeaf a ow b tree zeroNodeC (xs 0)⟩
      else none
    | 3 =>
      let st := field 28 5
      some ⟨1, .chainWords, fun _ => edgeAt a ow d idx st tree, fun xs => reqBgsEdge a ow d idx st tree (xs 0)⟩
    | 4 =>
      if d < rowDepth a then
        let p := field 23 4
        let cd := rowCap a d
        some ⟨2, .chainWords, fun i => edgeAt a ow d (2 * p + i.val) cd tree,
          fun xs => reqBgsMerge a ow d p tree (xs 0) (xs 1)⟩
      else none
    | 5 =>
      let p := field 12 6
      if a = 5 ∧ p < 16 then
        some ⟨2, .chainWords, fun i => topAt 5 (2 * p + i.val) tree,
          fun xs => reqBgsTopMerge5 p tree (xs 0) (xs 1)⟩
      else if a < 4 ∧ p < 2 ^ a then
        some ⟨2, .merkle, fun i => topAt (a + 1) (2 * p + i.val) tree,
          fun xs => reqBgsTopMerge a p tree (xs 0) (xs 1)⟩
      else none
    | 6 =>
      let c := field 24 8
      let st := field 32 8
      some ⟨1, .chainWords, fun _ => chainAt a lf c st tree, fun xs => reqWotsStep a lf c st tree (xs 0)⟩
    | 7 =>
      if hl : a < 4 then
        let l : Fin 4 := ⟨a, hl⟩
        some ⟨htL l, .chainBlock6, fun i => chainAt a lf i.val (htW l - 1) tree,
          reqWotsCompress (htL l) (htL_le_23 l) a lf tree⟩
      else none
    | 8 =>
      let ht := field 12 4
      let p := field 16 12
      if ValidXmssMerge a ht p then
        some ⟨2, .merkle, fun i => xmssAt a (ht - 1) (2 * p + i.val) tree,
          fun xs => reqXmssNode a ht p tree (xs 0) (xs 1)⟩
      else none
    | _ => none

private def publicLayout (q : Query) : Option Layout :=
  layoutAt (tagOf q) (kindOf q) (slot q) (queryTree q)

private def Layout.frame (lay : Layout) (q : Query) : Frame Address :=
  ⟨address (word0Of q) (queryTree q), (List.finRange lay.arity).map fun i =>
    (lay.parent i, lay.format.label (lay.format.read q i.val))⟩

/-- Validate the wire encoding before interpreting its payload as label claims. -/
noncomputable def decodeFrame (q : Query) : Option (Frame Address) :=
  match publicLayout q with
  | none => none
  | some lay =>
    if q = lay.serialize (fun i => lay.format.read q i.val) then some (lay.frame q) else none

theorem decodeFrame_nonpublic {q : Query} (h : tagOf q ≠ 0) : decodeFrame q = none := by
  simp only [decodeFrame, publicLayout, layoutAt, if_pos h]

private theorem decodeFrame_some {q : Query} {frame : Frame Address}
    (read : decodeFrame q = some frame) :
    ∃ lay, publicLayout q = some lay ∧
      q = lay.serialize (fun i => lay.format.read q i.val) ∧ frame = lay.frame q := by
  unfold decodeFrame at read
  split at read
  · cases read
  · rename_i lay hl
    split at read
    · rename_i h
      exact ⟨lay, hl, h, (Option.some.inj read).symm⟩
    · cases read

theorem decodeFrame_wide_ready {q : Query} {f : Frame Address} (seen : Record Address)
    (decoded : decodeFrame q = some f) (wide : wideOutput q = true) :
    BindingReady q seen f := by
  obtain ⟨lay, read, _, rfl⟩ := decodeFrame_some decoded
  have fmt : lay.format ≠ .merkle := by
    unfold publicLayout layoutAt at read
    split at read
    · cases read
    · dsimp only at read
      split at read
      all_goals try split at read
      all_goals try split at read
      all_goals try split at read
      all_goals
        first
        | contradiction
        | cases read
          intro eq
          cases eq
          done
        | have kind : kindOf q = 5 := by assumption
          simp [wideOutput, kind] at wide
        | have kind : kindOf q = 8 := by assumption
          simp [wideOutput, kind] at wide
  apply BindingReady.of_wide wide
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  cases h : lay.format with
  | merkle => exact (fmt h).elim
  | chainWords => simp [Format.label]
  | chainRight => simp [Format.label]
  | chainBlock6 => simp [Format.label]

private theorem address_injective {a b a' b' : BitVec 64} (eq : address a b = address a' b') :
    a = a' ∧ b = b' := by
  have ha := congrArg (fun x : Address => x.extractLsb' 0 64) eq
  have hb := congrArg (fun x : Address => x.extractLsb' 64 64) eq
  simp only [address, BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 64 ≤ 64),
    BitVec.extractLsb'_eq_self] at ha
  simp only [address, BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 64),
    Nat.sub_self, BitVec.extractLsb'_eq_self] at hb
  exact ⟨ha, hb⟩

theorem top_children_distinct (lvl p : Nat) (tree : BitVec 64) :
    topAt (lvl + 1) (2 * p) tree ≠ topAt (lvl + 1) (2 * p + 1) tree := by
  intro eq
  by_cases bottom : lvl + 1 = 5
  · simp only [topAt, bottom, if_true] at eq
    change address (w0BgsMerge 0 (2 * p) 0 0) tree =
      address (w0BgsMerge 0 (2 * p + 1) 0 0) tree at eq
    have h := congrArg BitVec.toNat (address_injective eq).1
    simp only [w0BgsMerge, BitVec.toNat_ofNat] at h
    omega
  · simp only [topAt, if_neg bottom] at eq
    have h := congrArg BitVec.toNat (address_injective eq).1
    generalize (if lvl + 1 = 4 then 5 else lvl + 1) = wlvl at h
    simp only [w0BgsTopMerge, BitVec.toNat_ofNat] at h
    omega

theorem xmss_children_distinct (l ht p : Nat) (tree : BitVec 64) :
    xmssAt l ht (2 * p) tree ≠ xmssAt l ht (2 * p + 1) tree := by
  intro eq
  by_cases leaf : ht = 0
  · simp only [xmssAt, leaf, if_true] at eq
    have h := congrArg BitVec.toNat (address_injective eq).1
    simp only [w0WotsCompress, BitVec.toNat_ofNat] at h
    have h1 : 28 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (2 * p % 4096) + 2 ^ 24 * (tree.toNat % 2 ^ 40) < 2 ^ 64 := by omega
    have h2 : 28 + 2 ^ 8 * (l % 16) + 2 ^ 12 * ((2 * p + 1) % 4096) + 2 ^ 24 * (tree.toNat % 2 ^ 40) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
    omega
  · simp only [xmssAt, if_neg leaf] at eq
    have h := congrArg BitVec.toNat (address_injective eq).1
    simp only [w0XmssNode, BitVec.toNat_ofNat] at h
    omega

theorem chain_first_two_distinct (l lf step : Nat) (tree : BitVec 64) :
    chainAt l lf 0 step tree ≠ chainAt l lf 1 step tree := by
  intro eq
  by_cases first : step = 0
  · simp only [chainAt, if_pos first] at eq
    have h := congrArg BitVec.toNat (address_injective eq).1
    simp only [w0PrfWots, BitVec.toNat_ofNat] at h
    omega
  · simp only [chainAt, if_neg first] at eq
    have h := congrArg BitVec.toNat (address_injective eq).1
    simp only [w0WotsStep, BitVec.toNat_ofNat] at h
    omega

theorem decodeFrame_unique (g : Table Address) (q r : Query) (f f' : Frame Address)
    (hq : decodeFrame q = some f) (hr : decodeFrame r = some f')
    (same : f.site = f'.site) (left : f.Matches g) (right : f'.Matches g) : q = r := by
  obtain ⟨ql, layoutQ, serializeQ, rfl⟩ := decodeFrame_some hq
  obtain ⟨rl, layoutR, serializeR, rfl⟩ := decodeFrame_some hr
  obtain ⟨header, tree⟩ := address_injective same
  have field : slot q = slot r := by
    funext start width
    rw [slot, slot, header]
  simp only [publicLayout, tagOf, kindOf, field, header, tree] at layoutQ layoutR
  have layoutEq := Option.some.inj (layoutQ.symm.trans layoutR)
  subst rl
  calc
    q = _ := serializeQ
    _ = _ := by
      apply congrArg ql.serialize
      funext i
      exact ql.format.same _ _ (g (ql.parent i))
        (left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
        (right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    _ = r := serializeR.symm

/-! ### Round-trip decoding theorems for every canonical `F5_2871` public query -/

private theorem header_nat (n : Nat) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem word_qBlock1 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (j : Fin 8) :
    word (qBlock1 w0 w1 w2 w3 w4 w5 w6 w7) j.val = ![w0, w1, w2, w3, w4, w5, w6, w7] j :=
  firstBlockWord_qBlock1 w0 w1 w2 w3 w4 w5 w6 w7 j

private theorem queryTree_block1 {q : Query} (hk : kindOf q ≠ 7) :
    queryTree q = word q 1 := by
  unfold queryTree
  simp [hk]

private theorem readNodeM_left (h t : BitVec 64) (x y : NodeM) :
    Format.read .merkle (qBlock1 h t (packNodeM x).1 (packNodeM x).2
      (packNodeM y).1 (packNodeM y).2 0#64 0#64) 0 = x := by
  let q := qBlock1 h t (packNodeM x).1 (packNodeM x).2 (packNodeM y).1 (packNodeM y).2 0#64 0#64
  have hw2 : word q 2 = (packNodeM x).1 := word_qBlock1 _ _ _ _ _ _ _ _ ⟨2, by decide⟩
  have hw3 : word q 3 = (packNodeM x).2 := word_qBlock1 _ _ _ _ _ _ _ _ ⟨3, by decide⟩
  have hp := packNodeM_snd_toNat x
  rcases x with ⟨x0, x1, xq⟩
  dsimp only at hp
  have hx1 : x1.toNat < 2 ^ 58 := x1.isLt
  have hxq : xq.val < 35 := xq.isLt
  refine Prod.ext hw2 (Prod.ext ?_ (Fin.ext ?_))
  · change (word q 3).extractLsb' 0 58 = x1
    rw [hw3]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hp]
    omega
  · change ((word q 3).toNat / 2 ^ 58) % 35 = xq.val
    rw [hw3, hp]
    omega

private theorem readNodeM_right (h t : BitVec 64) (x y : NodeM) :
    Format.read .merkle (qBlock1 h t (packNodeM x).1 (packNodeM x).2
      (packNodeM y).1 (packNodeM y).2 0#64 0#64) 1 = y := by
  let q := qBlock1 h t (packNodeM x).1 (packNodeM x).2 (packNodeM y).1 (packNodeM y).2 0#64 0#64
  have hw4 : word q 4 = (packNodeM y).1 := word_qBlock1 _ _ _ _ _ _ _ _ ⟨4, by decide⟩
  have hw5 : word q 5 = (packNodeM y).2 := word_qBlock1 _ _ _ _ _ _ _ _ ⟨5, by decide⟩
  have hp := packNodeM_snd_toNat y
  rcases y with ⟨y0, y1, yq⟩
  dsimp only at hp
  have hy1 : y1.toNat < 2 ^ 58 := y1.isLt
  have hyq : yq.val < 35 := yq.isLt
  refine Prod.ext hw4 (Prod.ext ?_ (Fin.ext ?_))
  · change (word q 5).extractLsb' 0 58 = y1
    rw [hw5]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hp]
    omega
  · change ((word q 5).toNat / 2 ^ 58) % 35 = yq.val
    rw [hw5, hp]
    omega

private theorem readNodeC1_left (h t : BitVec 64) (x y : NodeC) :
    Format.read .chainWords (qBlock1 h t (nodeCTo128 x).1 (nodeCTo128 x).2
      (nodeCTo128 y).1 (nodeCTo128 y).2 (quint64 x.2.2) (quint64 y.2.2)) 0 = x := by
  let q := qBlock1 h t (nodeCTo128 x).1 (nodeCTo128 x).2
    (nodeCTo128 y).1 (nodeCTo128 y).2 (quint64 x.2.2) (quint64 y.2.2)
  have hw2 : word q 2 = (nodeCTo128 x).1 := word_qBlock1 _ _ _ _ _ _ _ _ ⟨2, by decide⟩
  have hw3 : word q 3 = (nodeCTo128 x).2 := word_qBlock1 _ _ _ _ _ _ _ _ ⟨3, by decide⟩
  have hw6 : word q 6 = quint64 x.2.2 := word_qBlock1 _ _ _ _ _ _ _ _ ⟨6, by decide⟩
  rcases x with ⟨x0, x1, xq⟩
  refine Prod.ext hw2 (Prod.ext ?_ (Fin.ext ?_))
  · change (word q 3).extractLsb' 0 59 = x1
    rw [hw3]
    apply BitVec.eq_of_toNat_eq
    simp only [nodeCTo128, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.zeroExtend,
      BitVec.toNat_setWidth]
    have hx1 := x1.isLt
    rw [Nat.mod_eq_of_lt (lt_trans hx1 (by decide : 2 ^ 59 < 2 ^ 64)), Nat.mod_eq_of_lt hx1]
  · change (word q 6).toNat % 35 = xq.val
    rw [hw6, quint64_toNat]
    exact Nat.mod_eq_of_lt xq.isLt

private theorem readNodeC1_right (h t : BitVec 64) (x y : NodeC) :
    Format.read .chainWords (qBlock1 h t (nodeCTo128 x).1 (nodeCTo128 x).2
      (nodeCTo128 y).1 (nodeCTo128 y).2 (quint64 x.2.2) (quint64 y.2.2)) 1 = y := by
  let q := qBlock1 h t (nodeCTo128 x).1 (nodeCTo128 x).2
    (nodeCTo128 y).1 (nodeCTo128 y).2 (quint64 x.2.2) (quint64 y.2.2)
  have hw4 : word q 4 = (nodeCTo128 y).1 := word_qBlock1 _ _ _ _ _ _ _ _ ⟨4, by decide⟩
  have hw5 : word q 5 = (nodeCTo128 y).2 := word_qBlock1 _ _ _ _ _ _ _ _ ⟨5, by decide⟩
  have hw7 : word q 7 = quint64 y.2.2 := word_qBlock1 _ _ _ _ _ _ _ _ ⟨7, by decide⟩
  rcases y with ⟨y0, y1, yq⟩
  refine Prod.ext hw4 (Prod.ext ?_ (Fin.ext ?_))
  · change (word q 5).extractLsb' 0 59 = y1
    rw [hw5]
    apply BitVec.eq_of_toNat_eq
    simp only [nodeCTo128, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.zeroExtend,
      BitVec.toNat_setWidth]
    have hy1 := y1.isLt
    rw [Nat.mod_eq_of_lt (lt_trans hy1 (by decide : 2 ^ 59 < 2 ^ 64)), Nat.mod_eq_of_lt hy1]
  · change (word q 7).toNat % 35 = yq.val
    rw [hw7, quint64_toNat]
    exact Nat.mod_eq_of_lt yq.isLt

private theorem wotsSlotWords_snd_toNat (n : NodeC) :
    (wotsSlotWords n).2.toNat = n.2.1.toNat + (n.2.2.val % 32) * 2 ^ 59 := by
  have h1 : n.2.1.toNat < 2 ^ 59 := n.2.1.isLt
  have hq : n.2.2.val % 32 < 32 := Nat.mod_lt _ (by decide)
  have hsum : n.2.1.toNat + (n.2.2.val % 32) * 2 ^ 59 < 2 ^ 64 := by omega
  have hbv : (wotsSlotWords n).2 = BitVec.ofNat 64 (n.2.1.toNat + (n.2.2.val % 32) * 2 ^ 59) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [wotsSlotWords, BitVec.getLsbD_or, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h59 : i < 59
    · simp only [h59, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ 59 = 2 ^ i * 2 ^ (59 - i) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hrew : n.2.1.toNat + (n.2.2.val % 32) * 2 ^ 59 =
          n.2.1.toNat + ((n.2.2.val % 32) * 2 ^ (59 - i)) * 2 ^ i := by rw [hpow]; ring
      rw [hrew, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
      obtain ⟨k, hk⟩ : 2 ∣ 2 ^ (59 - i) := dvd_pow_self 2 (by omega)
      rw [hk, show (n.2.2.val % 32) * (2 * k) = 2 * ((n.2.2.val % 32) * k) by ring, Nat.add_mul_mod_self_left]
    · have hge : 59 ≤ i := by omega
      have hsub : i - 59 < 64 := by omega
      have hn0 : n.2.1.getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hge))
      simp only [h59, decide_false, Bool.not_false, Bool.true_and, hsub, decide_true, hn0, Bool.false_or]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ i = 2 ^ 59 * 2 ^ (i - 59) := by rw [← pow_add, Nat.add_sub_cancel' hge]
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt h1, Nat.zero_add]
  have h2 := congrArg BitVec.toNat hbv
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum] using h2

private theorem readBlock6 (l : Nat) (hl : l ≤ 23) (hdr : BitVec 64)
    (ends : Fin l → NodeC) (c : Fin l) :
    Format.read .chainBlock6 (qBlock6 l hl hdr ends) c.val = ends c := by
  have hslot := qBlock6_slot l hl hdr ends c
  have hov := qBlock6_overflow l hl hdr ends
  have hlo : word (qBlock6 l hl hdr ends) (1 + 2 * c.val) = (wotsSlotWords (ends c)).1 :=
    congrArg Prod.fst hslot
  have hhi : word (qBlock6 l hl hdr ends) (2 + 2 * c.val) = (wotsSlotWords (ends c)).2 := by
    have h2 : 1 + 2 * c.val + 1 = 2 + 2 * c.val := by omega
    simpa only [word, queryNode, h2] using congrArg Prod.snd hslot
  have h47 : word (qBlock6 l hl hdr ends) 47 = wotsOverflowMask ends := hov
  have hbit := wotsOverflowMask_bit hl ends c
  have hhiNat := wotsSlotWords_snd_toNat (ends c)
  rcases he : ends c with ⟨e0, e1, eq⟩
  rw [he] at hlo hhi hbit hhiNat
  dsimp only at hbit hhiNat
  have he1 : e1.toNat < 2 ^ 59 := e1.isLt
  have heq : eq.val < 35 := eq.isLt
  refine Prod.ext hlo (Prod.ext ?_ (Fin.ext ?_))
  · dsimp only [Format.read, readNodeC6]
    rw [hhi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hhiNat]
    omega
  · dsimp only [Format.read, readNodeC6]
    rw [hhi, h47, hbit, hhiNat]
    omega

private theorem decode_result {q : Query} {lay : Layout} {hv tv : BitVec 64}
    (layout : publicLayout q = some lay) (head : word0Of q = hv) (tree : queryTree q = tv)
    (xs : Fin lay.arity → lay.format.Payload)
    (reads : ∀ i, lay.format.read q i.val = xs i) (wire : q = lay.serialize xs) :
    decodeFrame q = some ⟨address hv tv, (List.finRange lay.arity).map
      (fun i => (lay.parent i, lay.format.label (xs i)))⟩ := by
  simp only [decodeFrame, layout, if_pos wire, Layout.frame, head, tree, reads]

private theorem unary_result {q : Query} {fmt : Format} {parent : Address} {wire : fmt.Payload → Query}
    {header tree : BitVec 64} {x : fmt.Payload}
    (layout : publicLayout q = some ⟨1, fmt, fun _ => parent, fun xs => wire (xs 0)⟩)
    (node : fmt.read q 0 = x) (eq : q = wire x)
    (head : word0Of q = header) (treeWord : queryTree q = tree) :
    decodeFrame q = some ⟨address header tree, [(parent, fmt.label x)]⟩ :=
  decode_result layout head treeWord (fun _ => x) (by intro i; fin_cases i; exact node) eq

private theorem binary_result {q : Query} {fmt : Format} {parent : Fin 2 → Address}
    {wire : fmt.Payload → fmt.Payload → Query} {header tree : BitVec 64} {x y : fmt.Payload}
    (layout : publicLayout q = some ⟨2, fmt, parent, fun xs => wire (xs 0) (xs 1)⟩)
    (nodeX : fmt.read q 0 = x) (nodeY : fmt.read q 1 = y) (eq : q = wire x y)
    (head : word0Of q = header) (treeWord : queryTree q = tree) :
    decodeFrame q = some ⟨address header tree, [(parent 0, fmt.label x), (parent 1, fmt.label y)]⟩ :=
  decode_result layout head treeWord ![x, y] (by intro i; fin_cases i; exacts [nodeX, nodeY]) eq

def leafInputs (ri ow lf : Nat) (t : BitVec 64) (g c : NodeC) : List (Address × Label) :=
  if ri = 5 then
    [(guardAt 5 ow lf (rowCap 5 4) t, .chain g),
     (ownerAt 6 ((ow % 16) * 16 + lf) 0 0 t, .chain c)]
  else if ri = 11 then
    [(guardAt 11 ow lf (rowCap 11 3) t, .chain g)]
  else
    [(ownerAt (ri + 1) ((ow % 16) * 16 + lf) 0 0 t, .chain c)]

def mergeInputs (ri ow d p : Nat) (t : BitVec 64) (a b : NodeC) : List (Address × Label) :=
  let step := rowCap ri d
  [(edgeAt ri ow d (2 * p) step t, .chain a),
   (edgeAt ri ow d (2 * p + 1) step t, .chain b)]

theorem decode_bgsGuard (ri ow lf st : Nat) (hri : ri < 16) (how : ow < 256)
    (hlf : lf < 16) (hst : st < 32) (tree : BitVec 64) (x : NodeC) :
    decodeFrame (reqBgsGuard ri ow lf st tree x) = some
      ⟨address (w0BgsGuard ri ow lf st) tree, [(guardAt ri ow lf st tree, .chain x)]⟩ := by
  let q := reqBgsGuard ri ow lf st tree x
  let h := w0BgsGuard ri ow lf st
  have hkind : kindOf q = 1 := kindOf_reqBgsGuard ..
  have tree_word : queryTree q = tree := by
    rw [queryTree_block1 (by omega)]
    exact word_qBlock1 _ _ _ _ _ _ _ _ ⟨1, by decide⟩
  have node_x : Format.read .chainWords q 0 = x := by
    convert readNodeC1_left h tree x zeroNodeC using 1
    simp [q, reqBgsGuard, h, zeroNodeC, nodeCTo128, quint64]
  have header : word0Of q = h := word0Of_qBlock1 ..
  have range : 4 + 2 ^ 8 * ri + 2 ^ 12 * ow + 2 ^ 20 * lf + 2 ^ 24 * st < 2 ^ 64 := by omega
  have hnat : (word0Of q).toNat = 4 + 2 ^ 8 * ri + 2 ^ 12 * ow + 2 ^ 20 * lf + 2 ^ 24 * st := by
    rw [header]; dsimp only [h, w0BgsGuard]
    rw [Nat.mod_eq_of_lt hri, Nat.mod_eq_of_lt how, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hst,
      header_nat _ range]
  have sri : slot q 8 4 = ri := by unfold slot; rw [hnat]; omega
  have sow : slot q 12 8 = ow := by unfold slot; rw [hnat]; omega
  have slf : slot q 20 4 = lf := by unfold slot; rw [hnat]; omega
  have sst : slot q 24 5 = st := by unfold slot; rw [hnat]; omega
  have layout : publicLayout q = some ⟨1, .chainWords, fun _ => guardAt ri ow lf st tree,
      fun xs => reqBgsGuard ri ow lf st tree (xs 0)⟩ := by
    simp only [publicLayout, show tagOf q = 0 from tagOf_reqBgsGuard .., hkind, tree_word]
    simp only [layoutAt, ne_eq, not_true_eq_false, if_false, sri, sow, slf, sst]
  exact unary_result layout node_x rfl header tree_word

theorem decode_bgsLeaf (ri ow lf : Nat) (hri : ri < 12) (how : ow < 256) (hlf : lf < 16)
    (tree : BitVec 64) (g c : NodeC)
    (valid : ri = 5 ∨ (ri = 11 ∧ c = zeroNodeC) ∨ (ri < 11 ∧ ri ≠ 5 ∧ g = zeroNodeC)) :
    decodeFrame (reqBgsLeaf ri ow lf tree g c) = some
      ⟨address (w0BgsLeaf ri ow lf) tree, leafInputs ri ow lf tree g c⟩ := by
  let q := reqBgsLeaf ri ow lf tree g c
  let h := w0BgsLeaf ri ow lf
  have hkind : kindOf q = 2 := kindOf_reqBgsLeaf ..
  have tree_word : queryTree q = tree := by
    rw [queryTree_block1 (by omega)]
    exact word_qBlock1 _ _ _ _ _ _ _ _ ⟨1, by decide⟩
  have node_g : Format.read .chainWords q 0 = g := readNodeC1_left h tree g c
  have node_c : Format.read .chainWords q 1 = c := readNodeC1_right h tree g c
  have header : word0Of q = h := word0Of_qBlock1 ..
  have range : 8 + 2 ^ 8 * ri + 2 ^ 12 * ow + 2 ^ 20 * lf < 2 ^ 64 := by omega
  have hnat : (word0Of q).toNat = 8 + 2 ^ 8 * ri + 2 ^ 12 * ow + 2 ^ 20 * lf := by
    rw [header]; dsimp only [h, w0BgsLeaf]
    rw [Nat.mod_eq_of_lt (by omega : ri < 16), Nat.mod_eq_of_lt how, Nat.mod_eq_of_lt hlf,
      header_nat _ range]
  have sri : slot q 8 4 = ri := by unfold slot; rw [hnat]; omega
  have sow : slot q 12 8 = ow := by unfold slot; rw [hnat]; omega
  have slf : slot q 20 4 = lf := by unfold slot; rw [hnat]; omega
  rcases valid with rfl | ⟨rfl, rfl⟩ | ⟨hlt11, hne5, rfl⟩
  · have layout : publicLayout q = some ⟨2, .chainWords,
        fun i => if i.val = 0 then guardAt 5 ow lf (rowCap 5 4) tree
                 else ownerAt 6 ((ow % 16) * 16 + lf) 0 0 tree,
        fun xs => reqBgsLeaf 5 ow lf tree (xs 0) (xs 1)⟩ := by
      simp only [publicLayout, show tagOf q = 0 from tagOf_reqBgsLeaf .., hkind, tree_word]
      simp only [layoutAt, ne_eq, not_true_eq_false, if_false, sri, sow, slf, ↓reduceIte]
    have out := binary_result (fmt := .chainWords) (wire := reqBgsLeaf 5 ow lf tree)
      layout node_g node_c rfl header tree_word
    simpa only [leafInputs, Format.label, ↓reduceIte, show (0 : Fin 2).val = 0 from rfl,
      show (1 : Fin 2).val ≠ 0 by decide] using out
  · have layout : publicLayout q = some ⟨1, .chainWords,
        fun _ => guardAt 11 ow lf (rowCap 11 3) tree,
        fun xs => reqBgsLeaf 11 ow lf tree (xs 0) zeroNodeC⟩ := by
      simp only [publicLayout, show tagOf q = 0 from tagOf_reqBgsLeaf .., hkind, tree_word]
      simp only [layoutAt, ne_eq, not_true_eq_false, if_false, sri, sow, slf,
        show (11 : Nat) ≠ 5 by decide, ↓reduceIte]
    have out := unary_result (fmt := .chainWords) (wire := fun z => reqBgsLeaf 11 ow lf tree z zeroNodeC)
      layout node_g rfl header tree_word
    simpa only [leafInputs, Format.label, show (11 : Nat) ≠ 5 by decide, ↓reduceIte] using out
  · have hne11 : ri ≠ 11 := by omega
    have layout : publicLayout q = some ⟨1, .chainRight,
        fun _ => ownerAt (ri + 1) ((ow % 16) * 16 + lf) 0 0 tree,
        fun xs => reqBgsLeaf ri ow lf tree zeroNodeC (xs 0)⟩ := by
      simp only [publicLayout, show tagOf q = 0 from tagOf_reqBgsLeaf .., hkind, tree_word]
      simp only [layoutAt, ne_eq, not_true_eq_false, if_false, sri, sow, slf,
        hne5, hne11, hlt11, ↓reduceIte]
    have node_r : Format.read .chainRight q 0 = c := node_c
    have out := unary_result (fmt := .chainRight) (wire := fun z => reqBgsLeaf ri ow lf tree zeroNodeC z)
      layout node_r rfl header tree_word
    simpa only [leafInputs, Format.label, hne5, hne11, ↓reduceIte] using out

theorem decode_bgsEdge (ri ow d idx st : Nat) (hri : ri < 16) (how : ow < 256)
    (hd : d < 8) (hidx : idx < 32) (hst : st < 32) (tree : BitVec 64) (x : NodeC) :
    decodeFrame (reqBgsEdge ri ow d idx st tree x) = some
      ⟨address (w0BgsEdge ri ow d idx st) tree, [(edgeAt ri ow d idx st tree, .chain x)]⟩ := by
  let q := reqBgsEdge ri ow d idx st tree x
  let h := w0BgsEdge ri ow d idx st
  have hkind : kindOf q = 3 := kindOf_reqBgsEdge ..
  have tree_word : queryTree q = tree := by
    rw [queryTree_block1 (by omega)]
    exact word_qBlock1 _ _ _ _ _ _ _ _ ⟨1, by decide⟩
  have node_x : Format.read .chainWords q 0 = x := by
    convert readNodeC1_left h tree x zeroNodeC using 1
    simp [q, reqBgsEdge, h, zeroNodeC, nodeCTo128, quint64]
  have header : word0Of q = h := word0Of_qBlock1 ..
  have range : 12 + 2 ^ 8 * ri + 2 ^ 12 * ow + 2 ^ 20 * d + 2 ^ 23 * idx + 2 ^ 28 * st < 2 ^ 64 := by omega
  have hnat : (word0Of q).toNat = 12 + 2 ^ 8 * ri + 2 ^ 12 * ow + 2 ^ 20 * d + 2 ^ 23 * idx + 2 ^ 28 * st := by
    rw [header]; dsimp only [h, w0BgsEdge]
    rw [Nat.mod_eq_of_lt hri, Nat.mod_eq_of_lt how, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hidx,
      Nat.mod_eq_of_lt hst, header_nat _ range]
  have sri : slot q 8 4 = ri := by unfold slot; rw [hnat]; omega
  have sow : slot q 12 8 = ow := by unfold slot; rw [hnat]; omega
  have sd : slot q 20 3 = d := by unfold slot; rw [hnat]; omega
  have sidx : slot q 23 5 = idx := by unfold slot; rw [hnat]; omega
  have sst : slot q 28 5 = st := by unfold slot; rw [hnat]; omega
  have layout : publicLayout q = some ⟨1, .chainWords, fun _ => edgeAt ri ow d idx st tree,
      fun xs => reqBgsEdge ri ow d idx st tree (xs 0)⟩ := by
    simp only [publicLayout, show tagOf q = 0 from tagOf_reqBgsEdge .., hkind, tree_word]
    simp only [layoutAt, ne_eq, not_true_eq_false, if_false, sri, sow, sd, sidx, sst]
  exact unary_result layout node_x rfl header tree_word

theorem decode_bgsMerge (ri ow d p : Nat) (hri : ri < 16) (how : ow < 256)
    (hd : d < 8) (hp : p < 16) (valid : d < rowDepth ri)
    (tree : BitVec 64) (x y : NodeC) :
    decodeFrame (reqBgsMerge ri ow d p tree x y) = some
      ⟨address (w0BgsMerge ri ow d p) tree, mergeInputs ri ow d p tree x y⟩ := by
  let q := reqBgsMerge ri ow d p tree x y
  let h := w0BgsMerge ri ow d p
  have hkind : kindOf q = 4 := kindOf_reqBgsMerge ..
  have tree_word : queryTree q = tree := by
    rw [queryTree_block1 (by omega)]
    exact word_qBlock1 _ _ _ _ _ _ _ _ ⟨1, by decide⟩
  have node_x : Format.read .chainWords q 0 = x := readNodeC1_left h tree x y
  have node_y : Format.read .chainWords q 1 = y := readNodeC1_right h tree x y
  have header : word0Of q = h := word0Of_qBlock1 ..
  have range : 16 + 2 ^ 8 * ri + 2 ^ 12 * ow + 2 ^ 20 * d + 2 ^ 23 * p < 2 ^ 64 := by omega
  have hnat : (word0Of q).toNat = 16 + 2 ^ 8 * ri + 2 ^ 12 * ow + 2 ^ 20 * d + 2 ^ 23 * p := by
    rw [header]; dsimp only [h, w0BgsMerge]
    rw [Nat.mod_eq_of_lt hri, Nat.mod_eq_of_lt how, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hp,
      header_nat _ range]
  have sri : slot q 8 4 = ri := by unfold slot; rw [hnat]; omega
  have sow : slot q 12 8 = ow := by unfold slot; rw [hnat]; omega
  have sd : slot q 20 3 = d := by unfold slot; rw [hnat]; omega
  have sp : slot q 23 4 = p := by unfold slot; rw [hnat]; omega
  have layout : publicLayout q = some ⟨2, .chainWords,
      fun i => edgeAt ri ow d (2 * p + i.val) (rowCap ri d) tree,
      fun xs => reqBgsMerge ri ow d p tree (xs 0) (xs 1)⟩ := by
    simp only [publicLayout, show tagOf q = 0 from tagOf_reqBgsMerge .., hkind, tree_word]
    simp only [layoutAt, ne_eq, not_true_eq_false, if_false, sri, sow, sd, sp, if_pos valid]
  exact binary_result layout node_x node_y rfl header tree_word

theorem decode_bgsTopMerge (lvl p : Nat) (hlvl : lvl < 4) (hp : p < 2 ^ lvl)
    (tree : BitVec 64) (x y : NodeM) :
    decodeFrame (reqBgsTopMerge lvl p tree x y) = some
      ⟨address (w0BgsTopMerge lvl p) tree,
        [(topAt (lvl + 1) (2 * p) tree, .merkle x),
         (topAt (lvl + 1) (2 * p + 1) tree, .merkle y)]⟩ := by
  let q := reqBgsTopMerge lvl p tree x y
  let h := w0BgsTopMerge lvl p
  have hkind : kindOf q = 5 := kindOf_reqBgsTopMerge ..
  have tree_word : queryTree q = tree := by
    rw [queryTree_block1 (by omega)]
    exact word_qBlock1 _ _ _ _ _ _ _ _ ⟨1, by decide⟩
  have node_x : Format.read .merkle q 0 = x := readNodeM_left h tree x y
  have node_y : Format.read .merkle q 1 = y := readNodeM_right h tree x y
  have header : word0Of q = h := word0Of_qBlock1 ..
  have hpSmall : p < 64 :=
    hp.trans_le (Nat.pow_le_pow_right (by decide) (show lvl ≤ 6 by omega))
  have valid : lvl < 4 ∧ p < 2 ^ lvl := ⟨hlvl, hp⟩
  have hne5 : ¬ (lvl = 5 ∧ p < 16) := by omega
  have range : 20 + 2 ^ 8 * lvl + 2 ^ 12 * p < 2 ^ 64 := by omega
  have hnat : (word0Of q).toNat = 20 + 2 ^ 8 * lvl + 2 ^ 12 * p := by
    rw [header]; dsimp only [h, w0BgsTopMerge]
    rw [Nat.mod_eq_of_lt (by omega : lvl < 16), Nat.mod_eq_of_lt hpSmall, header_nat _ range]
  have slvl : slot q 8 4 = lvl := by unfold slot; rw [hnat]; omega
  have sp : slot q 12 6 = p := by unfold slot; rw [hnat]; omega
  have layout : publicLayout q = some ⟨2, .merkle, fun i => topAt (lvl + 1) (2 * p + i.val) tree,
      fun xs => reqBgsTopMerge lvl p tree (xs 0) (xs 1)⟩ := by
    simp only [publicLayout, show tagOf q = 0 from tagOf_reqBgsTopMerge .., hkind, tree_word]
    simp only [layoutAt, ne_eq, not_true_eq_false, if_false, slvl, sp, if_neg hne5, if_pos valid]
  exact binary_result layout node_x node_y rfl header tree_word

theorem decode_bgsTopMerge5 (p : Nat) (hp : p < 16)
    (tree : BitVec 64) (x y : NodeC) :
    decodeFrame (reqBgsTopMerge5 p tree x y) = some
      ⟨address (w0BgsTopMerge 5 p) tree,
        [(topAt 5 (2 * p) tree, .chain x),
         (topAt 5 (2 * p + 1) tree, .chain y)]⟩ := by
  let q := reqBgsTopMerge5 p tree x y
  let h := w0BgsTopMerge 5 p
  have hkind : kindOf q = 5 := kindOf_reqBgsTopMerge5 ..
  have tree_word : queryTree q = tree := by
    rw [queryTree_block1 (by omega)]
    exact word_qBlock1 _ _ _ _ _ _ _ _ ⟨1, by decide⟩
  have node_x : Format.read .chainWords q 0 = x := readNodeC1_left h tree x y
  have node_y : Format.read .chainWords q 1 = y := readNodeC1_right h tree x y
  have header : word0Of q = h := word0Of_qBlock1 ..
  have range : 20 + 2 ^ 8 * 5 + 2 ^ 12 * p < 2 ^ 64 := by omega
  have hnat : (word0Of q).toNat = 20 + 2 ^ 8 * 5 + 2 ^ 12 * p := by
    rw [header]; dsimp only [h, w0BgsTopMerge]
    rw [Nat.mod_eq_of_lt (by decide : 5 < 16), Nat.mod_eq_of_lt (by omega : p < 64), header_nat _ range]
  have slvl : slot q 8 4 = 5 := by unfold slot; rw [hnat]; omega
  have sp : slot q 12 6 = p := by unfold slot; rw [hnat]; omega
  have layout : publicLayout q = some ⟨2, .chainWords, fun i => topAt 5 (2 * p + i.val) tree,
      fun xs => reqBgsTopMerge5 p tree (xs 0) (xs 1)⟩ := by
    simp only [publicLayout, show tagOf q = 0 from tagOf_reqBgsTopMerge5 .., hkind, tree_word]
    simp only [layoutAt, ne_eq, not_true_eq_false, if_false, slvl, sp, hp, and_self, ↓reduceIte]
  exact binary_result layout node_x node_y rfl header tree_word

theorem decode_wotsStep (l lf c st : Nat) (hl : l < 16) (hlf : lf < 4096)
    (hc : c < 256) (hst : st < 256) (tree : BitVec 64) (x : NodeC) :
    decodeFrame (reqWotsStep l lf c st tree x) = some
      ⟨address (w0WotsStep l lf c st) tree, [(chainAt l lf c st tree, .chain x)]⟩ := by
  let q := reqWotsStep l lf c st tree x
  let h := w0WotsStep l lf c st
  have hkind : kindOf q = 6 := kindOf_reqWotsStep ..
  have tree_word : queryTree q = tree := by
    rw [queryTree_block1 (by omega)]
    exact word_qBlock1 _ _ _ _ _ _ _ _ ⟨1, by decide⟩
  have node_x : Format.read .chainWords q 0 = x := by
    convert readNodeC1_left h tree x zeroNodeC using 1
    simp [q, reqWotsStep, h, zeroNodeC, nodeCTo128, quint64]
  have header : word0Of q = h := word0Of_qBlock1 ..
  have range : 24 + 2 ^ 8 * l + 2 ^ 12 * lf + 2 ^ 24 * c + 2 ^ 32 * st < 2 ^ 64 := by omega
  have hnat : (word0Of q).toNat = 24 + 2 ^ 8 * l + 2 ^ 12 * lf + 2 ^ 24 * c + 2 ^ 32 * st := by
    rw [header]; dsimp only [h, w0WotsStep]
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hst,
      header_nat _ range]
  have sl : slot q 8 4 = l := by unfold slot; rw [hnat]; omega
  have slf : slot q 12 12 = lf := by unfold slot; rw [hnat]; omega
  have sc : slot q 24 8 = c := by unfold slot; rw [hnat]; omega
  have sst : slot q 32 8 = st := by unfold slot; rw [hnat]; omega
  have layout : publicLayout q = some ⟨1, .chainWords, fun _ => chainAt l lf c st tree,
      fun xs => reqWotsStep l lf c st tree (xs 0)⟩ := by
    simp only [publicLayout, show tagOf q = 0 from tagOf_reqWotsStep .., hkind, tree_word]
    simp only [layoutAt, ne_eq, not_true_eq_false, if_false, sl, slf, sc, sst]
  exact unary_result layout node_x rfl header tree_word

theorem decode_xmssNode (l ht p : Nat) (hl : l < 16) (hht : ht < 16) (hp : p < 4096)
    (valid : ValidXmssMerge l ht p) (tree : BitVec 64) (x y : NodeM) :
    decodeFrame (reqXmssNode l ht p tree x y) = some
      ⟨address (w0XmssNode l ht p) tree,
        [(xmssAt l (ht - 1) (2 * p) tree, .merkle x),
         (xmssAt l (ht - 1) (2 * p + 1) tree, .merkle y)]⟩ := by
  let q := reqXmssNode l ht p tree x y
  let h := w0XmssNode l ht p
  have hkind : kindOf q = 8 := kindOf_reqXmssNode ..
  have tree_word : queryTree q = tree := by
    rw [queryTree_block1 (by omega)]
    exact word_qBlock1 _ _ _ _ _ _ _ _ ⟨1, by decide⟩
  have node_x : Format.read .merkle q 0 = x := readNodeM_left h tree x y
  have node_y : Format.read .merkle q 1 = y := readNodeM_right h tree x y
  have header : word0Of q = h := word0Of_qBlock1 ..
  have range : 32 + 2 ^ 8 * l + 2 ^ 12 * ht + 2 ^ 16 * p < 2 ^ 64 := by omega
  have hnat : (word0Of q).toNat = 32 + 2 ^ 8 * l + 2 ^ 12 * ht + 2 ^ 16 * p := by
    rw [header]; dsimp only [h, w0XmssNode]
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hht, Nat.mod_eq_of_lt hp, header_nat _ range]
  have sl : slot q 8 4 = l := by unfold slot; rw [hnat]; omega
  have sht : slot q 12 4 = ht := by unfold slot; rw [hnat]; omega
  have sp : slot q 16 12 = p := by unfold slot; rw [hnat]; omega
  have layout : publicLayout q = some ⟨2, .merkle, fun i => xmssAt l (ht - 1) (2 * p + i.val) tree,
      fun xs => reqXmssNode l ht p tree (xs 0) (xs 1)⟩ := by
    simp only [publicLayout, show tagOf q = 0 from tagOf_reqXmssNode .., hkind, tree_word]
    simp only [layoutAt, ne_eq, not_true_eq_false, if_false, sl, sht, sp, if_pos valid]
  exact binary_result layout node_x node_y rfl header tree_word

attribute [local irreducible] reqWotsCompress packWords qBlock6

theorem decode_wotsCompress (l : Fin 4) (lf : Nat) (hlf : lf < 4096) (tree : BitVec 64)
    (htree : tree.toNat < 2 ^ 40) (ends : Fin (htL l) → NodeC) :
    decodeFrame (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends) = some
      ⟨address (w0WotsCompress l.val lf tree) tree, (List.finRange (htL l)).map fun i =>
        (chainAt l.val lf i.val (htW l - 1) tree, .chain (ends i))⟩ := by
  let q := reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends
  let hdr := w0WotsCompress l.val lf tree
  have hl : l.val < 16 := l.isLt.trans (by decide)
  have hq : q = qBlock6 (htL l) (htL_le_23 l) hdr ends := by
    show reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends = _
    unfold reqWotsCompress; rfl
  have head : word0Of q = hdr := by rw [hq]; exact word0Of_qBlock6 ..
  have range : 28 + 2 ^ 8 * l.val + 2 ^ 12 * lf + 2 ^ 24 * tree.toNat < 2 ^ 64 := by omega
  have hdrNat : hdr.toNat = 28 + 2 ^ 8 * l.val + 2 ^ 12 * lf + 2 ^ 24 * tree.toNat := by
    dsimp only [hdr, w0WotsCompress]
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt htree, header_nat _ range]
  have sl : slot q 8 4 = l.val := by rw [slot, head, hdrNat]; omega
  have sf : slot q 12 12 = lf := by rw [slot, head, hdrNat]; omega
  have st : slot q 24 40 = tree.toNat := by rw [slot, head, hdrNat]; omega
  have tw : queryTree q = tree := by
    unfold queryTree
    rw [if_pos ⟨tagOf_reqWotsCompress .., kindOf_reqWotsCompress ..⟩, st]
    exact BitVec.eq_of_toNat_eq (by simp)
  have layout : publicLayout q = some ⟨htL l, .chainBlock6,
      fun i => chainAt l.val lf i.val (htW l - 1) tree,
      reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree⟩ := by
    simp only [publicLayout, show tagOf q = 0 from tagOf_reqWotsCompress ..,
      show kindOf q = 7 from kindOf_reqWotsCompress .., tw,
      layoutAt, ne_eq, not_true_eq_false, if_false, sf]
    generalize he : slot q 8 4 = n
    have eq : n = l.val := he.symm.trans sl
    clear he
    subst n
    rw [dif_pos l.isLt]
  have payload (i : Fin (htL l)) : Format.read .chainBlock6 q i.val = ends i := by
    rw [hq]; exact readBlock6 (htL l) (htL_le_23 l) hdr ends i
  exact decode_result (q := q) layout head tw ends payload rfl

end PublicFrames

end ShrincsGolfCandidate.F5_2871.SecBlindGame
