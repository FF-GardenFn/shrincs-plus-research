import ShrincsGolfCandidate.F5_2871.SecTerminal97Clear
import ShrincsGolfCandidate.F5_2871.SecTransfer97
import ShrincsGolfCandidate.F5_2871.SecFinishWots
import ShrincsGolfCandidate.F5_2871.SecFinish

/-!
# SALT97 terminal analysis, parts A + B: replay and audit of a won forgery

Counterpart of F5's `observed_verifier_replay` (fixed-game replay: the forgery verifies under `signedHash` of the final
state, its reads are traced, the log is honest) plus `TerminalAudit` (`final_verification_audit`, `final_bgs_audit`),
on the flagged observed game. The one SALT97-specific point: the BGS exposure is against `exposureHistory97` (digest
tape plus the early cells installed by signings), NOT the full cap set; the sites of the circuit come from signatures,
and a signature's digest is a digest-tape cell or the flagged early cell of the signed message.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec Wire SecCodec BgsCode
open SecPlantedTransfer Extraction
open SecObserve97 Salt97.FlagStep Salt97.Sign97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

set_option linter.constructorNameAsVariable false

/-! ## P5 proof of `terminal_replay97`: A (replay on the pending execution), B (audits via F5's private
`final_verification_audit` / `final_bgs_audit` on an F5-shaped world), SALT97 exposure sites (`p5r_sites97`) -/

/-! ### P5 replay (part A): the pending execute game reproduces the observed run's value and base -/

section P5Replay

open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlanting (Circuit Words structuredQueries)
open SecFinalTransfer (Tracks FreshReads)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {tgt : Nat → Nat}

attribute [local irreducible] SecTransfer.footprint SecTransfer.extend

/-- Value and base of the pending run = value and base of the presampled observed run. -/
theorem p5r_vb_law {α : Type} (p : OracleComp SecAdvance.TapeSpec α) :
    𝒮[(fun z : α × State97 Salt => (z.1, z.2.base)) <$> (simulateQ (programmed97 tgt) p).run (init97 [] [])] =
      𝒮[sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e =>
        (fun z : Observed97 α => (z.value, z.state.1.base)) <$>
          (observe97 tgt) (capHistory d e) p (init97 d e, d)] := by
  have nil := Salt97Laws.tapeImpl97_nil (tgt := tgt) p (init97 [] [])
  have pre := Salt97Laws.presample97 (tgt := tgt) p LIFETIME Salt97.EARLY_CAP
  let pr : α × TapeState97 → α × SecAdvance.State := fun z => (z.1, z.2.1.base)
  have step1 : 𝒮[pr <$> (simulateQ (Salt97Laws.tapeImpl97 tgt) p).run (init97 [] [], [])] =
      𝒮[(fun z : α × State97 Salt => (z.1, z.2.base)) <$> (simulateQ (programmed97 tgt) p).run (init97 [] [])] := by
    rw [evalSPMF_map, nil, ← evalSPMF_map, Functor.map_map]
  have step2 : 𝒮[pr <$> (simulateQ (Salt97Laws.tapeImpl97 tgt) p).run (init97 [] [], [])] =
      𝒮[sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e =>
        pr <$> (simulateQ (Salt97Laws.tapeImpl97 tgt) p).run (init97 d e, d)] := by
    have h := congrArg (Functor.map (fun w : α × (SecAdvance.State × (Message → Option (BitVec 256 × Option Nat)) ×
        (Message → Option (Salt × BitVec 256)) × Nat) => (w.1, w.2.1))) pre
    simp only [← evalSPMF_map, Functor.map_map, map_bind] at h
    exact h
  rw [← step1, step2]
  refine evalSPMF_bind_congr' _ fun d => evalSPMF_bind_congr' _ fun e => ?_
  have obs := Salt97Laws.observe97_run (tgt := tgt) (capHistory d e) p (init97 d e, d)
  have h := congrArg (Functor.map pr) obs
  simp only [← evalSPMF_map, Functor.map_map] at h
  exact h.symm

/-- A presampled fixed-monitor observed run comes from a pending execute-game output with the same value and base. -/
theorem p5r_exec_of_fixed (t : Tables) (a : F5Adversary) (Q : Nat) (z : ObservedGame97)
    (ran : z ∈ support (sampleEarly (tableTgt t.low) LIFETIME >>= fun d =>
      sampleEarly (tableTgt t.low) Salt97.EARLY_CAP >>= fun e =>
        (observe97 (tableTgt t.low)) (capHistory d e)
          (interleaved (BlindCore.fixedMonitor t.low t.residual) (blindGame t.high a Q) (fun _ => none, false))
          (init97 d e, d))) :
    ∃ out ∈ support ((p5_executeGame97 (tableTgt t.low)) t a Q),
      out.1 = z.value.1.1 ∧ out.2.1 = z.value.1.2 ∧ out.2.2.2 = z.value.2 ∧ out.2.2.1.base = z.state.1.base := by
  let P := interleaved (BlindCore.fixedMonitor t.low t.residual) (blindGame t.high a Q) (fun _ => none, false)
  have mem : (z.value, z.state.1.base) ∈ support ((fun z : ((Option GameOutput × BlindGameState) × BindingState) ×
      State97 Salt => (z.1, z.2.base)) <$> (simulateQ (programmed97 (tableTgt t.low)) P).run (init97 [] [])) := by
    apply support_of_same_law _ _ (p5r_vb_law (tgt := tableTgt t.low) P).symm
    simp only [← map_bind]
    rw [support_map]
    exact ⟨z, ran, rfl⟩
  rw [support_map] at mem
  obtain ⟨w, hw, eq⟩ := mem
  obtain ⟨h1, h2⟩ := Prod.mk.inj eq
  refine ⟨(w.1.1.1, w.1.1.2, w.2, w.1.2), ?_, by rw [h1], by rw [h1], by rw [h1], h2⟩
  rw [p5_executeGame97_combined, p5_combined97_interleaved, Functor.map_map, support_map]
  exact ⟨w, hw, rfl⟩

/-- The fixed-table observed game averaged over the residual words is the lazy observed game (`monitorEager`). -/
theorem p5r_eager_law (layout : Layout) (image : Program → Riscv.Image) (a : F5Adversary) (Q : Nat)
    (g : BlindCore.Table Address) :
    𝒮[($ᵗ Words (commonQueries layout image a (residualFootprint97 a Q))) >>= fun w =>
        sampleEarly (tableTgt g) LIFETIME >>= fun d => sampleEarly (tableTgt g) Salt97.EARLY_CAP >>= fun e =>
          (observe97 (tableTgt g)) (capHistory d e)
            (interleaved (BlindCore.fixedMonitor g
              (SecTransfer.extend (commonQueries layout image a (residualFootprint97 a Q)) ∅ w))
              (blindGame (fun _ => 0) a Q) (fun _ => none, false)) (init97 d e, d)] =
      𝒮[(sampleObservedGame97 (tableTgt g)) g (fun _ => 0) a Q] := by
  simp only [p5_compiledGame97_fixed, compiledGame97_law, ← map_bind, evalSPMF_map]
  exact congrArg (Functor.map moveMonitor97)
    (SecFinalTransfer.monitorEager g _ (fun _ => none, false) (p5_compiledGame97_fresh (fun _ => 0) a Q) _
      (compiledGame97_covered layout image a Q g (fun _ => 0))).symm

attribute [local irreducible] observedWithKey97 sampleObservedWorld97 sampleObservedGame97 in
/-- The witness of an observed world: tables (key / low / high from the world), the online tapes, and the fixed-table
run (counterpart of `fixedWitness_of_observed`). -/
theorem p5r_witness (layout : Layout) (image : Program → Riscv.Image) (a : F5Adversary) (Q : Nat)
    (z : ObservedWorld97 × SecretKey) (run : z ∈ support (observedWithKey97 a Q)) :
    ∃ (t : Tables) (d e : List (BitVec 256)),
      t.key = z.2 ∧ t.low = z.1.2.1 ∧ t.high = z.1.2.2 ∧
      t.queries = commonQueries layout image a (residualFootprint97 a Q) ∧
      d ∈ support (sampleEarly (tableTgt t.low) LIFETIME) ∧
      e ∈ support (sampleEarly (tableTgt t.low) Salt97.EARLY_CAP) ∧
      z.1.1 ∈ support ((observe97 (tableTgt t.low)) (capHistory d e) (tapeBlindGame t.low t.high a Q)
        (init97 d e, d)) ∧
      z.1.1 ∈ support (sampleEarly (tableTgt t.low) LIFETIME >>= fun d =>
        sampleEarly (tableTgt t.low) Salt97.EARLY_CAP >>= fun e =>
          (observe97 (tableTgt t.low)) (capHistory d e)
            (interleaved (BlindCore.fixedMonitor t.low t.residual) (blindGame t.high a Q) (fun _ => none, false))
            (init97 d e, d)) := by
  rw [observedWithKey97, mem_support_bind_iff] at run
  obtain ⟨world, draw, paired⟩ := run
  rw [support_map] at paired
  obtain ⟨sk, _, rfl⟩ := paired
  simp only [sampleObservedWorld97, mem_support_bind_iff, mem_support_pure_iff] at draw
  obtain ⟨g, _, out, ran, rfl⟩ := draw
  have online := ran
  rw [sampleObservedGame97, mem_support_bind_iff] at online
  obtain ⟨d, hd, online⟩ := online
  rw [mem_support_bind_iff] at online
  obtain ⟨e, he, online⟩ := online
  have eager := support_of_same_law _ _ (p5r_eager_law layout image a Q g).symm ran
  rw [mem_support_bind_iff] at eager
  obtain ⟨ordinary, _, fixed⟩ := eager
  let E := commonQueries layout image a (residualFootprint97 a Q)
  let seeds : Words Address := g
  let rows : Words Address := g
  let t : Tables := ⟨E, structured_in_common layout image a _, sk, seeds, rows, ordinary⟩
  have low : t.low = g := by
    funext x
    simp only [t, Tables.low, labels, lowHalf, rows, seeds, ite_self]
  have high : t.high = fun _ => 0 := rfl
  refine ⟨t, d, e, rfl, low, high, rfl, by rw [low]; exact hd, by rw [low]; exact he,
    by rw [low, high]; exact online, ?_⟩
  rw [low, high]
  exact fixed

/-! #### Run invariants of the pending execution -/

def p5r_CircuitValid (t : Tables) (s : P5MState) : Prop :=
  s.2.2.1 = s.1.circuit.seen ∧ SecBlindGame.Coherent decode t.low t.residual s.1.circuit

theorem p5r_step_circuit (t : Tables) (q : GameSpec.Domain) (s : P5MState)
    (valid : p5r_CircuitValid t s) (x : Option (GameSpec.Range q) × P5MState)
    (ran : x ∈ support ((p5_executeStep97 tgt) t q s)) (clear : x.2.2.2.2 = false) :
    p5r_CircuitValid t x.2 := by
  obtain ⟨s, d, b⟩ := s
  obtain ⟨b, bad⟩ := b
  obtain ⟨same, sound⟩ := valid
  change b = s.circuit.seen at same
  subst b
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [p5_executeStep97, mem_support_bind_iff, mem_support_pure_iff] at ran
    obtain ⟨_, _, rfl⟩ := ran
    exact ⟨rfl, sound⟩
  · by_cases room : s.remaining = 0
    · simp only [p5_executeStep97, room, if_true, mem_support_pure_iff] at ran
      subst x
      exact ⟨rfl, sound⟩
    · by_cases tag : tagOf q = 3
      · simp only [p5_executeStep97, room, if_false, tag, if_true, mem_support_bind_iff,
          mem_support_pure_iff] at ran
        obtain ⟨_, _, rfl⟩ := ran
        exact ⟨rfl, sound⟩
      · simp only [p5_executeStep97, room, tag, if_false, mem_support_bind_iff, mem_support_pure_iff] at ran
        obtain ⟨out, step, rfl⟩ := ran
        obtain ⟨_, _, sync, coherent, _⟩ :=
          SecBlindGame.request_agrees decode t.low t.high t.residual q s.circuit bad sound out step clear
        exact ⟨sync, coherent⟩
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [p5_executeStep97, cap, if_true, mem_support_pure_iff] at ran
      subst x
      exact ⟨rfl, sound⟩
    · simp only [p5_executeStep97, cap, if_false, mem_support_bind_iff] at ran
      obtain ⟨row, _, step, sign, rest⟩ := ran
      obtain ⟨next, validNext, effect⟩ := openSign_fixed t.low t.residual row.1 s.circuit bad sound
      rw [effect, mem_support_pure_iff] at sign
      subst step
      split at rest <;> rw [mem_support_pure_iff] at rest <;> subst x <;>
        exact ⟨rfl, validNext⟩

theorem p5r_run_circuit {α : Type} (t : Tables) (p : OracleComp GameSpec α)
    (s : P5MState) (valid : p5r_CircuitValid t s) (out : Option α × P5MState)
    (ran : out ∈ support ((p5_executeRun97 tgt) t p s)) (clear : ¬ p5_Hit97 t out.2) :
    p5r_CircuitValid t out.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [p5_executeRun97, construct_pure, mem_support_pure_iff] at ran
    subst out
    exact valid
  | query_bind q f ih =>
    simp only [p5_executeRun97, construct_query_bind, mem_support_bind_iff] at ran
    obtain ⟨⟨answer, next⟩, step, tail⟩ := ran
    cases answer with
    | none =>
      rw [mem_support_pure_iff] at tail
      subst out
      have hb : next.2.2.2 = false := Bool.eq_false_iff.mpr (fun bad => clear (Or.inr bad))
      exact p5r_step_circuit t q s valid _ step hb
    | some a =>
      have hb : next.2.2.2 = false := Bool.eq_false_iff.mpr fun bad =>
        clear (p5_run97_hit t (f a) next (Or.inr bad) out tail)
      exact ih a next (p5r_step_circuit t q s valid _ step hb) tail

open private inspect_known from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem p5r_step_frames (t : Tables) (q : GameSpec.Domain) (s : P5MState)
    (valid : p5r_CircuitValid t s) (audit : FrameAudit t s.1)
    (out : Option (GameSpec.Range q) × P5MState)
    (ran : out ∈ support ((p5_executeStep97 tgt) t q s)) (clear : out.2.2.2.2 = false) :
    FrameAudit t out.2.1 := by
  obtain ⟨s, d, b⟩ := s
  obtain ⟨b, bad⟩ := b
  obtain ⟨same, sound⟩ := valid
  change b = s.circuit.seen at same
  subst b
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [p5_executeStep97, mem_support_bind_iff, mem_support_pure_iff] at ran
    obtain ⟨_, _, rfl⟩ := ran
    exact audit
  · by_cases room : s.remaining = 0
    · simp only [p5_executeStep97, room, if_true, mem_support_pure_iff] at ran
      subst out
      exact audit
    · by_cases tag : tagOf q = 3
      · simp only [p5_executeStep97, room, if_false, tag, if_true, mem_support_bind_iff,
          mem_support_pure_iff] at ran
        obtain ⟨_, _, rfl⟩ := ran
        intro p mem f decoded hit
        rcases List.mem_cons.mp mem with eq | old
        · subst p
          have zero := (decoded_public decoded).1
          rw [tag] at zero
          cases zero
        · exact audit p old f decoded hit
      · simp only [p5_executeStep97, room, tag, if_false, mem_support_bind_iff, mem_support_pure_iff] at ran
        obtain ⟨x, step, rfl⟩ := ran
        obtain ⟨_, reply, _, _, inspect⟩ :=
          SecBlindGame.request_agrees decode t.low t.high t.residual q s.circuit bad sound x step clear
        intro p mem f decoded hit
        rcases List.mem_cons.mp mem with eq | old
        · subst p
          have known := inspect f decoded (by rw [reply]; exact hit)
          exact fun a ha => (inspect_known sound.seen known a ha).2
        · exact audit p old f decoded hit
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [p5_executeStep97, cap, if_true, mem_support_pure_iff] at ran
      subst out
      exact audit
    · simp only [p5_executeStep97, cap, if_false, mem_support_bind_iff] at ran
      obtain ⟨row, _, step, opened, rest⟩ := ran
      split at rest <;> rw [mem_support_pure_iff] at rest <;> subst out <;> exact audit

theorem p5r_run_frames {α : Type} (t : Tables) (p : OracleComp GameSpec α)
    (s : P5MState) (valid : p5r_CircuitValid t s) (audit : FrameAudit t s.1)
    (out : Option α × P5MState) (ran : out ∈ support ((p5_executeRun97 tgt) t p s))
    (clear : ¬ p5_Hit97 t out.2) : FrameAudit t out.2.1 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [p5_executeRun97, construct_pure, mem_support_pure_iff] at ran
    subst out
    exact audit
  | query_bind q f ih =>
    simp only [p5_executeRun97, construct_query_bind, mem_support_bind_iff] at ran
    obtain ⟨⟨response, next⟩, step, tail⟩ := ran
    cases response with
    | none =>
      rw [mem_support_pure_iff] at tail
      subst out
      exact p5r_step_frames t q s valid audit _ step
        (Bool.eq_false_iff.mpr fun bad => clear (Or.inr bad))
    | some a =>
      have hb : next.2.2.2 = false := Bool.eq_false_iff.mpr fun bad =>
        clear (p5_run97_hit t (f a) next (Or.inr bad) out tail)
      exact ih a next (p5r_step_circuit t q s valid _ step hb)
        (p5r_step_frames t q s valid audit _ step hb) tail

end P5Replay

/-! #### Base-level effect of the flagged steps -/

section P5Replay2

open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlanting (Circuit Words structuredQueries)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {tgt : Nat → Nat}

attribute [local irreducible] SecTransfer.footprint SecTransfer.extend

theorem p5r_cellStep_base (q : Query) (m : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256)
    (s1 : State97 Salt) (out : BitVec 256 × State97 Salt) (ran : out ∈ support (cellStep97 tgt q m x ua s1)) :
    out.2.base.signed = s1.base.signed ∧ out.2.base.cache = s1.base.cache.cacheQuery q out.1 := by
  have fresh : ∀ (p : ProbComp (BitVec 256)), out ∈ support ((fun y => (y, cacheIt s1 q y)) <$> p) →
      out.2.base.signed = s1.base.signed ∧ out.2.base.cache = s1.base.cache.cacheQuery q out.1 := by
    intro p h; rw [support_map] at h; obtain ⟨y, _, rfl⟩ := h; exact ⟨rfl, rfl⟩
  have cached : ∀ y, out ∈ support (pure (y, cacheIt s1 q y) : ProbComp (BitVec 256 × State97 Salt)) →
      out.2.base.signed = s1.base.signed ∧ out.2.base.cache = s1.base.cache.cacheQuery q out.1 := by
    intro y h; simp only [support_pure, Set.mem_singleton_iff] at h; subst h; exact ⟨rfl, rfl⟩
  have flagged : ∀ e es, out ∈ support (pure (e, flagIt s1 q m x e es) : ProbComp (BitVec 256 × State97 Salt)) →
      out.2.base.signed = s1.base.signed ∧ out.2.base.cache = s1.base.cache.cacheQuery q out.1 := by
    intro e es h; simp only [support_pure, Set.mem_singleton_iff] at h; subst h; exact ⟨rfl, rfl⟩
  unfold cellStep97 at ran
  cases hw : walkIdx ua.1.1 x with
  | none => rw [hw] at ran; dsimp only at ran; exact fresh _ ran
  | some c =>
    rw [hw] at ran; dsimp only at ran
    cases hk : SecAdvance.stop tgt ua.1 with
    | none => rw [hk] at ran; dsimp only at ran; exact cached _ ran
    | some k =>
      rw [hk] at ran; dsimp only at ran
      by_cases h1 : c.val < k
      · rw [if_pos h1] at ran; exact cached _ ran
      · rw [if_neg h1] at ran
        by_cases h2 : c.val = k
        · rw [if_pos h2] at ran
          cases hsg : s1.base.signed m with
          | some r => rw [hsg] at ran; dsimp only at ran; exact fresh _ ran
          | none =>
            rw [hsg] at ran; dsimp only at ran
            cases hes : s1.early with
            | cons e es => rw [hes] at ran; dsimp only at ran; exact flagged _ _ ran
            | nil => rw [hes] at ran; dsimp only at ran; exact flagged _ _ ran
        · rw [if_neg h2] at ran; exact fresh _ ran

theorem p5r_raw97_base (q : Query) (d : State97 Salt) (out : BitVec 256 × State97 Salt)
    (ran : out ∈ support (raw97 tgt q d)) :
    out.2.base.signed = d.base.signed ∧ out.2.base.cache = d.base.cache.cacheQuery q out.1 ∧
      ∀ y, d.base.cache q = some y → out.1 = y := by
  unfold raw97 at ran
  cases hc : d.base.cache q with
  | some y =>
    rw [hc] at ran
    simp only [support_pure, Set.mem_singleton_iff] at ran
    subst ran
    refine ⟨rfl, ?_, fun y' h => Option.some.inj h⟩
    funext q'
    by_cases e : q' = q
    · subst e; rw [QueryCache.cacheQuery_self, hc]
    · rw [QueryCache.cacheQuery_of_ne _ _ e]
  | none =>
    rw [hc] at ran
    dsimp only at ran
    cases hq : cellOf q with
    | none =>
      rw [hq] at ran
      dsimp only at ran
      rw [support_map] at ran
      obtain ⟨y, _, rfl⟩ := ran
      exact ⟨rfl, rfl, fun _ h => by cases h⟩
    | some mx =>
      rw [hq] at ran
      dsimp only at ran
      rw [mem_support_bind_iff] at ran
      obtain ⟨p, hts, ran⟩ := ran
      obtain ⟨hb, -, -, -, -, -, -, -, -⟩ := Salt97Laws.p5_touch_fields d mx.1 p hts
      obtain ⟨h1, h2⟩ := p5r_cellStep_base q mx.1 mx.2 p.1 p.2 out ran
      exact ⟨h1.trans (by rw [hb]), h2.trans (by rw [hb]), fun _ h => by cases h⟩

theorem p5r_raw97_extends (q : Query) (d : State97 Salt) (out : BitVec 256 × State97 Salt)
    (ran : out ∈ support (raw97 tgt q d)) : SecAdvance.Extends d.base out.2.base := by
  obtain ⟨-, h2, h3⟩ := p5r_raw97_base q d out ran
  intro q' y hy
  rw [h2]
  by_cases e : q' = q
  · subst e; rw [QueryCache.cacheQuery_self, h3 y hy]
  · rw [QueryCache.cacheQuery_of_ne _ _ e]; exact hy

theorem p5r_installIt_base (s1 : State97 Salt) (m : Message) (r : SecAdvance.Row) :
    (installIt tgt s1 m r).base = SecAdvance.install tgt s1.base m r := by
  cases s1; rfl

theorem p5r_sign97_base (sk : SecretKey) (memo : QueryCache HashSpec) (d : State97 Salt)
    (inv : Salt97Laws.DigestMemo97 tgt sk memo d) (m : Message) (unsigned : d.base.signed m = none)
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256)) (ran : out ∈ support (sign97 tgt d m [])) :
    out.2.1.base = SecAdvance.install tgt d.base m out.1 ∧ SecAdvance.Extends d.base out.2.1.base := by
  classical
  unfold sign97 at ran
  rw [unsigned] at ran
  dsimp only at ran
  rw [mem_support_bind_iff] at ran
  obtain ⟨p, hts, ran⟩ := ran
  obtain ⟨hb, -, -, -, -, -, hwp, -, hsame⟩ := Salt97Laws.p5_touch_fields d m p hts
  have touched : ∃ M1, Salt97Laws.DigestMemo97 tgt sk M1 p.2 := by
    cases hw : d.walk m with
    | some ua =>
      obtain rfl := hsame ua hw
      exact ⟨memo, inv⟩
    | none =>
      unfold touch at hts
      rw [hw] at hts
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hts
      obtain ⟨u, -, a, ha, rfl⟩ := hts
      exact ⟨_, Salt97Laws.p5_digestMemo97_touch sk memo d inv m u a (Salt97Laws.p5_drawAcc_acc a ha) hw⟩
  obtain ⟨M1, inv1⟩ := touched
  obtain ⟨⟨u, a⟩, s1⟩ := p
  change s1.walk m = some (u, a) at hwp
  change s1.base = d.base at hb
  obtain ⟨hinst, h1, hstop, hrow⟩ := Salt97Laws.p5_signStep_shape sk M1 s1 inv1 m u a hwp out ran
  have hbase : out.2.1.base = SecAdvance.install tgt d.base m out.1 := by
    rw [hinst, p5r_installIt_base, hb]
  refine ⟨hbase, fun q y hy => ?_⟩
  rw [hbase]
  refine (SecAdvance.install_cache (tgt := tgt) d.base m out.1 q).trans ?_
  cases hp : (SecAdvance.programmedAnswer tgt) m out.1 q with
  | none => rw [Option.none_or]; exact hy
  | some v =>
    rw [Option.some_or]
    obtain ⟨c, hc⟩ := SecAdvance.programmedAnswer_address hp
    have hcell := Salt97Laws.p5_programmedAnswer_cell (tgt := tgt) m out.1 c
    change SecAdvance.cellQuery m out.1.1 c = q at hc
    rw [hc, hp] at hcell
    by_cases hact : ((SecAdvance.stop tgt out.1).all fun k => decide (c.val ≤ k)) = true
    · rw [if_pos hact] at hcell
      obtain rfl := Option.some.inj hcell
      have hactu : ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true := by
        rw [← hstop]; exact hact
      have hy' : s1.base.cache (SecAdvance.cellQuery m u.1 c) = some y := by
        rw [hb, ← h1, hc]; exact hy
      rw [inv1.cache_consistent m u a c y hwp hactu hy', hrow c hactu]
    · rw [if_neg hact] at hcell
      cases hcell

/-! #### The digest invariant of the pending execution (counterpart of `DigestValid`) -/

variable (tgt) in
noncomputable def p5r_receipt (t : Tables) (row : Row) : Option (Bytes SIG_BYTES) :=
  ((SecAdvance.stop tgt) row).bind (fun c =>
    (signatureReceipt t.low t.residual (decodeHMsg (row.2 (Fin.ofNat _ c)))
      (foldSalt (saltOf row.1) c)).map WireCodec.encodeSig)

variable (tgt) in
structure P5rDV (t : Tables) (s : P5MState) : Prop where
  inv : ∃ memo, P5Inv97 tgt t memo s.2.1 ∧ ∀ q ∉ t.queries, memo q = none
  coherent : (SecAdvance.Coherent tgt) s.2.1.base
  inside : ∀ q ∉ t.queries, s.2.1.base.cache q = none
  logged : ∀ e ∈ s.1.log, ∃ row, s.2.1.base.signed e.1 = some row ∧ e.2 = p5r_receipt tgt t row

def P5rSL (s : P5MState) : Prop :=
  ∀ m r, s.2.1.base.signed m = some r → ∃ e ∈ s.1.log, e.1 = m

theorem p5r_step_dv (t : Tables) (q : GameSpec.Domain) (s : P5MState)
    (valid : p5r_CircuitValid t s) (digests : P5rDV tgt t s)
    (covered : match q with | .inl (.inr r) => r ∈ t.queries | _ => True)
    (x : Option (GameSpec.Range q) × P5MState) (run : x ∈ support ((p5_executeStep97 tgt) t q s)) :
    P5rDV tgt t x.2 ∧ (P5rSL s → (∃ y, x.1 = some y) → P5rSL x.2) := by
  classical
  obtain ⟨s, d, b⟩ := s
  obtain ⟨b, bad⟩ := b
  obtain ⟨sync, coherent⟩ := valid
  obtain ⟨⟨memo, inv, minside⟩, dsound, dcover, log⟩ := digests
  change b = s.circuit.seen at sync
  subst b
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [p5_executeStep97, mem_support_bind_iff, mem_support_pure_iff] at run
    obtain ⟨_, _, rfl⟩ := run
    exact ⟨⟨⟨memo, inv, minside⟩, dsound, dcover, log⟩, fun sl _ => sl⟩
  · by_cases room : s.remaining = 0
    · simp only [p5_executeStep97, room, if_true, mem_support_pure_iff] at run
      subst x
      exact ⟨⟨⟨memo, inv, minside⟩, dsound, dcover, log⟩, fun sl _ => sl⟩
    · by_cases tag : tagOf q = 3
      · simp only [p5_executeStep97, room, if_false, tag, if_true, mem_support_bind_iff,
          mem_support_pure_iff] at run
        obtain ⟨raw, read, rfl⟩ := run
        obtain ⟨inv', minside'⟩ := p5_raw97_inv t memo d q inv minside tag covered raw read
        obtain ⟨same, hcache, -⟩ := p5r_raw97_base q d raw read
        have nextSound := coherent_of_extends (p5r_raw97_extends q d raw read) same.symm dsound
        refine ⟨⟨⟨_, inv', minside'⟩, nextSound, fun p outside => ?_, fun e mem => ?_⟩, fun sl _ m r hr => ?_⟩
        · have ne : p ≠ q := fun eq => outside (eq ▸ covered)
          change raw.2.base.cache p = none
          rw [hcache, QueryCache.cacheQuery_of_ne _ _ ne]
          exact dcover p outside
        · obtain ⟨row, assigned, r⟩ := log e mem
          exact ⟨row, by change raw.2.base.signed e.1 = some row; rw [same]; exact assigned, r⟩
        · change raw.2.base.signed m = some r at hr
          rw [same] at hr
          exact sl m r hr
      · simp only [p5_executeStep97, room, tag, if_false, mem_support_bind_iff, mem_support_pure_iff] at run
        obtain ⟨_, _, rfl⟩ := run
        exact ⟨⟨⟨memo, inv, minside⟩, dsound, dcover, log⟩, fun sl _ => sl⟩
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [p5_executeStep97, cap, if_true, mem_support_pure_iff] at run
      subst x
      exact ⟨⟨⟨memo, inv, minside⟩, dsound, dcover, log⟩, fun sl _ => sl⟩
    · simp only [p5_executeStep97, cap, if_false, mem_support_bind_iff] at run
      obtain ⟨row, drawn, opened, step, rest⟩ := run
      have invariants : (∃ memo', P5Inv97 tgt t memo' row.2.1 ∧ ∀ q ∉ t.queries, memo' q = none) ∧
          (SecAdvance.Coherent tgt) row.2.1.base ∧
          (∀ q ∉ t.queries, row.2.1.base.cache q = none) ∧ row.2.1.base.signed msg = some row.1 ∧
          (∀ m r, d.base.signed m = some r → row.2.1.base.signed m = some r) ∧
          (∀ m r, row.2.1.base.signed m = some r → m = msg ∨ d.base.signed m = some r) := by
        cases old : d.base.signed msg with
        | some r =>
          have hs : sign97 tgt d msg [] = pure (r, d, []) := by
            unfold sign97; rw [old]
          rw [hs, mem_support_pure_iff] at drawn
          subst row
          exact ⟨⟨memo, inv, minside⟩, dsound, dcover, old, fun _ _ h => h, fun _ _ h => Or.inr h⟩
        | none =>
          obtain ⟨inv', minside', signed'⟩ := p5_sign97_inv t memo d msg inv minside old row drawn
          obtain ⟨hbase, -⟩ := p5r_sign97_base t.key memo d inv.dm msg old row drawn
          refine ⟨⟨_, inv', minside'⟩, ?_, ?_, signed', ?_, ?_⟩
          · rw [hbase]; exact SecAdvance.install_coherent dsound msg row.1
          · intro p outside
            rw [hbase, install_cache, dcover p outside, Option.or_none]
            cases assigned : (programmedAnswer tgt) msg row.1 p with
            | none => rfl
            | some y =>
              obtain ⟨c, read⟩ := SecAdvance.programmedAnswer_address assigned
              exact (outside (t.all ((SecPlanting.mem_structuredQueries p).mpr
                (by rw [← read]; change 0 < 7; decide)))).elim
          · intro m r hr
            have ne : m ≠ msg := by rintro rfl; rw [old] at hr; cases hr
            rw [hbase]
            simpa only [SecAdvance.install, Function.update_of_ne ne] using hr
          · intro m r hr
            rw [hbase] at hr
            by_cases ne : m = msg
            · exact Or.inl ne
            · right
              simpa only [SecAdvance.install, Function.update_of_ne ne] using hr
      obtain ⟨next, _, effect⟩ := openSign_fixed t.low t.residual row.1 s.circuit bad coherent
      rw [effect, mem_support_pure_iff] at step
      subst opened
      obtain ⟨dinv, sound, inside, current, previous, origin⟩ := invariants
      split at rest <;> rw [mem_support_pure_iff] at rest <;> subst x
      · refine ⟨⟨dinv, sound, inside, ?_⟩, fun _ ⟨y, hy⟩ => by cases hy⟩
        intro e mem
        obtain ⟨r, hr, h⟩ := log e mem
        exact ⟨r, previous e.1 r hr, h⟩
      · refine ⟨⟨dinv, sound, inside, ?_⟩, fun sl _ m r hr => ?_⟩
        · intro e mem
          rcases List.mem_cons.mp mem with eq | old
          · subst e
            exact ⟨row.1, current, rfl⟩
          · obtain ⟨r, hr, h⟩ := log e old
            exact ⟨r, previous e.1 r hr, h⟩
        · rcases origin m r hr with rfl | hold
          · exact ⟨_, List.mem_cons_self .., rfl⟩
          · obtain ⟨e, he, hm⟩ := sl m r hold
            exact ⟨e, List.mem_cons_of_mem _ he, hm⟩

theorem p5r_run_dv {α : Type} (t : Tables) (p : OracleComp GameSpec α)
    (s : P5MState) (circuit : p5r_CircuitValid t s) (digests : P5rDV tgt t s)
    (covers : QueryCover t.queries p) (out : Option α × P5MState)
    (ran : out ∈ support ((p5_executeRun97 tgt) t p s)) (clear : ¬ p5_Hit97 t out.2) :
    P5rDV tgt t out.2 ∧ (P5rSL s → (∃ y, out.1 = some y) → P5rSL out.2) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [p5_executeRun97, construct_pure, mem_support_pure_iff] at ran
    subst out
    exact ⟨digests, fun sl _ => sl⟩
  | query_bind q f ih =>
    simp only [QueryCover, construct_query_bind] at covers
    simp only [p5_executeRun97, construct_query_bind, mem_support_bind_iff] at ran
    obtain ⟨⟨response, next⟩, step, tail⟩ := ran
    obtain ⟨nextDigests, nextSL⟩ := p5r_step_dv t q s circuit digests
      (by rcases q with (⟨coin | q⟩ | msg) <;> exact covers.1) _ step
    cases response with
    | none =>
      rw [mem_support_pure_iff] at tail
      subst out
      exact ⟨nextDigests, fun _ ⟨y, hy⟩ => by cases hy⟩
    | some a =>
      have hb : next.2.2.2 = false := Bool.eq_false_iff.mpr fun bad =>
        clear (p5_run97_hit t (f a) next (Or.inr bad) out tail)
      obtain ⟨dv, sl⟩ := ih a next (p5r_step_circuit t q s circuit _ step hb) nextDigests (covers.2 a) tail
      exact ⟨dv, fun sl0 some => sl (nextSL sl0 ⟨a, rfl⟩) some⟩

end P5Replay2

/-! #### The verifier replay on the pending execution (counterparts of `fixedRun_hash` / `fixedGame_verify`) -/

section P5Replay3

open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlanting (Circuit Words structuredQueries)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {tgt : Nat → Nat}

attribute [local irreducible] SecTransfer.footprint SecTransfer.extend

theorem p5r_run_bind {α β : Type} (t : Tables) (p : OracleComp GameSpec α)
    (k : α → OracleComp GameSpec β) (s : P5MState) :
    (p5_executeRun97 tgt) t (p >>= k) s = (p5_executeRun97 tgt) t p s >>= fun x =>
      match x.1 with
      | none => pure (none, x.2)
      | some a => (p5_executeRun97 tgt) t (k a) x.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp only [pure_bind, p5_executeRun97, construct_pure]
  | query_bind q f ih =>
    simp only [bind_assoc, p5_executeRun97, construct_query_bind]
    apply bind_congr
    rintro ⟨_ | a, next⟩
    · simp only [pure_bind]
    · exact ih a next

theorem p5r_run_hash {α : Type} (t : Tables) (p : OracleComp HashSpec α)
    (s : P5MState) (valid : p5r_CircuitValid t s) (out : Option α × P5MState)
    (ran : out ∈ support ((p5_executeRun97 tgt) t (liftHash p) s)) (clear : ¬ p5_Hit97 t out.2)
    (answer : α) (returned : out.1 = some answer) :
    let h := signedHash t.base t.key out.2.2.1.base
    out.2.1.trace = (queryTrace h p).reverse ++ s.1.trace ∧
      answer = evalWithAnswerFn h p ∧ SecAdvance.Extends s.2.1.base out.2.2.1.base := by
  intro h
  induction p using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [liftHash, liftM_pure, p5_executeRun97, construct_pure, mem_support_pure_iff] at ran
    subst out
    change some a = some answer at returned
    have eq := Option.some.inj returned
    subst answer
    exact ⟨rfl, rfl, SecAdvance.Extends.refl _⟩
  | query_bind q f ih =>
    have reads : liftHash ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= f) =
        ((liftM (GameSpec.query (.inl (.inr q))) : OracleComp GameSpec _) >>=
          fun y => liftHash (f y)) := by
      simp only [liftHash, liftM_bind]
      rfl
    rw [reads, p5_executeRun97, construct_query_bind, mem_support_bind_iff] at ran
    obtain ⟨⟨response, next⟩, step, tail⟩ := ran
    cases response with
    | none =>
      rw [mem_support_pure_iff] at tail
      subst out
      cases returned
    | some y =>
      have clearNext : ¬ p5_Hit97 t next :=
        fun marked => clear (p5_run97_hit t (liftHash (f y)) next marked out tail)
      have hb : next.2.2.2 = false := Bool.eq_false_iff.mpr fun bad => clearNext (Or.inr bad)
      obtain ⟨trace, result, preserved⟩ := ih y next (p5r_step_circuit t _ s valid _ step hb) tail
      have finish (traceStep : next.1.trace = q :: s.1.trace)
          (advance : SecAdvance.Extends s.2.1.base next.2.1.base) (reply : h q = y) :
          out.2.1.trace =
              (queryTrace h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= f)).reverse ++
                s.1.trace ∧
            answer = evalWithAnswerFn h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= f) ∧
            SecAdvance.Extends s.2.1.base out.2.2.1.base := by
        refine ⟨?_, ?_, advance.trans preserved⟩
        · rw [trace, traceStep, ← reply]
          simp only [queryTrace, construct_query_bind, List.reverse_cons, List.append_assoc,
            List.singleton_append]
        · rw [result, evalWithAnswerFn_bind]
          change evalWithAnswerFn h (f y) = evalWithAnswerFn h (f (h q))
          rw [reply]
      obtain ⟨s, d, b⟩ := s
      by_cases room : s.remaining = 0
      · simp only [p5_executeStep97, room, if_true, mem_support_pure_iff] at step
        cases step
      · by_cases tag : tagOf q = 3
        · simp only [p5_executeStep97, room, if_false, tag, if_true, mem_support_bind_iff,
            mem_support_pure_iff] at step
          obtain ⟨x, raw, same⟩ := step
          cases same
          have cached : x.2.base.cache q = some x.1 := by
            rw [(p5r_raw97_base q d x raw).2.1, QueryCache.cacheQuery_self]
          exact finish rfl (p5r_raw97_extends q d x raw)
            (signedHash_digest _ _ _ _ tag _ (preserved _ _ cached))
        · obtain ⟨sync, coherent⟩ := valid
          have eq : b.1 = s.circuit.seen := sync
          simp only [p5_executeStep97, room, tag, if_false, mem_support_bind_iff, mem_support_pure_iff] at step
          obtain ⟨x, read, same⟩ := step
          cases same
          have secret : ¬ Security.SecretRequest t.key q := fun found =>
            clearNext (Or.inl ⟨q, List.mem_cons_self .., found⟩)
          have ran : x ∈ support ((simulateQ (BlindCore.fixedMonitor t.low t.residual)
              (SecBlindGame.request decode t.high q s.circuit)).run (s.circuit.seen, b.2)) := by
            have eta : b = (s.circuit.seen, b.2) := Prod.ext eq rfl
            rw [← eta]
            exact read
          obtain ⟨_, value, _, _, _⟩ :=
            SecBlindGame.request_agrees decode t.low t.high t.residual q s.circuit b.2 coherent x ran hb
          refine finish rfl (SecAdvance.Extends.refl d.base) ?_
          rw [show h = signedHash t.base t.key out.2.2.1.base from rfl,
            signedHash_outside _ _ _ _ (fun region => region.elim tag (fun hp => secret (Or.inr hp)))]
          exact (seededReference_outside_seed t.key t.queries t.all t.seeds t.rows t.ordinary q
            (fun bad => secret (Or.inl bad))).trans value.symm

open private coherent_reveal from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem p5r_game_verify (t : Tables) (a : F5Adversary) (Q : Nat)
    (out : Option GameOutput × P5MState) (run : out ∈ support ((p5_executeGame97 tgt) t a Q))
    (clear : ¬ p5_Hit97 t out.2) (f : Forgery F5Sizes)
    (returned : out.1 = some (some f, true)) :
    let h := signedHash t.base t.key out.2.2.1.base
    let pk := packNode16 (merkleWords (t.low keygenRoot))
    let verifier := SecFinalTransfer.verifyOracle f.message pk (WireCodec.decodeSig f.signature)
    evalWithAnswerFn h verifier = true ∧ queryTrace h verifier ⊆ out.2.1.trace := by
  intro h pk verifier
  let s := startState t.low Q
  let start : P5MState := (s, init97 [] [], (s.circuit.seen, false))
  let complete (f : Option (Forgery F5Sizes)) : OracleComp GameSpec GameOutput := do
    let some f := f | return (none, false)
    let accepted ← liftHash (SecFinalTransfer.verifyOracle f.message pk (WireCodec.decodeSig f.signature))
    return (some f, accepted)
  change out ∈ support ((p5_executeRun97 tgt) t (a pk >>= complete) start) at run
  rw [p5r_run_bind, mem_support_bind_iff] at run
  obtain ⟨⟨value, next⟩, adv, tail⟩ := run
  cases value with
  | none =>
    rw [mem_support_pure_iff] at tail
    subst out
    cases returned
  | some value =>
    cases value with
    | none =>
      simp only [complete, p5_executeRun97, construct_pure, mem_support_pure_iff] at tail
      subst out
      cases returned
    | some candidate =>
      simp only [complete, p5r_run_bind, mem_support_bind_iff] at tail
      obtain ⟨⟨accepted, state⟩, read, last⟩ := tail
      cases accepted with
      | none =>
        rw [mem_support_pure_iff] at last
        subst out
        cases returned
      | some accepted =>
        simp only [p5_executeRun97, construct_pure, mem_support_pure_iff] at last
        subst out
        simp only [Option.some.injEq, Prod.mk.injEq] at returned
        obtain ⟨same, accepted⟩ := returned
        cases same
        subst accepted
        have valid : p5r_CircuitValid t next := p5r_run_circuit t (a pk) start
          ⟨rfl, coherent_reveal (coherent_reveal (coherent_reveal
            (SecBlindGame.initial_coherent decode t.low t.residual) keygenRoot) (topSite7 0)) (topSite7 1)⟩
          _ adv (fun marked => clear (p5_run97_hit t (liftHash verifier) next marked _ read))
        obtain ⟨trace, yes, _⟩ := p5r_run_hash t verifier next valid _ read clear true rfl
        refine ⟨yes.symm, ?_⟩
        intro q member
        rw [trace]
        exact List.mem_append_left _ (List.mem_reverse.mpr member)

end P5Replay3

/-! ### P5 audit (part B): planted hash, read / grind audits on the pending execution, F5's final audits -/

section P5Audit

open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlanting (Circuit Words structuredQueries)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {tgt : Nat → Nat}

attribute [local irreducible] SecTransfer.footprint SecTransfer.extend

open private plantedHash from ShrincsGolfCandidate.F5_2871.SecFinish in
theorem p5r_plantedHash_of_run (t : Tables) (out : P5MState) (digests : P5rDV tgt t out) :
    ∃ words : Words t.queries, plantedHash t words = signedHash t.base t.key out.2.1.base := by
  let memo := digestMemoOf t.key out.2.1.base
  let words : Words t.queries := fun q => (SecTransfer.extend t.queries memo (fun r => t.base r.val)) q.val
  have inside := digestMemoOf_inside t out.2.1.base digests.inside
  refine ⟨mixTables t.key t.queries t.ordinary words, ?_⟩
  rw [plantedHash, seededReference_mix, ← complete_signedHash]
  change digestHash t.key t.base (SecTransfer.extend t.queries ∅ words) = _
  rw [extend_completion t.queries memo (fun r => t.base r.val) inside]
  rfl

theorem p5r_step_reads (t : Tables) (q : GameSpec.Domain) (s : P5MState)
    (valid : p5r_CircuitValid t s) (audit : ReadAudit t s.1)
    (out : Option (GameSpec.Range q) × P5MState)
    (ran : out ∈ support ((p5_executeStep97 tgt) t q s)) (clear : out.2.2.2.2 = false) :
    ReadAudit t out.2.1 := by
  obtain ⟨s, d, b⟩ := s
  obtain ⟨b, bad⟩ := b
  obtain ⟨same, sound⟩ := valid
  change b = s.circuit.seen at same
  subst b
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [p5_executeStep97, mem_support_bind_iff, mem_support_pure_iff] at ran
    obtain ⟨_, _, rfl⟩ := ran
    exact audit
  · by_cases room : s.remaining = 0
    · simp only [p5_executeStep97, room, if_true, mem_support_pure_iff] at ran
      subst out
      exact audit
    · by_cases tag : tagOf q = 3
      · simp only [p5_executeStep97, room, if_false, tag, if_true, mem_support_bind_iff,
          mem_support_pure_iff] at ran
        obtain ⟨_, _, rfl⟩ := ran
        intro p mem
        rcases List.mem_cons.mp mem with same | old
        · subst p
          constructor
          · intro zero; rw [tag] at zero; cases zero
          · intro f decoded; have zero := (decoded_public decoded).1; rw [tag] at zero; cases zero
        · exact audit p old
      · simp only [p5_executeStep97, room, tag, if_false, mem_support_bind_iff,
          mem_support_pure_iff] at ran
        obtain ⟨x, step, rfl⟩ := ran
        have support := fixedRuns_support t.low t.residual _ _ x step
        obtain ⟨_, reply, _, _, inspect⟩ :=
          SecBlindGame.request_agrees decode t.low t.high t.residual q s.circuit bad sound x step clear
        have preservedCache : CacheExtends s.circuit x.1.2 := by
          rcases request_cache_change t.high q s.circuit x.1 support with same | ⟨empty, changeCache⟩
          · intro p y old; rwa [same]
          · intro p y old
            have ne : p ≠ q := by rintro rfl; rw [empty] at old; cases old
            rw [changeCache, QueryCache.cacheQuery_of_ne _ _ ne]
            exact old
        intro p mem
        rcases List.mem_cons.mp mem with same | old
        · subst p
          constructor
          · intro zero nine
            rw [run_kindNine t.low t.high t.residual q s.circuit bad zero nine,
              mem_support_pure_iff] at step
            subst x
            cases h : s.circuit.cache q with
            | none => simp only [QueryCache.cacheQuery_self]; exact Option.some_ne_none _
            | some y => simpa only [h] using Option.some_ne_none y
          · intro f decoded hit a member
            obtain ⟨y, visible, _⟩ := SecBlindGame.inspect_seen
              (inspect f decoded (by rw [reply]; exact hit)) a member
            exact request_seen_mono t.high q s.circuit x.1 support a.1
              (by rw [visible]; exact Option.some_ne_none _)
        · obtain ⟨cached, exposed⟩ := audit p old
          refine ⟨fun zero nine empty => ?_, fun f decoded hit a member =>
            request_seen_mono t.high q s.circuit x.1 support a.1 (exposed f decoded hit a member)⟩
          cases eq : s.circuit.cache p with
          | none => exact cached zero nine eq
          | some y => exact Option.some_ne_none y ((preservedCache p y eq).symm.trans empty)
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [p5_executeStep97, cap, if_true, mem_support_pure_iff] at ran
      subst out
      exact audit
    · simp only [p5_executeStep97, cap, if_false, mem_support_bind_iff] at ran
      obtain ⟨row, _, step, opened, rest⟩ := ran
      have support := fixedRuns_support t.low t.residual _ _ step opened
      have preservedCache := (openSign_no_new_wots t.low t.residual row.1 s.circuit bad sound step opened).1
      have preserved : ∀ p ∈ s.trace, (tagOf p = 0 → kindOf p = 9 → step.1.2.2.cache p ≠ none) ∧
          ∀ f, decode p = some f →
            SecBlindGame.OutputHit t.low p f.site (SecBlindGame.reference decode t.low t.high t.residual p) →
            ∀ a ∈ f.inputs, step.1.2.2.seen a.1 ≠ none := by
        intro p old
        obtain ⟨cached, exposed⟩ := audit p old
        refine ⟨fun zero nine empty => ?_, fun f decoded hit a member =>
          sign_seen_mono row.1 s.circuit step.1 support (exposed f decoded hit a member)⟩
        cases eq : s.circuit.cache p with
        | none => exact cached zero nine eq
        | some y => exact Option.some_ne_none y ((preservedCache p y eq).symm.trans empty)
      split at rest <;> rw [mem_support_pure_iff] at rest <;> subst out <;> exact preserved

theorem p5r_run_reads {α : Type} (t : Tables) (p : OracleComp GameSpec α) (s : P5MState)
    (valid : p5r_CircuitValid t s) (audit : ReadAudit t s.1)
    (out : Option α × P5MState) (ran : out ∈ support ((p5_executeRun97 tgt) t p s))
    (clear : ¬ p5_Hit97 t out.2) : ReadAudit t out.2.1 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [p5_executeRun97, construct_pure, mem_support_pure_iff] at ran
    subst out; exact audit
  | query_bind q f ih =>
    simp only [p5_executeRun97, construct_query_bind, mem_support_bind_iff] at ran
    obtain ⟨⟨response, next⟩, step, tail⟩ := ran
    cases response with
    | none =>
      rw [mem_support_pure_iff] at tail; subst out
      exact p5r_step_reads t q s valid audit _ step (Bool.eq_false_iff.mpr fun bad => clear (Or.inr bad))
    | some x =>
      have hb : next.2.2.2 = false := Bool.eq_false_iff.mpr fun bad =>
        clear (p5_run97_hit t (f x) next (Or.inr bad) out tail)
      exact ih x next (p5r_step_circuit t q s valid _ step hb) (p5r_step_reads t q s valid audit _ step hb) tail

theorem p5r_step_grindSites (t : Tables) (q : GameSpec.Domain) (s : P5MState)
    (valid : p5r_CircuitValid t s) (sites : GrindWithin t s.1.circuit)
    (out : Option (GameSpec.Range q) × P5MState) (ran : out ∈ support ((p5_executeStep97 tgt) t q s)) :
    GrindWithin t out.2.1.circuit := by
  obtain ⟨s, d, b⟩ := s
  obtain ⟨b, bad⟩ := b
  obtain ⟨same, sound⟩ := valid
  change b = s.circuit.seen at same
  subst b
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [p5_executeStep97, mem_support_bind_iff, mem_support_pure_iff] at ran
    obtain ⟨_, _, rfl⟩ := ran; exact sites
  · by_cases room : s.remaining = 0
    · simp only [p5_executeStep97, room, if_true, mem_support_pure_iff] at ran
      subst out; exact sites
    · by_cases tag : tagOf q = 3
      · simp only [p5_executeStep97, room, if_false, tag, if_true, mem_support_bind_iff, mem_support_pure_iff] at ran
        obtain ⟨_, _, rfl⟩ := ran; exact sites
      · simp only [p5_executeStep97, room, tag, if_false, mem_support_bind_iff, mem_support_pure_iff] at ran
        obtain ⟨x, step, rfl⟩ := ran
        exact request_grindSites t q s.circuit sites x.1 (fixedRuns_support t.low t.residual _ _ x step)
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [p5_executeStep97, cap, if_true, mem_support_pure_iff] at ran
      subst out; exact sites
    · simp only [p5_executeStep97, cap, if_false, mem_support_bind_iff] at ran
      obtain ⟨row, _, step, opened, rest⟩ := ran
      have exposure := sign_grindSites t row.1 s.circuit bad sound sites step opened
      split at rest <;> rw [mem_support_pure_iff] at rest <;> subst out <;> exact exposure

theorem p5r_run_grindSites {α : Type} (t : Tables) (p : OracleComp GameSpec α) (s : P5MState)
    (valid : p5r_CircuitValid t s) (sites : GrindWithin t s.1.circuit)
    (out : Option α × P5MState) (ran : out ∈ support ((p5_executeRun97 tgt) t p s))
    (clear : ¬ p5_Hit97 t out.2) : GrindWithin t out.2.1.circuit := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [p5_executeRun97, construct_pure, mem_support_pure_iff] at ran
    subst out; exact sites
  | query_bind q f ih =>
    simp only [p5_executeRun97, construct_query_bind, mem_support_bind_iff] at ran
    obtain ⟨⟨response, next⟩, step, tail⟩ := ran
    have preserved := p5r_step_grindSites t q s valid sites _ step
    cases response with
    | none => rw [mem_support_pure_iff] at tail; subst out; exact preserved
    | some x =>
      have hb : next.2.2.2 = false := Bool.eq_false_iff.mpr fun bad =>
        clear (p5_run97_hit t (f x) next (Or.inr bad) out tail)
      exact ih x next (p5r_step_circuit t q s valid _ step hb) preserved tail

end P5Audit

/-! ### P5: the SALT97 exposure sites of the online run (`p5r_sites97`) -/

section P5Sites

open SecAdvance (Row)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {tgt : Nat → Nat}

attribute [local irreducible] SecTransfer.footprint SecTransfer.extend

/-- The raw cells of the exposure history: the digest tape, then the flagged cells of signed messages. -/
noncomputable def p5s_cells (s : TapeState97) : List (BitVec 256) := by
  classical
  exact s.1.digest0 ++ (Finset.univ.filter fun m : Message => (s.1.base.signed m).isSome).toList.filterMap
    fun m => (s.1.flags m).map fun xe => xe.2

def p5s_row (x : BitVec 256) : Row := ((0 : BitVec 256), fun _ => x)

noncomputable def p5s_tape (s : TapeState97) : List Row := (p5s_cells s).map p5s_row

theorem p5s_acceptedField_row (x : BitVec 256) (acc : hmsgAcceptT tgt x = true) :
    acceptedField tgt (p5s_row x) = some (decodeHMsg x) := by
  have hstop : SecAdvance.stop tgt (p5s_row x) = some 0 :=
    Salt97Laws.p5_stop_eq_of (p5s_row x) 0 (by positivity) acc (fun c hc => absurd hc (Nat.not_lt_zero _))
  simp only [acceptedField, hstop, Option.map_some]
  rfl

theorem p5s_filterMap_rows (l : List (BitVec 256)) (acc : ∀ x ∈ l, hmsgAcceptT tgt x = true) :
    (l.map p5s_row).filterMap (acceptedField tgt) = l.map decodeHMsg := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.filterMap_cons_some (p5s_acceptedField_row x (acc x (List.mem_cons_self ..))),
      ih (fun y hy => acc y (List.mem_cons_of_mem _ hy)), List.map_cons]

theorem p5s_hist (s : TapeState97) (acc : ∀ x ∈ p5s_cells s, hmsgAcceptT tgt x = true) :
    (signingHistory tgt) (p5s_tape s) = exposureHistory97 s := by
  unfold signingHistory p5s_tape
  rw [p5s_filterMap_rows _ acc]
  simp only [p5s_cells, exposureHistory97, installedEarly97, earlyHistory, List.map_append, List.map_filterMap,
    Option.map_map]
  rfl

theorem p5s_bgsAllowed_mono {a b : List HMsgDecoded} (sub : a ⊆ b) {x : Address} (h : BgsAllowed a x) :
    BgsAllowed b x := by
  rcases h with ⟨d, hd, rest⟩ | ⟨d, hd, rest⟩ | ⟨pos, ri, hri, ow, dep, p, h1, h2, h3, h4⟩ |
      ⟨pos, ri, hri, ow, dep, idx, st, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨d, sub hd, rest⟩
  · exact Or.inr (Or.inl ⟨d, sub hd, rest⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨pos, ri, hri, ow, dep, p, h1, h2, h3, fun y hy => BgsCover.knownList_mono sub (h4 y hy)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨pos, ri, hri, ow, dep, idx, st, h1, h2, h3, h4,
      fun y hy => BgsCover.knownList_mono sub (h5 y hy)⟩))

theorem p5s_sites_mono {T1 T2 : List Row} (sub : signingHistory tgt T1 ⊆ signingHistory tgt T2)
    {c : SecBlindGame.State Address}
    (h : SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) T1 a) c) :
    SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) T2 a) c := by
  intro a seen needed
  rcases h a seen needed with st | ht | lo | bg
  · exact Or.inl st
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr (Or.inl lo))
  · exact Or.inr (Or.inr (Or.inr (p5s_bgsAllowed_mono sub bg)))

theorem p5s_expo_mono (ts ts' : TapeState97) (d0 : ts'.1.digest0 = ts.1.digest0)
    (keep : ∀ m, (ts.1.base.signed m).isSome = true →
      (ts'.1.base.signed m).isSome = true ∧ ts'.1.flags m = ts.1.flags m) :
    exposureHistory97 ts ⊆ exposureHistory97 ts' := by
  classical
  intro v hv
  simp only [exposureHistory97, List.mem_append] at hv ⊢
  rcases hv with hv | hv
  · left; rw [d0]; exact hv
  · right
    simp only [installedEarly97, List.mem_filterMap, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv ⊢
    obtain ⟨m, hs, hf⟩ := hv
    obtain ⟨hs', hf'⟩ := keep m hs
    exact ⟨m, hs', by rw [hf']; exact hf⟩

/-- The online invariant of the sites traversal. -/
structure P5sInv (tgt : Nat → Nat) (ts : TapeState97) : Prop where
  tape : ∀ x ∈ ts.2, x ∈ ts.1.digest0
  digestAcc : ∀ x ∈ ts.1.digest0, hmsgAcceptT tgt x = true
  earlyAcc : ∀ x ∈ ts.1.early, hmsgAcceptT tgt x = true
  walkAcc : ∀ m u a, ts.1.walk m = some (u, a) → hmsgAcceptT tgt a = true
  flagAcc : ∀ m x e, ts.1.flags m = some (x, e) → hmsgAcceptT tgt e = true
  rows : ∀ m r, ts.1.base.signed m = some r → ∀ dd, acceptedField tgt r = some dd → dd ∈ exposureHistory97 ts

theorem P5sInv.cellsAcc {ts : TapeState97} (inv : P5sInv tgt ts) :
    ∀ x ∈ p5s_cells ts, hmsgAcceptT tgt x = true := by
  classical
  intro x hx
  simp only [p5s_cells, List.mem_append, List.mem_filterMap, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx
  rcases hx with hx | ⟨m, _, hf⟩
  · exact inv.digestAcc x hx
  · cases hfm : ts.1.flags m with
    | none => rw [hfm] at hf; cases hf
    | some xe =>
      rw [hfm] at hf
      obtain ⟨x', e⟩ := xe
      simp only [Option.map_some, Option.some.injEq] at hf
      subst hf
      exact inv.flagAcc m x' e hfm

/-! #### One flagged step on the online state -/

theorem p5s_cellStep (q : Query) (m : Message) (x : Salt) (u : SecAdvance.Row) (a : BitVec 256)
    (s1 : State97 Salt) (hua : s1.walk m = some (u, a))
    (out : BitVec 256 × State97 Salt) (ran : out ∈ support (cellStep97 tgt q m x (u, a) s1))
    (earlyAcc : ∀ x ∈ s1.early, hmsgAcceptT tgt x = true)
    (walkAcc : ∀ m u a, s1.walk m = some (u, a) → hmsgAcceptT tgt a = true)
    (flagAcc : ∀ m x e, s1.flags m = some (x, e) → hmsgAcceptT tgt e = true) :
    out.2.base.signed = s1.base.signed ∧ out.2.digest0 = s1.digest0 ∧ out.2.walk = s1.walk ∧
      (∀ m', s1.base.signed m' ≠ none → out.2.flags m' = s1.flags m') ∧
      (∀ x ∈ out.2.early, hmsgAcceptT tgt x = true) ∧
      (∀ m x e, out.2.flags m = some (x, e) → hmsgAcceptT tgt e = true) := by
  have fresh : ∀ (p : ProbComp (BitVec 256)), out ∈ support ((fun y => (y, cacheIt s1 q y)) <$> p) →
      out.2.base.signed = s1.base.signed ∧ out.2.digest0 = s1.digest0 ∧ out.2.walk = s1.walk ∧
      (∀ m', s1.base.signed m' ≠ none → out.2.flags m' = s1.flags m') ∧
      (∀ x ∈ out.2.early, hmsgAcceptT tgt x = true) ∧
      (∀ m x e, out.2.flags m = some (x, e) → hmsgAcceptT tgt e = true) := by
    intro p h; rw [support_map] at h; obtain ⟨y, _, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl, earlyAcc, flagAcc⟩
  have cached : ∀ y, out ∈ support (pure (y, cacheIt s1 q y) : ProbComp (BitVec 256 × State97 Salt)) →
      out.2.base.signed = s1.base.signed ∧ out.2.digest0 = s1.digest0 ∧ out.2.walk = s1.walk ∧
      (∀ m', s1.base.signed m' ≠ none → out.2.flags m' = s1.flags m') ∧
      (∀ x ∈ out.2.early, hmsgAcceptT tgt x = true) ∧
      (∀ m x e, out.2.flags m = some (x, e) → hmsgAcceptT tgt e = true) := by
    intro y h; simp only [support_pure, Set.mem_singleton_iff] at h; subst h
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl, earlyAcc, flagAcc⟩
  have flagged : ∀ e es, s1.base.signed m = none → hmsgAcceptT tgt e = true →
      (∀ y ∈ es, hmsgAcceptT tgt y = true) →
      out ∈ support (pure (e, flagIt s1 q m x e es) : ProbComp (BitVec 256 × State97 Salt)) →
      out.2.base.signed = s1.base.signed ∧ out.2.digest0 = s1.digest0 ∧ out.2.walk = s1.walk ∧
      (∀ m', s1.base.signed m' ≠ none → out.2.flags m' = s1.flags m') ∧
      (∀ x ∈ out.2.early, hmsgAcceptT tgt x = true) ∧
      (∀ m x e, out.2.flags m = some (x, e) → hmsgAcceptT tgt e = true) := by
    intro e es unsigned he hes h
    simp only [support_pure, Set.mem_singleton_iff] at h
    subst h
    refine ⟨rfl, rfl, rfl, fun m' hm' => ?_, hes, fun m'' x'' e'' hf => ?_⟩
    · have ne : m' ≠ m := by rintro rfl; exact hm' unsigned
      change Function.update s1.flags m (some (x, e)) m' = s1.flags m'
      rw [Function.update_of_ne ne]
    · change Function.update s1.flags m (some (x, e)) m'' = some (x'', e'') at hf
      by_cases hm : m'' = m
      · subst hm
        rw [Function.update_self] at hf
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
        exact he
      · rw [Function.update_of_ne hm] at hf
        exact flagAcc m'' x'' e'' hf
  unfold cellStep97 at ran
  cases hw : walkIdx u.1 x with
  | none => rw [hw] at ran; dsimp only at ran; exact fresh _ ran
  | some c =>
    rw [hw] at ran; dsimp only at ran
    cases hk : SecAdvance.stop tgt u with
    | none => rw [hk] at ran; dsimp only at ran; exact cached _ ran
    | some k =>
      rw [hk] at ran; dsimp only at ran
      by_cases h1 : c.val < k
      · rw [if_pos h1] at ran; exact cached _ ran
      · rw [if_neg h1] at ran
        by_cases h2 : c.val = k
        · rw [if_pos h2] at ran
          cases hsg : s1.base.signed m with
          | some r => rw [hsg] at ran; dsimp only at ran; exact fresh _ ran
          | none =>
            rw [hsg] at ran; dsimp only at ran
            cases hes : s1.early with
            | cons e es =>
              rw [hes] at ran; dsimp only at ran
              exact flagged e es hsg (earlyAcc e (by rw [hes]; exact List.mem_cons_self ..))
                (fun y hy => earlyAcc y (by rw [hes]; exact List.mem_cons_of_mem _ hy)) ran
            | nil =>
              rw [hes] at ran; dsimp only at ran
              exact flagged a [] hsg (walkAcc m u a hua) (fun y hy => by cases hy) ran
        · rw [if_neg h2] at ran; exact fresh _ ran

theorem p5s_raw97 (q : Query) (s : State97 Salt) (out : BitVec 256 × State97 Salt)
    (ran : out ∈ support (raw97 tgt q s))
    (earlyAcc : ∀ x ∈ s.early, hmsgAcceptT tgt x = true)
    (walkAcc : ∀ m u a, s.walk m = some (u, a) → hmsgAcceptT tgt a = true)
    (flagAcc : ∀ m x e, s.flags m = some (x, e) → hmsgAcceptT tgt e = true) :
    out.2.base.signed = s.base.signed ∧ out.2.digest0 = s.digest0 ∧
      (∀ m', s.base.signed m' ≠ none → out.2.flags m' = s.flags m') ∧
      (∀ x ∈ out.2.early, hmsgAcceptT tgt x = true) ∧
      (∀ m u a, out.2.walk m = some (u, a) → hmsgAcceptT tgt a = true) ∧
      (∀ m x e, out.2.flags m = some (x, e) → hmsgAcceptT tgt e = true) := by
  unfold raw97 at ran
  cases hc : s.base.cache q with
  | some y =>
    rw [hc] at ran
    simp only [support_pure, Set.mem_singleton_iff] at ran
    subst ran
    exact ⟨rfl, rfl, fun _ _ => rfl, earlyAcc, walkAcc, flagAcc⟩
  | none =>
    rw [hc] at ran
    dsimp only at ran
    cases hq : cellOf q with
    | none =>
      rw [hq] at ran
      dsimp only at ran
      rw [support_map] at ran
      obtain ⟨y, _, rfl⟩ := ran
      exact ⟨rfl, rfl, fun _ _ => rfl, earlyAcc, walkAcc, flagAcc⟩
    | some mx =>
      obtain ⟨m, x⟩ := mx
      rw [hq] at ran
      dsimp only at ran
      rw [mem_support_bind_iff] at ran
      obtain ⟨p, hts, ran⟩ := ran
      obtain ⟨hb, he, hf, -, hd0, -, hwp, hoth, hsame⟩ := Salt97Laws.p5_touch_fields s m p hts
      have walkAcc1 : ∀ m' u' a', p.2.walk m' = some (u', a') → hmsgAcceptT tgt a' = true := by
        cases hw : s.walk m with
        | some ua =>
          obtain rfl := hsame ua hw
          exact walkAcc
        | none =>
          unfold touch at hts
          rw [hw] at hts
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hts
          obtain ⟨u, -, a, ha, rfl⟩ := hts
          intro m' u' a' h'
          by_cases hm : m' = m
          · subst hm
            simp only [touchIt, Function.update_self, Option.some.injEq, Prod.mk.injEq] at h'
            obtain ⟨-, rfl⟩ := h'
            exact Salt97Laws.p5_drawAcc_acc a ha
          · simp only [touchIt, Function.update_of_ne hm] at h'
            exact walkAcc m' u' a' h'
      obtain ⟨⟨u, a⟩, s1⟩ := p
      change s1.walk m = some (u, a) at hwp
      change s1.base = s.base at hb
      change s1.early = s.early at he
      change s1.flags = s.flags at hf
      change s1.digest0 = s.digest0 at hd0
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := p5s_cellStep q m x u a s1 hwp out ran (by rw [he]; exact earlyAcc)
        walkAcc1 (by rw [hf]; exact flagAcc)
      refine ⟨c1.trans (by rw [hb]), c2.trans hd0, fun m' hm' => ?_, c5, fun m' u' a' h' => ?_, c6⟩
      · rw [c4 m' (by rw [hb]; exact hm'), hf]
      · rw [c3] at h'; exact walkAcc1 m' u' a' h'

/-- The cases of a first signing on the online state (general digest tape). -/
theorem p5s_signStep (m : Message) (t : List (BitVec 256)) (u : SecAdvance.Row) (a : BitVec 256)
    (s1 : State97 Salt) (out : SecAdvance.Row × State97 Salt × List (BitVec 256))
    (ran : out ∈ support (signStep97 tgt m t (u, a) s1)) :
    out.2.1 = installIt tgt s1 m out.1 ∧
      ((SecAdvance.stop tgt u = none ∧ out.1 = u ∧ out.2.2 = t) ∨
        (∃ k, SecAdvance.stop tgt u = some k ∧
          ((∃ x e, s1.flags m = some (x, e) ∧ out.1 = fillRow tgt u e ∧ out.2.2 = t) ∨
            (s1.flags m = none ∧ ∃ d ds, t = d :: ds ∧ out.1 = fillRow tgt u d ∧ out.2.2 = ds) ∨
            (s1.flags m = none ∧ t = [] ∧ out.1 = fillRow tgt u a ∧ out.2.2 = [])))) := by
  unfold signStep97 at ran
  cases hk : SecAdvance.stop tgt u with
  | none =>
    rw [hk] at ran
    simp only [support_pure, Set.mem_singleton_iff] at ran
    subst ran
    exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | some k =>
    rw [hk] at ran
    dsimp only at ran
    cases hfl : s1.flags m with
    | some xe =>
      obtain ⟨x, e⟩ := xe
      rw [hfl] at ran
      simp only [support_pure, Set.mem_singleton_iff] at ran
      subst ran
      exact ⟨rfl, Or.inr ⟨k, rfl, Or.inl ⟨x, e, rfl, rfl, rfl⟩⟩⟩
    | none =>
      rw [hfl] at ran
      dsimp only at ran
      cases t with
      | cons d ds =>
        dsimp only at ran
        simp only [support_pure, Set.mem_singleton_iff] at ran
        subst ran
        exact ⟨rfl, Or.inr ⟨k, rfl, Or.inr (Or.inl ⟨rfl, d, ds, rfl, rfl, rfl⟩)⟩⟩
      | nil =>
        dsimp only at ran
        simp only [support_pure, Set.mem_singleton_iff] at ran
        subst ran
        exact ⟨rfl, Or.inr ⟨k, rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩⟩

theorem p5s_installIt_fields (s1 : State97 Salt) (m : Message) (r : SecAdvance.Row) :
    (installIt tgt s1 m r).walk = s1.walk ∧ (installIt tgt s1 m r).flags = s1.flags ∧
      (installIt tgt s1 m r).early = s1.early ∧ (installIt tgt s1 m r).digest0 = s1.digest0 ∧
      (installIt tgt s1 m r).base.signed = Function.update s1.base.signed m (some r) := by
  cases s1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end P5Sites

/-! #### The sites traversal of the online run -/

section P5Sites2

open SecAdvance (Row)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {tgt : Nat → Nat}

attribute [local irreducible] SecTransfer.footprint SecTransfer.extend

theorem p5s_transport {ts ts' : TapeState97} (inv : P5sInv tgt ts) (inv' : P5sInv tgt ts')
    (sub : exposureHistory97 ts ⊆ exposureHistory97 ts') {c : SecBlindGame.State Address}
    (h : SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) (p5s_tape ts) a) c) :
    SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) (p5s_tape ts') a) c :=
  p5s_sites_mono (by rw [p5s_hist ts inv.cellsAcc, p5s_hist ts' inv'.cellsAcc]; exact sub) h

theorem p5s_fromTape {ts : TapeState97} (inv : P5sInv tgt ts) (r : Row)
    (h : ∀ dd, acceptedField tgt r = some dd → dd ∈ exposureHistory97 ts) :
    (FromTape tgt) (p5s_tape ts) r := by
  intro dd hdd
  rw [p5s_hist ts inv.cellsAcc]
  exact h dd hdd

theorem p5s_acceptedField_fill (u : SecAdvance.Row) (k : Nat) (hk : SecAdvance.stop tgt u = some k)
    (dval : BitVec 256) (hd : hmsgAcceptT tgt dval = true) :
    acceptedField tgt (fillRow tgt u dval) = some (decodeHMsg dval) := by
  obtain ⟨hs, hv⟩ := Salt97Laws.p5_stop_fillRow u k hk dval hd
  simp only [acceptedField, hs, Option.map_some, hv]

theorem p5s_acceptedField_none (u : SecAdvance.Row) (hk : SecAdvance.stop tgt u = none) :
    acceptedField tgt u = none := by
  simp only [acceptedField, hk, Option.map_none]

/-- One first-or-repeated signing on the online state. -/
theorem p5s_sign97 (ts : TapeState97) (inv : P5sInv tgt ts) (m : Message) (nonempty : ts.2 ≠ [])
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256)) (ran : out ∈ support (sign97 tgt ts.1 m ts.2)) :
    P5sInv tgt (out.2.1, out.2.2) ∧ exposureHistory97 ts ⊆ exposureHistory97 (out.2.1, out.2.2) ∧
      (∀ dd, acceptedField tgt out.1 = some dd → dd ∈ exposureHistory97 (out.2.1, out.2.2)) ∧
      ts.2.length ≤ out.2.2.length + 1 := by
  classical
  unfold sign97 at ran
  cases hsg : ts.1.base.signed m with
  | some r =>
    rw [hsg] at ran
    simp only [support_pure, Set.mem_singleton_iff] at ran
    subst ran
    exact ⟨inv, fun _ h => h, inv.rows m r hsg, Nat.le_succ _⟩
  | none =>
    rw [hsg] at ran
    dsimp only at ran
    rw [mem_support_bind_iff] at ran
    obtain ⟨p, hts, ran⟩ := ran
    obtain ⟨hb, he, hf, -, hd0, -, hwp, hoth, hsame⟩ := Salt97Laws.p5_touch_fields ts.1 m p hts
    have walkAcc1 : ∀ m' u' a', p.2.walk m' = some (u', a') → hmsgAcceptT tgt a' = true := by
      cases hw : ts.1.walk m with
      | some ua =>
        obtain rfl := hsame ua hw
        exact inv.walkAcc
      | none =>
        unfold touch at hts
        rw [hw] at hts
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hts
        obtain ⟨u, -, a, ha, rfl⟩ := hts
        intro m' u' a' h'
        by_cases hm : m' = m
        · subst hm
          simp only [touchIt, Function.update_self, Option.some.injEq, Prod.mk.injEq] at h'
          obtain ⟨-, rfl⟩ := h'
          exact Salt97Laws.p5_drawAcc_acc a ha
        · simp only [touchIt, Function.update_of_ne hm] at h'
          exact inv.walkAcc m' u' a' h'
    obtain ⟨⟨u, a⟩, s1⟩ := p
    change s1.walk m = some (u, a) at hwp
    change s1.base = ts.1.base at hb
    change s1.early = ts.1.early at he
    change s1.flags = ts.1.flags at hf
    change s1.digest0 = ts.1.digest0 at hd0
    change ∀ m', m' ≠ m → s1.walk m' = ts.1.walk m' at hoth
    have ha : hmsgAcceptT tgt a = true := walkAcc1 m u a hwp
    obtain ⟨hinst, cases⟩ := p5s_signStep m ts.2 u a s1 out ran
    obtain ⟨fw, ff, fe, fd, fs⟩ := p5s_installIt_fields (tgt := tgt) s1 m out.1
    rw [← hinst] at fw ff fe fd fs
    -- the new state keeps digest0 / flags / early, adds m's row, keeps the walk
    have keep : ∀ m', (ts.1.base.signed m').isSome = true →
        (out.2.1.base.signed m').isSome = true ∧ out.2.1.flags m' = ts.1.flags m' := by
      intro m' hm'
      have ne : m' ≠ m := by rintro rfl; rw [hsg] at hm'; cases hm'
      refine ⟨?_, by rw [ff, hf]⟩
      rw [fs, Function.update_of_ne ne, hb]; exact hm'
    have expo : exposureHistory97 ts ⊆ exposureHistory97 (out.2.1, out.2.2) :=
      p5s_expo_mono ts (out.2.1, out.2.2) (by change out.2.1.digest0 = _; rw [fd, hd0]) keep
    have signedNow : out.2.1.base.signed m = some out.1 := by rw [fs, Function.update_self]
    -- the accepted field of the new row is in the new exposure history
    have field : ∀ dd, acceptedField tgt out.1 = some dd → dd ∈ exposureHistory97 (out.2.1, out.2.2) := by
      intro dd hdd
      rcases cases with ⟨hk, hrow, -⟩ | ⟨k, hk, ⟨x, e, hfm, hrow, -⟩ | ⟨-, d, ds, ht, hrow, -⟩ | ⟨-, ht, -⟩⟩
      · rw [hrow, p5s_acceptedField_none u hk] at hdd; cases hdd
      · have heAcc : hmsgAcceptT tgt e = true := inv.flagAcc m x e (by rw [← hf]; exact hfm)
        rw [hrow, p5s_acceptedField_fill u k hk e heAcc] at hdd
        obtain rfl := Option.some.inj hdd
        simp only [exposureHistory97, List.mem_append]
        right
        simp only [installedEarly97, List.mem_filterMap, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨m, by rw [signedNow]; rfl, ?_⟩
        change (out.2.1.flags m).map (fun xe => decodeHMsg xe.2) = some (decodeHMsg e)
        rw [ff, hfm]; rfl
      · have hdmem : d ∈ ts.1.digest0 := inv.tape d (by rw [ht]; exact List.mem_cons_self ..)
        rw [hrow, p5s_acceptedField_fill u k hk d (inv.digestAcc d hdmem)] at hdd
        obtain rfl := Option.some.inj hdd
        simp only [exposureHistory97, List.mem_append, earlyHistory]
        left
        change decodeHMsg d ∈ out.2.1.digest0.map decodeHMsg
        rw [fd, hd0]
        exact List.mem_map_of_mem hdmem
      · exact absurd ht nonempty
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, expo, field, ?_⟩
    · intro x hx
      change x ∈ out.2.1.digest0
      rw [fd, hd0]
      rcases cases with ⟨-, -, ht⟩ | ⟨k, -, ⟨-, -, -, -, ht⟩ | ⟨-, d, ds, ht0, -, ht⟩ | ⟨-, ht0, -, ht⟩⟩
      · rw [ht] at hx; exact inv.tape x hx
      · rw [ht] at hx; exact inv.tape x hx
      · rw [ht] at hx; exact inv.tape x (by rw [ht0]; exact List.mem_cons_of_mem _ hx)
      · rw [ht] at hx; cases hx
    · intro x hx
      change x ∈ out.2.1.digest0 at hx
      rw [fd, hd0] at hx
      exact inv.digestAcc x hx
    · intro x hx
      change x ∈ out.2.1.early at hx
      rw [fe, he] at hx
      exact inv.earlyAcc x hx
    · intro m' u' a' h'
      change out.2.1.walk m' = some (u', a') at h'
      rw [fw] at h'
      exact walkAcc1 m' u' a' h'
    · intro m' x' e' h'
      change out.2.1.flags m' = some (x', e') at h'
      rw [ff, hf] at h'
      exact inv.flagAcc m' x' e' h'
    · intro m' r hr dd hdd
      change out.2.1.base.signed m' = some r at hr
      by_cases hm : m' = m
      · subst hm
        rw [signedNow] at hr
        obtain rfl := Option.some.inj hr
        exact field dd hdd
      · rw [fs, Function.update_of_ne hm, hb] at hr
        exact expo (inv.rows m' r hr dd hdd)
    · rcases cases with ⟨-, -, ht⟩ | ⟨k, -, ⟨-, -, -, -, ht⟩ | ⟨-, d, ds, ht0, -, ht⟩ | ⟨-, ht0, -, ht⟩⟩
      · rw [ht]; exact Nat.le_succ _
      · rw [ht]; exact Nat.le_succ _
      · rw [ht0, ht]; simp
      · exact absurd ht0 nonempty

end P5Sites2

/-! #### The observe step, the traversal and `p5r_sites97` -/

section P5Sites3

open SecAdvance (Row)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {tgt : Nat → Nat}

attribute [local irreducible] SecTransfer.footprint SecTransfer.extend

theorem p5s_sampleEarly_acc {n : Nat} {es : List (BitVec 256)} (h : es ∈ support (sampleEarly tgt n)) :
    ∀ x ∈ es, hmsgAcceptT tgt x = true := by
  induction n generalizing es with
  | zero =>
    simp only [sampleEarly, support_pure, Set.mem_singleton_iff] at h
    subst h; intro x hx; cases hx
  | succ n ih =>
    simp only [sampleEarly, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨e, he, es', hes', rfl⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Salt97Laws.p5_drawAcc_acc x he
    · exact ih hes' x hx

open private monitor_runs_support from ShrincsGolfCandidate.F5_2871.SecFinishBgs in
theorem p5s_observeStep (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (history : List HMsgDecoded) (q : GameSpec.Domain) (s : BlindGameState) (seen : BindingState)
    (ts : TapeState97) (inv : P5sInv tgt ts) (room : LIFETIME ≤ ts.2.length + s.log.length)
    (sites : SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) (p5s_tape ts) a) s.circuit)
    (out : Observed97 ((Option (GameSpec.Range q) × BlindGameState) × BindingState))
    (ran : out ∈ support ((observe97 tgt) history (tapeBlindRun g ((blindStep tgt) hi q s) seen) ts)) :
    P5sInv tgt out.state ∧
      SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) (p5s_tape out.state) a)
        out.value.1.2.circuit ∧
      (out.value.1.1.isSome = true → LIFETIME ≤ out.state.2.length + out.value.1.2.log.length) := by
  have observeLeft {α : Type} (r : SecAdvance.TapeSpec.Domain) (f : SecAdvance.TapeSpec.Range r → α) :
      ∀ o ∈ support ((observe97 tgt) history
        (tapeBlindRun g (f <$> (liftM (BlindGameSpec.query (.inl r)) : OracleComp BlindGameSpec _)) seen) ts),
        ∃ step ∈ support ((step97 tgt) r ts), o.value = (f step.1, seen) ∧ o.state = step.2 := by
    intro o ho
    rw [tapeBlindRun_map, tapeBlindRun_left, observe97_map_value, observe97_map_value, observe97_query] at ho
    simp only [Functor.map_map, support_map] at ho
    obtain ⟨step, hstep, rfl⟩ := ho
    exact ⟨step, hstep, rfl, rfl⟩
  have observeLift {α β : Type} (p : OracleComp (BlindCore.Blind Address) α) (f : α → β)
      (initial : BindingState) (tape : TapeState97) :
      ∀ o ∈ support ((observe97 tgt) history (tapeBlindRun g (f <$> liftBlind p) initial) tape),
        ∃ x ∈ support ((simulateQ (BlindCore.monitor g) p).run initial),
          o.value = (f x.1, x.2) ∧ o.state = tape := by
    intro o ho
    rw [tapeBlindRun_map, tapeBlindRun_liftBlind, observe97_map_value, observe97_coins] at ho
    simp only [Functor.map_map, support_map] at ho
    obtain ⟨x, hx, rfl⟩ := ho
    exact ⟨x, hx, rfl, rfl⟩
  rcases q with (⟨coin | q⟩ | msg)
  · obtain ⟨step, hstep, value, state⟩ := observeLeft (.inl (.inl coin)) (fun x => (some x, s)) out
      (by rw [map_eq_pure_bind]; exact ran)
    have hs : step.2 = ts := by
      simp only [step97] at hstep
      rw [support_map] at hstep
      obtain ⟨z, hz, rfl⟩ := hstep
      simp only [programmed97, StateT.run, support_map] at hz
      obtain ⟨y, _, rfl⟩ := hz
      rfl
    rw [value, state, hs]
    exact ⟨inv, sites, fun _ => room⟩
  · by_cases hroom : s.remaining = 0
    · simp only [blindStep, hroom, if_true, tapeBlindRun_pure, observe97_pure, mem_support_pure_iff] at ran
      subst out; exact ⟨inv, sites, fun _ => room⟩
    let next : BlindGameState := {s with remaining := s.remaining - 1, trace := q :: s.trace}
    by_cases tag : tagOf q = 3
    · obtain ⟨step, hstep, value, state⟩ := observeLeft (.inl (.inr q)) (fun x => (some x, next)) out
        (by rw [map_eq_pure_bind]; simp only [blindStep, hroom, if_false, tag, if_true] at ran; exact ran)
      simp only [step97] at hstep
      rw [support_map] at hstep
      obtain ⟨x, hx, rfl⟩ := hstep
      simp only [programmed97, tag, if_true] at hx
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := p5s_raw97 q ts.1 x hx inv.earlyAcc inv.walkAcc inv.flagAcc
      have keep : ∀ m, (ts.1.base.signed m).isSome = true →
          ((x.2, ts.2).1.base.signed m).isSome = true ∧ (x.2, ts.2).1.flags m = ts.1.flags m := by
        intro m hm
        refine ⟨by change (x.2.base.signed m).isSome = true; rw [r1]; exact hm, ?_⟩
        exact r3 m (by intro h; rw [h] at hm; cases hm)
      have expo := p5s_expo_mono ts (x.2, ts.2) r2 keep
      have inv' : P5sInv tgt (x.2, ts.2) := by
        refine ⟨fun y hy => ?_, fun y hy => inv.digestAcc y (by rw [← r2]; exact hy), r4, r5, r6,
          fun m r hr dd hdd => expo (inv.rows m r (by rw [← r1]; exact hr) dd hdd)⟩
        change y ∈ x.2.digest0
        rw [r2]; exact inv.tape y hy
      rw [value, state]
      exact ⟨inv', p5s_transport inv inv' expo sites, fun _ => room⟩
    · let f' := fun x : BitVec 256 × SecBlindGame.State Address => (some x.1, {next with circuit := x.2})
      obtain ⟨x, hx, value, state⟩ := observeLift (SecBlindGame.request decode hi q s.circuit) f' seen ts out
        (by simpa only [blindStep, hroom, tag, if_false, f', next, map_eq_pure_bind] using ran)
      have read := monitor_runs_support g (SecBlindGame.request decode hi q s.circuit) seen x hx
      rw [value, state]
      exact ⟨inv, request_tapeSites (p5s_tape ts) hi q s.circuit sites x.1 read, fun _ => room⟩
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, tapeBlindRun_pure, observe97_pure, mem_support_pure_iff] at ran
      subst out; exact ⟨inv, sites, fun _ => room⟩
    simp only [blindStep, cap, if_false, tapeBlindRun_bind] at ran
    rw [observe97_bind, mem_support_bind_iff] at ran
    obtain ⟨head, headRun, tailRun⟩ := ran
    have headMapped : id <$> (liftM (BlindGameSpec.query (.inl (.inr msg))) :
        OracleComp BlindGameSpec Row) = liftM (BlindGameSpec.query (.inl (.inr msg))) := id_map' _
    obtain ⟨step, hstep, headValue, headState⟩ := observeLeft (.inr msg) id head (by rw [headMapped]; exact headRun)
    change step ∈ support (sign97 tgt ts.1 msg ts.2) at hstep
    have nonempty : ts.2 ≠ [] := by
      intro h; rw [h] at room; simp only [List.length_nil, Nat.zero_add] at room; exact cap room
    obtain ⟨inv', expo, field, len⟩ := p5s_sign97 ts inv msg nonempty step hstep
    rw [support_map] at tailRun
    obtain ⟨tail, tailRun, rfl⟩ := tailRun
    let f : Option (Bytes SIG_BYTES) × Nat × SecBlindGame.State Address →
        Option (GameSpec.Range (.inr msg)) × BlindGameState := fun x =>
      if x.2.1 > s.remaining then (none, {s with circuit := x.2.2})
      else
        let next : BlindGameState := {s with
          circuit := x.2.2
          remaining := s.remaining - x.2.1
          log := ⟨msg, x.1⟩ :: s.log }
        (some x.1, next)
    obtain ⟨⟨⟨reply, cost, circuit⟩, flag⟩, xr, tailValue, tailState⟩ :=
      observeLift ((openSign tgt) head.value.1 s.circuit) f head.value.2 head.state tail
        (by simp only [map_eq_pure_bind, tapeBlindRun_bind, f, apply_ite]
            simpa only [apply_ite, ite_apply, tapeBlindRun_pure] using tailRun)
    have read := monitor_runs_support g ((openSign tgt) head.value.1 s.circuit) head.value.2
      ((reply, cost, circuit), flag) xr
    rw [headValue] at read
    have stateEq : (merge97 head tail).state = (step.2.1, step.2.2) := by
      change tail.state = _
      rw [tailState, headState]
    have sites' := p5s_transport inv inv' expo sites
    have exposed := sign_tapeSites (p5s_tape (step.2.1, step.2.2)) step.1 (p5s_fromTape inv' step.1 field)
      s.circuit sites' (reply, cost, circuit) read
    refine ⟨by rw [stateEq]; exact inv', ?_, ?_⟩
    · rw [stateEq]
      change SecBlindGame.Within _ tail.value.1.2.circuit
      rw [tailValue]
      by_cases costly : cost > s.remaining
      · simpa only [f, costly, if_true] using exposed
      · simpa only [f, costly, if_false] using exposed
    · intro some
      rw [stateEq]
      change LIFETIME ≤ step.2.2.length + tail.value.1.2.log.length
      change tail.value.1.1.isSome = true at some
      rw [tailValue] at some ⊢
      by_cases costly : cost > s.remaining
      · simp only [f, costly, if_true, Option.isSome_none] at some; cases some
      · simp only [f, costly, if_false, List.length_cons]
        omega

theorem p5s_traverse {α : Type} (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (history : List HMsgDecoded) (p : OracleComp GameSpec α) (s : BlindGameState) (seen : BindingState)
    (ts : TapeState97) (inv : P5sInv tgt ts) (room : LIFETIME ≤ ts.2.length + s.log.length)
    (sites : SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) (p5s_tape ts) a) s.circuit)
    (out : Observed97 ((Option α × BlindGameState) × BindingState))
    (ran : out ∈ support ((observe97 tgt) history (tapeBlindRun g ((blindRun tgt) hi p s) seen) ts)) :
    P5sInv tgt out.state ∧
      SecBlindGame.Within (fun a => BoundedSite a → (TapeSites tgt) (p5s_tape out.state) a)
        out.value.1.2.circuit := by
  induction p using OracleComp.inductionOn generalizing s seen ts out with
  | pure x =>
    simp only [blindRun, construct_pure, tapeBlindRun_pure, observe97_pure, mem_support_pure_iff] at ran
    subst out; exact ⟨inv, sites⟩
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, tapeBlindRun_bind] at ran
    rw [observe97_bind, mem_support_bind_iff] at ran
    obtain ⟨step, stepRan, ran⟩ := ran
    rw [support_map] at ran
    obtain ⟨tail, tailRan, rfl⟩ := ran
    obtain ⟨inv', opened, next⟩ := p5s_observeStep g hi history q s seen ts inv room sites step stepRan
    cases answer : step.value.1.1 with
    | none =>
      simp only [answer, tapeBlindRun_pure, observe97_pure, mem_support_pure_iff] at tailRan
      subst tail; exact ⟨inv', opened⟩
    | some x =>
      simp only [answer] at tailRan
      exact ih x _ _ _ inv' (next (by rw [answer]; rfl)) opened tail tailRan

end P5Sites3

/-! #### Part B interface (the audits, counterpart of `TerminalAudit`) and the assembly of `terminal_replay97` -/

section P5Replay4

open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlanting (Circuit Words structuredQueries)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

attribute [local irreducible] SecTransfer.footprint SecTransfer.extend

attribute [local irreducible] observedWithKey97 sampleObservedWorld97 sampleObservedGame97 in
/-- **The SALT97 exposure sites** (the one SALT97-specific point of part B): the BGS sites of the final circuit are
allowed by the exposure history (digest tape + installed early cells), presented as a signing tape. -/
theorem p5r_sites97 (a : F5Adversary) (Q : Nat) (z : ObservedWorld97 × SecretKey) (t : Tables)
    (d e : List (BitVec 256)) (low : t.low = z.1.2.1) (high : t.high = z.1.2.2)
    (hd : d ∈ support (sampleEarly (tableTgt t.low) LIFETIME))
    (he : e ∈ support (sampleEarly (tableTgt t.low) Salt97.EARLY_CAP))
    (online : z.1.1 ∈ support ((observe97 (tableTgt t.low)) (capHistory d e) (tapeBlindGame t.low t.high a Q)
      (init97 d e, d)))
    (noFlagLoss : ¬ observedFlagLoss97 Salt97Laws.coverF z) :
    ∃ tape : List Row, (signingHistory (tableTgt t.low)) tape = exposureHistory97 z.1.1.state ∧
      SecBlindGame.Within (fun a => BoundedSite a → (TapeSites (tableTgt t.low)) tape a)
        z.1.1.value.1.2.circuit := by
  have online' := online
  simp only [tapeBlindGame, blindGame, tapeBlindRun_bind] at online'
  rw [observe97_bind, mem_support_bind_iff] at online'
  obtain ⟨head, headRan, tailRan⟩ := online'
  rw [tapeBlindRun_liftBlind, observe97_coins, support_map] at headRan
  obtain ⟨v, revealed, rfl⟩ := headRan
  rw [startReveals_monitor, mem_support_pure_iff] at revealed
  subst revealed
  rw [support_map] at tailRan
  obtain ⟨tail, ran, heq⟩ := tailRan
  dsimp only at ran
  rw [tgtOfNodes_table] at ran
  have dAcc := p5s_sampleEarly_acc hd
  have eAcc := p5s_sampleEarly_acc he
  have inv0 : P5sInv (tableTgt t.low) (init97 d e, d) :=
    ⟨fun x hx => hx, dAcc, eAcc, fun m u a h => by simp [init97] at h, fun m x e h => by simp [init97] at h,
      fun m r h => by simp [init97, SecAdvance.initial] at h⟩
  have room0 : LIFETIME ≤ (init97 d e, d).2.length +
      (⟨⟨startSeen (t.low keygenRoot) (t.low (topSite7 0)) (t.low (topSite7 1)), ∅⟩, Q - KEYGEN_CALLS, [], []⟩ :
        BlindGameState).log.length := by
    change LIFETIME ≤ d.length + 0
    rw [sampleEarly_length _ hd]
    exact Nat.le_add_right _ _
  obtain ⟨invEnd, sitesEnd⟩ := p5s_traverse t.low t.high (capHistory d e) _ _ _ (init97 d e, d) inv0 room0
    (fun a seen _ => Or.inl (startSite_of_seen seen)) tail ran
  refine ⟨p5s_tape tail.state, ?_, ?_⟩
  · rw [← heq]; exact p5s_hist tail.state invEnd.cellsAcc
  · rw [← heq]; exact sitesEnd

attribute [local irreducible] observedWithKey97 sampleObservedWorld97 sampleObservedGame97 in
open private plantedHash final_verification_audit final_bgs_audit from ShrincsGolfCandidate.F5_2871.SecFinish in
open private coherent_reveal from ShrincsGolfCandidate.F5_2871.SecBlindGame in
/-- **Part B** (the audits of a replayed forgery; counterpart of F5's `TerminalAudit`, with the BGS exposure against
`exposureHistory97`). -/
theorem p5r_audit (layout : Layout) (image : Program → Riscv.Image) (a : F5Adversary) (Q : Nat)
    (z : ObservedWorld97 × SecretKey) (run : z ∈ support (observedWithKey97 a Q))
    (t : Tables) (d e : List (BitVec 256)) (f : Forgery F5Sizes) (out : Option GameOutput × P5MState)
    (key : t.key = z.2) (low : t.low = z.1.2.1) (high : t.high = z.1.2.2)
    (table : t.queries = commonQueries layout image a (residualFootprint97 a Q))
    (hd : d ∈ support (sampleEarly (tableTgt t.low) LIFETIME))
    (he : e ∈ support (sampleEarly (tableTgt t.low) Salt97.EARLY_CAP))
    (online : z.1.1 ∈ support ((observe97 (tableTgt t.low)) (capHistory d e) (tapeBlindGame t.low t.high a Q)
      (init97 d e, d)))
    (real : out ∈ support ((p5_executeGame97 (tableTgt t.low)) t a Q))
    (o1 : out.1 = z.1.1.value.1.1) (o2 : out.2.1 = z.1.1.value.1.2) (o3 : out.2.2.2 = z.1.1.value.2)
    (o4 : out.2.2.1.base = z.1.1.state.1.base)
    (frames : FrameAudit t z.1.1.value.1.2)
    (coherent : SecBlindGame.Coherent decode t.low t.residual z.1.1.value.1.2.circuit)
    (noKey : ¬ observedKey97 z) (noBinding : ¬ bindingFlag97 z) (noWots : ¬ observedWots97 z)
    (noCoverage : ¬ observedCoverage97 z) (noFlagLoss : ¬ observedFlagLoss97 Salt97Laws.coverF z) :
    let h := signedHash t.base t.key z.1.1.state.1.base
    let sig := WireCodec.decodeSig f.signature
    verifyStructF h (keygenF h t.key) f.message sig = true →
    queryTrace h (SecFinalTransfer.verifyOracle f.message (keygenF h t.key) sig) ⊆ observedTrace97 z →
    (∀ e ∈ z.1.1.value.1.2.log, e.2 = (signStructF h t.key e.1).map WireCodec.encodeSig) →
    Extraction.VerificationAudit h t.key f.message sig ∧
      Extraction.BgsExposureAudit h (skSeedOf t.key) (exposureHistory97 z.1.1.state)
        (Extraction.decipher h f.message sig) sig := by
  intro h sig accepted reads logged
  have clear : ¬ p5_Hit97 t out.2 := by
    rintro (⟨q, mem, secret⟩ | bad)
    · apply noKey
      rw [o2] at mem
      rw [key] at secret
      exact ⟨q, mem, secret⟩
    · apply noBinding
      rw [o3] at bad
      exact bad
  let s0 := startState t.low Q
  let start : P5MState := (s0, init97 [] [], (s0.circuit.seen, false))
  have startValid : p5r_CircuitValid t start := ⟨rfl, coherent_reveal (coherent_reveal (coherent_reveal
      (SecBlindGame.initial_coherent decode t.low t.residual) keygenRoot) (topSite7 0)) (topSite7 1)⟩
  have startDV : P5rDV (tableTgt t.low) t start :=
    ⟨⟨∅, p5_inv_init t, fun q _ => QueryCache.empty_apply q⟩, SecAdvance.initial_coherent,
      fun q _ => QueryCache.empty_apply q, fun e mem => by simp [start, s0, startState] at mem⟩
  have covers : QueryCover t.queries (queryGame a (packNode16 (merkleWords (t.low keygenRoot)))) := by
    rw [table]; exact game_in_common layout image a _ _
  have real' : out ∈ support ((p5_executeRun97 (tableTgt t.low)) t
      (queryGame a (packNode16 (merkleWords (t.low keygenRoot)))) start) := real
  obtain ⟨dv, -⟩ := p5r_run_dv t _ start startValid startDV covers out real' clear
  obtain ⟨words, replay⟩ := p5r_plantedHash_of_run t out.2 dv
  have replay' : plantedHash t words = h := by rw [replay, o4]
  have readAudit := p5r_run_reads t _ start startValid (by intro q mem; cases mem) out real' clear
  have grinds := p5r_run_grindSites t _ start startValid
    (fun a seen _ => Or.inl (startSite_of_seen seen)) out real' clear
  obtain ⟨tape, hist, sites⟩ := p5r_sites97 a Q z t d e low high hd he online noFlagLoss
  let z5 : ObservedWorld × SecretKey :=
    ((⟨⟨z.1.1.value, (z.1.1.state.1.base, []), z.1.1.calls, z.1.1.hit⟩, false⟩, z.1.2.1, z.1.2.2), z.2)
  rw [← replay'] at accepted reads ⊢
  have verification := final_verification_audit z5 t words replay' low frames coherent noWots
    (by rw [← o2]; exact readAudit) (by rw [← o2]; exact grinds) f.message sig accepted reads
  refine ⟨verification, ?_⟩
  have exposure := final_bgs_audit z5 t words tape f.message sig (by rw [← o2]; exact readAudit) sites accepted
    verification reads
  rw [hist] at exposure
  exact exposure

end P5Replay4

open private coherent_reveal from ShrincsGolfCandidate.F5_2871.SecBlindGame

attribute [local irreducible] SecTransfer.footprint SecTransfer.extend observedWithKey97 sampleObservedWorld97
  sampleObservedGame97

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- **Parts A + B.** A won forgery with no key, flag-loss, binding, WOTS or coverage event replays and audits. -/
theorem terminal_replay97 (layout : Layout) (image : Program → Riscv.Image) (a : F5Adversary) (Q : Nat)
    (enough : KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127)
    (z : ObservedWorld97 × SecretKey) (run : z ∈ support (observedWithKey97 a Q))
    (noKey : ¬ observedKey97 z) (noFlagLoss : ¬ observedFlagLoss97 Salt97Laws.coverF z)
    (noBinding : ¬ bindingFlag97 z) (noWots : ¬ observedWots97 z) (noCoverage : ¬ observedCoverage97 z)
    (f : Forgery F5Sizes) (returned : z.1.1.value.1.1 = some (some f, true))
    (fresh : ¬ z.1.1.value.1.2.log.Contains f.message f.signature) :
    ∃ (d e : List (BitVec 256)) (base : Hash) (sk : SecretKey) (s : Sig),
      d ∈ support (sampleEarly (tableTgt z.1.2.1) LIFETIME) ∧
      e ∈ support (sampleEarly (tableTgt z.1.2.1) Salt97.EARLY_CAP) ∧
      z.1.1 ∈ support ((observe97 (tableTgt z.1.2.1)) (capHistory d e) (tapeBlindGame z.1.2.1 z.1.2.2 a Q)
        (init97 d e, d)) ∧
      tableTgt z.1.2.1 = gcTgtF base (skSeedOf sk) ∧
      WireCodec.encodeSig s = f.signature ∧ GcCleared s ∧
      reqHMsgFolded s.salt f.message ∈ z.1.1.calls ∧
      (∀ m r, z.1.1.state.1.base.signed m = some r → ∃ e ∈ z.1.1.value.1.2.log, e.1 = m) ∧
      (let h := signedHash base sk z.1.1.state.1.base;
        verifyStructF h (keygenF h sk) f.message s = true ∧
          Extraction.VerificationAudit h sk f.message s ∧
          Extraction.BgsExposureAudit h (skSeedOf sk) (exposureHistory97 z.1.1.state)
            (Extraction.decipher h f.message s) s ∧
          ∀ e ∈ z.1.1.value.1.2.log, e.2 = (signStructF h sk e.1).map WireCodec.encodeSig) := by
  obtain ⟨t, d, e, key, low, high, table, hd, he, online, fixed⟩ := p5r_witness layout image a Q z run
  obtain ⟨out, real, o1, o2, o3, o4⟩ := p5r_exec_of_fixed t a Q z.1.1 fixed
  have clear : ¬ p5_Hit97 t out.2 := by
    rintro (⟨q, mem, secret⟩ | bad)
    · apply noKey
      rw [o2] at mem
      rw [key] at secret
      exact ⟨q, mem, secret⟩
    · apply noBinding
      rw [o3] at bad
      exact bad
  let s0 := startState t.low Q
  let start : P5MState := (s0, init97 [] [], (s0.circuit.seen, false))
  have startValid : p5r_CircuitValid t start := ⟨rfl, coherent_reveal (coherent_reveal (coherent_reveal
      (SecBlindGame.initial_coherent decode t.low t.residual) keygenRoot) (topSite7 0)) (topSite7 1)⟩
  have startDV : P5rDV (tableTgt t.low) t start :=
    ⟨⟨∅, p5_inv_init t, fun q _ => QueryCache.empty_apply q⟩, SecAdvance.initial_coherent,
      fun q _ => QueryCache.empty_apply q, fun e mem => by simp [start, s0, startState] at mem⟩
  have startSL : P5rSL start := fun m r h => by simp [start, init97, SecAdvance.initial] at h
  have covers : QueryCover t.queries (queryGame a (packNode16 (merkleWords (t.low keygenRoot)))) := by
    rw [table]; exact game_in_common layout image a _ _
  have real' : out ∈ support ((p5_executeRun97 (tableTgt t.low)) t
      (queryGame a (packNode16 (merkleWords (t.low keygenRoot)))) start) := real
  obtain ⟨dv, sl⟩ := p5r_run_dv t _ start startValid startDV covers out real' clear
  have valid := p5r_run_circuit t _ start startValid out real' clear
  have framesOut := p5r_run_frames t _ start startValid (by intro q mem; cases mem) out real' clear
  obtain ⟨accepted, reads⟩ := p5r_game_verify t a Q out real clear f (by rw [o1]; exact returned)
  have htgt : tableTgt t.low = gcTgtF t.base (skSeedOf t.key) :=
    (gcTgtF_seededReference t.queries t.all t.key t.seeds t.rows t.ordinary).symm
  obtain ⟨eq, logged⟩ := fixedGame_keygen_logged (tgt := tableTgt t.low) t
    (out.2.1, out.2.2.1.base, out.2.2.2, false) ⟨dv.coherent, dv.inside, dv.logged⟩ htgt
  let h := signedHash t.base t.key z.1.1.state.1.base
  let pk := packNode16 (merkleWords (t.low keygenRoot))
  let sig := WireCodec.decodeSig f.signature
  have eq' : keygenF h t.key = pk := by
    have e0 : keygenF (signedHash t.base t.key out.2.2.1.base) t.key = pk := eq
    rw [o4] at e0; exact e0
  have accepted' : evalWithAnswerFn h (SecFinalTransfer.verifyOracle f.message pk sig) = true := by
    have e0 : evalWithAnswerFn (signedHash t.base t.key out.2.2.1.base)
        (SecFinalTransfer.verifyOracle f.message pk sig) = true := accepted
    rw [o4] at e0; exact e0
  have reads' : queryTrace h (SecFinalTransfer.verifyOracle f.message pk sig) ⊆ z.1.1.value.1.2.trace := by
    have e0 : queryTrace (signedHash t.base t.key out.2.2.1.base)
        (SecFinalTransfer.verifyOracle f.message pk sig) ⊆ out.2.1.trace := reads
    rw [o4, o2] at e0; exact e0
  have logged' : ∀ e ∈ z.1.1.value.1.2.log, e.2 = (signStructF h t.key e.1).map WireCodec.encodeSig := by
    have e0 : ∀ e ∈ out.2.1.log, e.2 =
        (signStructF (signedHash t.base t.key out.2.2.1.base) t.key e.1).map WireCodec.encodeSig := logged
    rw [o4, o2] at e0; exact e0
  rw [← eq', SecFinalTransfer.eval_verifyOracle] at accepted'
  rw [← eq'] at reads'
  have hv : sig.validTail = true := (Extraction.verification_path _ t.key f.message sig accepted').1
  obtain ⟨verification, exposure⟩ := p5r_audit layout image a Q z run t d e f out key low high table hd he
    online real o1 o2 o3 o4 (by rw [← o2]; exact framesOut) (by rw [← o2]; exact valid.2)
    noKey noBinding noWots noCoverage noFlagLoss accepted' reads' logged'
  refine ⟨d, e, t.base, t.key, sig, by rw [← low]; exact hd, by rw [← low]; exact he,
    by rw [← low, ← high]; exact online, by rw [← low]; exact htgt, WireCodec.encode_decode f.signature hv,
    WireCodec.decode_gc f.signature, ?_, ?_, ⟨accepted', verification, exposure, logged'⟩⟩
  · have read := reads' (verifyOracle_hmsg_read _ _ _ _ hv)
    have trace := observe97_blindGame_trace (tgt := tableTgt z.1.2.1) z.1.2.1 z.1.2.2 (capHistory d e) a Q
      (init97 d e, d) z.1.1 rfl (by rw [← low, ← high]; exact online)
    have digestRead : reqHMsgFolded sig.salt f.message ∈ digestTrace z.1.1.value.1.2.trace :=
      List.mem_filter.mpr ⟨read, beq_iff_eq.mpr (tagOf_reqHMsgFolded ..)⟩
    rw [← trace, List.mem_reverse] at digestRead
    exact digestRead
  · intro m r hr
    obtain ⟨e', he', hm⟩ := sl startSL ⟨_, o1.trans returned⟩ m r (by rw [o4]; exact hr)
    exact ⟨e', by rw [← o2]; exact he', hm⟩

end ShrincsGolfCandidate.F5_2871.SecFinish
