import ShrincsGolfCandidate.F5_2871.SecFinishInv
import ShrincsGolfCandidate.F5_2871.SecCarryEarly

/-!
# F5_2871 Fixed-Table Comparison, Binding Charge, WOTS Collision Tracking, and Verifier Reads
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec Wire SecCodec BgsCode Digits
open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlantedTransfer Extraction BgsCover
open SecBlindGame (Address Frame address guardAt ownerAt edgeAt topAt chainAt xmssAt queryTree)
open SecPlanting (Circuit Words structuredQueries)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false

/-! ### Fixed-Table Comparison Between Ideal and Blind Interactions -/


-- gate target of the signer's walk (fixed by the key and the tree answers)
variable {tgt : Nat → Nat}

structure Tables where
  queries : Finset Query
  all : structuredQueries ⊆ queries
  key : SecretKey
  seeds : Words Address
  rows : Words Address
  ordinary : Words queries

def Tables.low (t : Tables) : BlindCore.Table Address :=
  labels (lowHalf t.seeds) t.rows

def Tables.high (t : Tables) : SecBlindGame.HighTable Address :=
  highHalf t.rows

noncomputable def Tables.residual (t : Tables) : Hash :=
  SecTransfer.extend t.queries ∅ t.ordinary

noncomputable def Tables.base (t : Tables) : Hash :=
  seededReference t.queries t.all t.key t.seeds t.rows t.ordinary

noncomputable def Tables.complete (t : Tables) (memo : QueryCache HashSpec)
    (words : Words t.queries) : Hash :=
  digestHash t.key t.base (SecTransfer.extend t.queries memo words)

abbrev MonitorState := BlindGameState × SecAdvance.State × BindingState × Bool

variable (tgt) in
noncomputable def executeStep (t : Tables) :
    (q : GameSpec.Domain) → MonitorState →
      ProbComp (Option (GameSpec.Range q) × MonitorState)
  | .inl (.inl coin), s => do
    let x ← query (spec := unifSpec) coin
    pure (some x, s)
  | .inl (.inr q), (s, d, b, advance) => do
    if s.remaining = 0 then return (none, s, d, b, advance)
    let next := {s with remaining := s.remaining - 1, trace := q :: s.trace}
    if tagOf q = 3 then
      let x ← SecAdvance.raw q d
      return (some x.1, next, x.2, b, advance)
    else
      let x ← ((simulateQ (BlindCore.fixedMonitor t.low t.residual)
        (SecBlindGame.request decode t.high q s.circuit)).run b)
      return (some x.1.1, {next with circuit := x.1.2}, d, x.2, advance)
  | .inr m, (s, d, b, advance) => by
    classical
    exact do
      if LIFETIME ≤ s.log.length then return (none, s, d, b, advance)
      let row ← (SecAdvance.signFrom tgt) d m []
      let x ← ((simulateQ (BlindCore.fixedMonitor t.low t.residual) ((openSign tgt) row.1 s.circuit)).run b)
      let advanced := advance || decide (d.signed m = none ∧ (SecAdvance.advance tgt) d m row.1)
      if x.1.2.1 > s.remaining then
        return (none, {s with circuit := x.1.2.2}, row.2.1, x.2, advanced)
      let next := {s with
        circuit := x.1.2.2
        remaining := s.remaining - x.1.2.1
        log := ⟨m, x.1.1⟩ :: s.log}
      return (some x.1.1, next, row.2.1, x.2, advanced)

variable (tgt) in
noncomputable def executeRun {α : Type} (t : Tables) (p : OracleComp GameSpec α) :
    MonitorState → ProbComp (Option α × MonitorState) :=
  OracleComp.construct (fun x s => pure (some x, s)) (fun q _ tail s => do
    let (answer, next) ← (executeStep tgt) t q s
    match answer with
    | none => pure (none, next)
    | some x => tail x next) p

def MonitorHit (t : Tables) (s : MonitorState) : Prop :=
  (∃ q ∈ s.1.trace, Security.SecretRequest t.key q) ∨ s.2.2.2 = true ∨ s.2.2.1.2 = true

def MonitorWin {α : Type} (t : Tables) (P : α → GameLog → Prop)
    (out : Option α × MonitorState) : Prop :=
  (∃ x, out.1 = some x ∧ P x out.2.1.log) ∨ MonitorHit t out.2

open private sticky request_fixed from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem executeStep_hit (t : Tables) (q : GameSpec.Domain) (s : MonitorState)
    (hit : MonitorHit t s) (out : Option (GameSpec.Range q) × MonitorState)
    (run : out ∈ support ((executeStep tgt) t q s)) : MonitorHit t out.2 := by
  classical
  rcases s with ⟨s, d, b, advance⟩
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [executeStep, mem_support_bind_iff, mem_support_pure_iff] at run
    obtain ⟨_, _, rfl⟩ := run; exact hit
  · by_cases room : s.remaining = 0
    · simp only [executeStep, room, if_true, mem_support_pure_iff] at run
      subst out; exact hit
    · by_cases tag : tagOf q = 3
      · simp only [executeStep, room, if_false, tag, if_true, mem_support_bind_iff,
          mem_support_pure_iff] at run
        obtain ⟨_, _, rfl⟩ := run
        rcases hit with ⟨r, mem, secret⟩ | flags
        · exact Or.inl ⟨r, List.mem_cons_of_mem _ mem, secret⟩
        · exact Or.inr flags
      · simp only [executeStep, room, tag, if_false, mem_support_bind_iff,
          mem_support_pure_iff] at run
        obtain ⟨next, step, rfl⟩ := run
        rcases hit with ⟨r, mem, secret⟩ | adv | bad
        · exact Or.inl ⟨r, List.mem_cons_of_mem _ mem, secret⟩
        · exact Or.inr (Or.inl adv)
        · change b.2 = true at bad
          rw [show b = (b.1, true) from Prod.ext rfl bad] at step
          exact Or.inr (Or.inr (sticky _ _ _ _ next step))
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [executeStep, cap, if_true, mem_support_pure_iff] at run
      subst out; exact hit
    · simp only [executeStep, cap, if_false, mem_support_bind_iff] at run
      obtain ⟨row, _, next, step, tail⟩ := run
      have preserved : (∃ q ∈ s.trace, Security.SecretRequest t.key q) ∨
          (advance || decide (d.signed msg = none ∧ (SecAdvance.advance tgt) d msg row.1)) = true ∨
          next.2.2 = true := by
        rcases hit with secret | adv | bad
        · exact Or.inl secret
        · change advance = true at adv
          exact Or.inr (Or.inl (by rw [adv, Bool.true_or]))
        · change b.2 = true at bad
          rw [show b = (b.1, true) from Prod.ext rfl bad] at step
          exact Or.inr (Or.inr (sticky _ _ _ _ next step))
      split at tail <;> rw [mem_support_pure_iff] at tail <;> subst out <;> exact preserved

theorem executeRun_hit {α : Type} (t : Tables) (p : OracleComp GameSpec α)
    (s : MonitorState) (hit : MonitorHit t s) (out : Option α × MonitorState)
    (run : out ∈ support ((executeRun tgt) t p s)) : MonitorHit t out.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [executeRun, construct_pure, mem_support_pure_iff] at run
    subst out; exact hit
  | query_bind q k ih =>
    simp only [executeRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨answer, next⟩, step, tail⟩ := run
    have marked := executeStep_hit t q s hit _ step
    cases answer with
    | none => rw [mem_support_pure_iff] at tail; subst out; exact marked
    | some x => exact ih x next marked tail

theorem executeRun_one {α : Type} (t : Tables) (p : OracleComp GameSpec α)
    (P : α → GameLog → Prop) (s : MonitorState) (hit : MonitorHit t s) :
    Pr[MonitorWin t P | (executeRun tgt) t p s] = 1 := by
  classical
  rw [← SecCoverage.mean_indicator]
  refine (expectedValue_congr_of_support (fun out run => ?_)).trans (SecCoverage.mean_const _ _)
  rw [if_pos (show MonitorWin t P out from Or.inr (executeRun_hit t p s hit out run))]

noncomputable def eagerRun {α : Type} (t : Tables) (memo : QueryCache HashSpec)
    (p : OracleComp GameSpec α) (u : Nat) (s : BlindGameState) :
    ProbComp (α × Nat × GameLog × List Query) :=
  ($ᵗ Words t.queries) >>= fun words => idealRun (t.complete memo words) t.key p u s.log s.trace

theorem ideal_over_budget {α : Type} (h : Hash) (sk : SecretKey)
    (p : OracleComp GameSpec α) (u Q : Nat) (log : GameLog) (trace : List Query)
    (P : α → GameLog → Prop) (large : Q < u) :
    Pr[CutWin P Q | idealRun h sk p u log trace] = 0 := by
  apply probEvent_eq_zero_iff.mpr
  intro out run win
  exact Nat.not_le_of_gt large ((idealRun_monotone h sk p u log trace out run).1.trans win.1)

theorem ideal_over_lifetime {α : Type} (h : Hash) (sk : SecretKey)
    (p : OracleComp GameSpec α) (u Q : Nat) (log : GameLog) (trace : List Query)
    (P : α → GameLog → Prop) (large : LIFETIME < log.length) :
    Pr[CutWin P Q | idealRun h sk p u log trace] = 0 := by
  apply probEvent_eq_zero_iff.mpr
  intro out run win
  exact Nat.not_le_of_gt large ((idealRun_monotone h sk p u log trace out run).2.trans win.2.1)

variable (tgt) in
def Comparison {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q : Nat)
    (p : OracleComp GameSpec α) : Prop :=
  ∀ (memo : QueryCache HashSpec) (d : SecAdvance.State) (u : Nat) (s : BlindGameState),
    DigestMemo t.key memo d → (∀ q ∉ t.queries, memo q = none) → (SecAdvance.Coherent tgt) d →
    SecBlindGame.Coherent decode t.low t.residual s.circuit → u + s.remaining = Q →
    Pr[CutWin P Q | eagerRun t memo p u s] ≤
      Pr[MonitorWin t P | (executeRun tgt) t p (s, d, (s.circuit.seen, false), false)]

theorem compare_digest {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindGameState) (d : SecAdvance.State) (memo : QueryCache HashSpec)
    (q : Query) (k : BitVec 256 → OracleComp GameSpec α)
    (agrees : DigestMemo t.key memo d) (inside : ∀ q ∉ t.queries, memo q = none)
    (coherent : (SecAdvance.Coherent tgt) d) (valid : SecBlindGame.Coherent decode t.low t.residual s.circuit)
    (budget : u + s.remaining = Q) (room : s.remaining ≠ 0)
    (tag : tagOf q = 3) (covered : q ∈ t.queries) (ih : ∀ x, (Comparison tgt) t P Q (k x)) :
    Pr[CutWin P Q | eagerRun t memo (GameSpec.query (.inl (.inr q)) >>= k) u s] ≤
      Pr[MonitorWin t P | (executeRun tgt) t (GameSpec.query (.inl (.inr q)) >>= k)
        (s, d, (s.circuit.seen, false), false)] := by
  classical
  let next : BlindGameState := {s with remaining := s.remaining - 1, trace := q :: s.trace}
  have total : u + 1 + next.remaining = Q := by dsimp [next]; omega
  let run (x : BitVec 256) (h : Hash) := idealRun h t.key (k x) (u + 1) next.log next.trace
  change Pr[CutWin P Q | ($ᵗ Words t.queries) >>= fun w =>
    run (t.complete memo w q) (t.complete memo w)] ≤ _
  simp only [Tables.complete]
  rw [← probEvent_evalSPMF, openDigestMemo t.key t.base t.queries memo d agrees q covered tag run,
    probEvent_evalSPMF]
  simp only [executeRun, construct_query_bind, executeStep, room, tag, if_false, if_true,
    bind_assoc, pure_bind]
  rw [probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
  apply expectedValue_mono_of_support
  intro x onSupport
  have hc := coherent_of_extends (SecAdvance.raw_extends d q x onSupport).1
    (raw_keeps_signed d q x onSupport) coherent
  have agreeNext : DigestMemo t.key (memo.cacheQuery q x.1) x.2 := by
    rw [SecAdvance.raw, support_map] at onSupport
    obtain ⟨⟨y, c⟩, draw, rfl⟩ := onSupport
    rw [randomOracle.run_eq] at draw
    cases cached : d.cache q with
    | none =>
      simp only [cached, mem_support_bind_iff, mem_support_pure_iff] at draw
      obtain ⟨_, _, eq⟩ := draw
      cases eq; exact agrees.raw q tag y
    | some v =>
      simp only [cached, mem_support_pure_iff] at draw
      cases draw
      have save : memo.cacheQuery q y = memo := by
        funext p
        by_cases eq : p = q
        · subst p; rw [QueryCache.cacheQuery_self, agrees.digest q tag, cached]
        · exact QueryCache.cacheQuery_of_ne _ _ eq
      rw [save]; exact agrees
  have insideNext : ∀ p ∉ t.queries, (memo.cacheQuery q x.1) p = none := by
    intro p hp
    rw [QueryCache.cacheQuery_of_ne _ _ (fun eq : p = q => hp (by simpa only [eq] using covered))]
    exact inside p hp
  exact ih x.1 _ x.2 _ next agreeNext insideNext hc valid total

open private request_fixed from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem compare_ordinary {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindGameState) (d : SecAdvance.State) (memo : QueryCache HashSpec)
    (q : Query) (k : BitVec 256 → OracleComp GameSpec α)
    (agrees : DigestMemo t.key memo d) (inside : ∀ q ∉ t.queries, memo q = none)
    (coherent : (SecAdvance.Coherent tgt) d) (valid : SecBlindGame.Coherent decode t.low t.residual s.circuit)
    (budget : u + s.remaining = Q) (room : s.remaining ≠ 0) (tag : tagOf q ≠ 3)
    (ih : ∀ x, (Comparison tgt) t P Q (k x)) :
    Pr[CutWin P Q | eagerRun t memo (GameSpec.query (.inl (.inr q)) >>= k) u s] ≤
      Pr[MonitorWin t P | (executeRun tgt) t (GameSpec.query (.inl (.inr q)) >>= k)
        (s, d, (s.circuit.seen, false), false)] := by
  obtain ⟨out, step⟩ := request_fixed decode t.low t.high t.residual q s.circuit false
  let next : BlindGameState :=
    {s with circuit := out.1.2, remaining := s.remaining - 1, trace := q :: s.trace}
  have rhs : (executeRun tgt) t (GameSpec.query (.inl (.inr q)) >>= k)
      (s, d, (s.circuit.seen, false), false) =
        (executeRun tgt) t (k out.1.1) (next, d, out.2, false) := by
    simp only [executeRun, construct_query_bind, executeStep, room, tag, if_false, step, pure_bind]
    rfl
  rw [rhs]
  by_cases secret : Security.SecretRequest t.key q
  · rw [executeRun_one t _ P _ (Or.inl ⟨q, List.mem_cons_self .., secret⟩)]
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
    exact ih out.1.1 memo d (u + 1) next agrees inside coherent invariant (by dsimp [next]; omega)
  · rw [executeRun_one t _ P _ (Or.inr (Or.inr bad))]
    exact probEvent_le_one

noncomputable def signNext (s : BlindGameState) (m : Message)
    (reply : Option (Bytes SIG_BYTES)) (cost : Nat) (circuit : SecBlindGame.State Address) :
    BlindGameState :=
  {s with circuit := circuit, remaining := s.remaining - cost, log := ⟨m, reply⟩ :: s.log}

noncomputable def signIdeal {α : Type} (t : Tables) (s : BlindGameState) (u : Nat)
    (m : Message) (k : Option (Bytes SIG_BYTES) → OracleComp GameSpec α) (h : Hash) :
    ProbComp (α × Nat × GameLog × List Query) :=
  let entry := Security.entries h .sign (t.key, m)
  idealRun h t.key (k entry.1) (u + entry.2) (⟨m, entry.1⟩ :: s.log) s.trace

variable (tgt) in
noncomputable def signBlind {α : Type} (t : Tables) (s : BlindGameState)
    (d : SecAdvance.State) (m : Message) (k : Option (Bytes SIG_BYTES) → OracleComp GameSpec α)
    (row : Row) (advanced : Bool) : ProbComp (Option α × MonitorState) := do
  let x ← ((simulateQ (BlindCore.fixedMonitor t.low t.residual)
    ((openSign tgt) row s.circuit)).run (s.circuit.seen, false))
  if x.1.2.1 > s.remaining then
    return (none, {s with circuit := x.1.2.2}, d, x.2, advanced)
  (executeRun tgt) t (k x.1.1) (signNext s m x.1.1 x.1.2.1 x.1.2.2, d, x.2, advanced)

theorem compare_sign_row {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindGameState) (d : SecAdvance.State) (memo : QueryCache HashSpec)
    (m : Message) (k : Option (Bytes SIG_BYTES) → OracleComp GameSpec α) (row : Row)
    (agrees : DigestMemo t.key memo d) (inside : ∀ q ∉ t.queries, memo q = none)
    (coherent : (SecAdvance.Coherent tgt) d) (valid : SecBlindGame.Coherent decode t.low t.residual s.circuit)
    (budget : u + s.remaining = Q) (assigned : d.signed m = some row)
    (htgt : tgt = gcTgtF t.base (skSeedOf t.key))
    (ih : ∀ x, (Comparison tgt) t P Q (k x)) :
    Pr[CutWin P Q | ($ᵗ Words t.queries) >>= fun w => signIdeal t s u m k (t.complete memo w)] ≤
      Pr[MonitorWin t P | (signBlind tgt) t s d m k row false] := by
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
      memo d m row agrees inside coherent assigned htgt s.circuit false valid
    change ((simulateQ (BlindCore.fixedMonitor t.low t.residual)
      ((openSign tgt) row s.circuit)).run (s.circuit.seen, false)) =
        pure (((signStructF (t.complete memo w) t.key m).map WireCodec.encodeSig,
          signCallsF (t.complete memo w) t.key m, c), c.seen, false) at effect
    have mem : ((reply, cost, next), next.seen, false) ∈ support
        ((simulateQ (BlindCore.fixedMonitor t.low t.residual) ((openSign tgt) row s.circuit)).run
          (s.circuit.seen, false)) := by rw [step, mem_support_pure_iff]
    rw [effect, mem_support_pure_iff] at mem
    exact (congrArg (fun z => (z.1.1, z.1.2.1)) mem).symm
  simp only [signIdeal, entry, signBlind, step, pure_bind]
  by_cases large : cost > s.remaining
  · simp only [probEvent_bind_eq_expectedValue, ideal_over_budget _ _ _ _ _ _ _ _ (by omega : Q < u + cost),
      SecCoverage.mean_const]
    exact zero_le
  · simp only [large, if_false]
    exact ih reply memo d (u + cost) (signNext s m reply cost next) agrees inside coherent invariant
      (by dsimp [signNext]; omega)

theorem signBlind_one {α : Type} (t : Tables) (P : α → GameLog → Prop)
    (s : BlindGameState) (d : SecAdvance.State) (m : Message)
    (k : Option (Bytes SIG_BYTES) → OracleComp GameSpec α) (row : Row) :
    Pr[MonitorWin t P | (signBlind tgt) t s d m k row true] = 1 := by
  classical
  rw [signBlind, probEvent_bind_eq_expectedValue]
  refine (expectedValue_congr_of_support (fun x _ => ?_)).trans (SecCoverage.mean_const _ _)
  split
  · rw [probEvent_pure, if_pos (show MonitorWin t P _ from Or.inr (Or.inr (Or.inl rfl)))]
  · exact executeRun_one t _ P _ (Or.inr (Or.inl rfl))

theorem compare_sign {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindGameState) (d : SecAdvance.State) (memo : QueryCache HashSpec)
    (m : Message) (k : Option (Bytes SIG_BYTES) → OracleComp GameSpec α)
    (agrees : DigestMemo t.key memo d) (inside : ∀ q ∉ t.queries, memo q = none)
    (coherent : (SecAdvance.Coherent tgt) d) (valid : SecBlindGame.Coherent decode t.low t.residual s.circuit)
    (budget : u + s.remaining = Q) (htgt : tgt = gcTgtF t.base (skSeedOf t.key))
    (ih : ∀ x, (Comparison tgt) t P Q (k x)) :
    Pr[CutWin P Q | eagerRun t memo (GameSpec.query (.inr m) >>= k) u s] ≤
      Pr[MonitorWin t P | (executeRun tgt) t (GameSpec.query (.inr m) >>= k)
        (s, d, (s.circuit.seen, false), false)] := by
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
  cases assigned : d.signed m with
  | some row =>
    have rhs : (executeRun tgt) t (GameSpec.query (.inr m) >>= k) (s, d, (s.circuit.seen, false), false) =
        (signBlind tgt) t s d m k row false := by
      simp only [executeRun, construct_query_bind, executeStep, cap, if_false, SecAdvance.signFrom,
        assigned, pure_bind, reduceCtorEq, false_and, decide_false, Bool.false_or, bind_assoc, signBlind]
      apply bind_congr; intro x
      split <;> simp only [pure_bind, signNext]
    rw [rhs]
    exact compare_sign_row t P Q u s d memo m k row agrees inside coherent valid budget assigned htgt ih
  | none =>
    let blind (row : Row) := (signBlind tgt) t s ((SecAdvance.install tgt) d m row) m k row
      (decide ((SecAdvance.advance tgt) d m row))
    have rhs : (executeRun tgt) t (GameSpec.query (.inr m) >>= k) (s, d, (s.circuit.seen, false), false) =
        SecAdvance.draw >>= fun u => blind ((SecAdvance.effective tgt) d m u) := by
      simp only [executeRun, construct_query_bind, executeStep, cap, if_false, SecAdvance.signFrom,
        assigned, bind_map_left, true_and, Bool.false_or, bind_assoc, blind, signBlind]
      apply bind_congr; intro row
      apply bind_congr; intro x
      split <;> simp only [pure_bind, signNext]
    rw [rhs]
    exact compare_fresh_sign t.key t.base t.queries t.all memo d agrees m assigned
      (fun _ _ => signIdeal t s u m k) blind (CutWin P Q) (MonitorWin t P)
      (fun row adv => by simpa only [blind, adv, decide_true] using
        (signBlind_one t P s ((SecAdvance.install tgt) d m row) m k row))
      (fun row clear => by simpa only [blind, clear, decide_false, Tables.complete] using
        (compare_sign_row t P Q u s ((SecAdvance.install tgt) d m row)
          ((SecAdvance.install tgt) (withPrfMemo t.key memo d m row.1) m row).cache m k row
          (agrees.installed m row) (installedMemo_inside t.key t.queries t.all memo d m row inside)
          (SecAdvance.install_coherent coherent m row) valid budget
          (by simp only [SecAdvance.install, Function.update_self]) htgt ih))

theorem run_compare {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q : Nat)
    (p : OracleComp GameSpec α) (cover : QueryCover t.queries p) (htgt : tgt = gcTgtF t.base (skSeedOf t.key)) :
    (Comparison tgt) t P Q p := by
  classical
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro memo d u s agrees inside coherent valid budget
    simp only [eagerRun, idealRun, executeRun, construct_pure, probEvent_bind_eq_expectedValue,
      SecCoverage.mean_const, probEvent_pure]
    split
    · rename_i win
      rw [if_pos (show MonitorWin t P _ from Or.inl ⟨x, rfl, win.2.2⟩)]
    · exact zero_le
  | query_bind q k ih =>
    simp only [QueryCover, construct_query_bind] at cover
    have tail (x : GameSpec.Range q) : (Comparison tgt) t P Q (k x) := ih x (cover.2 x)
    intro memo d u s agrees inside coherent valid budget
    rcases q with (⟨coin | q⟩ | msg)
    · simp only [eagerRun, idealRun, executeRun, construct_query_bind, idealAnswer, idealCost,
        addLog, addTrace, Nat.add_zero, executeStep, bind_assoc, pure_bind]
      rw [← probEvent_evalSPMF, evalSPMF_bind_bind_swap, probEvent_evalSPMF,
        probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
      exact expectedValue_mono _ (fun x => tail x memo d u s agrees inside coherent valid budget)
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
        · exact compare_digest t P Q u s d memo q k agrees inside coherent valid budget room tag cover.1 tail
        · exact compare_ordinary t P Q u s d memo q k agrees inside coherent valid budget room tag tail
    · exact compare_sign t P Q u s d memo msg k agrees inside coherent valid budget htgt tail

def startState (g : BlindCore.Table Address) (Q : Nat) : BlindGameState :=
  ⟨⟨startSeen (g keygenRoot) (g (topSite7 0)) (g (topSite7 1)), ∅⟩,
    Q - KEYGEN_CALLS, [], []⟩

variable (tgt) in
noncomputable def executeGame (t : Tables) (a : F5Adversary) (Q : Nat) :
    ProbComp (Option GameOutput × MonitorState) :=
  let s := startState t.low Q
  (executeRun tgt) t (queryGame a (packNode16 (merkleWords (t.low keygenRoot))))
    (s, SecAdvance.initial, (s.circuit.seen, false), false)

noncomputable def tableDraw (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (residual : Finset Query) :
    ProbComp Tables := do
  let sk ← $ᵗ SecretKey
  let seeds ← $ᵗ Words Address
  let rows ← $ᵗ Words Address
  let ordinary ← $ᵗ Words (commonQueries layout image a residual)
  pure ⟨commonQueries layout image a residual, structured_in_common layout image a residual,
    sk, seeds, rows, ordinary⟩

open private coherent_reveal from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem plantedRun_compare (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (residual : Finset Query) (Q : Nat) (enough : KEYGEN_CALLS ≤ Q) :
    Pr[CutWin Won Q | plantedRun layout image a residual] ≤
      Pr[fun z => MonitorWin z.1 Won z.2 |
        tableDraw layout image a residual >>= fun t => (fun out => (t, out)) <$>
          (executeGame (tableTgt t.low)) t a Q] := by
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
  have cmp := run_compare t Won Q p cover
    ((gcTgtF_seededReference t.queries t.all t.key t.seeds t.rows t.ordinary).symm) ∅ SecAdvance.initial KEYGEN_CALLS s
    (DigestMemo.initial sk) inside SecAdvance.initial_coherent valid total
  rw [probEvent_map]
  simpa only [eagerRun, executeGame, probEvent_bind_eq_expectedValue, Tables.complete,
    Tables.base, Tables.low, pk, p, t, s, startState, Function.comp_def, show ∀ w : Words t.queries, keygenF (digestHash sk
      (seededReference t.queries t.all sk seeds rows ordinary) (SecTransfer.extend t.queries ∅ w)) sk = pk
        from key] using cmp

/-! ### Relating the Fixed-Table Experiment to the Signing-Tape Observer -/

abbrev Monitor := QueryImpl (BlindCore.Blind Address) (StateT BindingState ProbComp)

noncomputable def interleave (monitor : Monitor) :
    QueryImpl BlindGameSpec (StateT BindingState (OracleComp SecAdvance.TapeSpec))
  | .inl q => fun state => do
    let x ← SecAdvance.TapeSpec.query q
    pure (x, state)
  | .inr q => fun state => liftM ((monitor q).run state)

noncomputable def interleaved {α : Type} (monitor : Monitor)
    (p : OracleComp BlindGameSpec α) (b : BindingState) :
    OracleComp SecAdvance.TapeSpec (α × BindingState) :=
  (simulateQ (interleave monitor) p).run b

open private AdvanceMark advanceObserved_query from ShrincsGolfCandidate.F5_2871.SecAdvance in
variable (tgt) in
noncomputable def advanceHandler :
    QueryImpl SecAdvance.TapeSpec (StateT (SecAdvance.State × Bool) ProbComp) := by
  classical
  exact fun q (d, b) => do
    let x ← ((SecAdvance.programmed tgt) q).run d
    pure (x.1, x.2, b || decide ((AdvanceMark tgt) d q x.1))

open private AdvanceMark advanceObserved_query from ShrincsGolfCandidate.F5_2871.SecAdvance in
theorem advanceHandler_law {α : Type} (p : OracleComp SecAdvance.TapeSpec α)
    (d : SecAdvance.State) (b : Bool) :
    (simulateQ (advanceHandler tgt) p).run (d, b) =
      (fun z : SecAdvance.AdvanceObserved α => (z.output, z.state, b || z.hit)) <$>
        (SecAdvance.advanceObserved tgt) p d := by
  classical
  induction p using OracleComp.inductionOn generalizing d b with
  | pure x => simp only [simulateQ_pure, StateT.run_pure, SecAdvance.advanceObserved,
      construct_pure, map_pure, Bool.or_false]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, advanceObserved_query]
    simp only [advanceHandler, StateT.run, bind_assoc, pure_bind, map_bind, Functor.map_map]
    apply bind_congr; intro x
    exact (ih x.1 x.2 _).trans (by simp only [Bool.or_assoc])

open private AdvanceMark from ShrincsGolfCandidate.F5_2871.SecAdvance in
theorem advanceHandler_coins {α : Type} (p : ProbComp α) (d : SecAdvance.State) (b : Bool) :
    (simulateQ (advanceHandler tgt) (liftM p : OracleComp SecAdvance.TapeSpec α)).run (d, b) =
      (fun x => (x, d, b)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp only [liftM_pure, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q k ih =>
    rw [liftM_bind]
    change (simulateQ (advanceHandler tgt) (SecAdvance.TapeSpec.query (.inl (.inl q)) >>= fun x =>
      liftM (k x))).run (d, b) = _
    rw [run_simulateQ_query_bind, map_bind]
    simp only [advanceHandler, SecAdvance.programmed, SecAdvance.ordinary, StateT.run,
      bind_map_left, bind_assoc, pure_bind, AdvanceMark, decide_false, Bool.or_false]
    exact bind_congr (fun x => ih x)

open private AdvanceMark from ShrincsGolfCandidate.F5_2871.SecAdvance in
variable (tgt) in
noncomputable def combinedHandler (monitor : Monitor) :
    QueryImpl BlindGameSpec (StateT (SecAdvance.State × BindingState × Bool) ProbComp)
  | .inl q => fun (d, b, a) => do
    let x ← ((advanceHandler tgt) q).run (d, a)
    pure (x.1, x.2.1, b, x.2.2)
  | .inr q => fun (d, b, a) => do
    let x ← (monitor q).run b
    pure (x.1, d, x.2, a)

variable (tgt) in
noncomputable def combined {α : Type} (monitor : Monitor)
    (p : OracleComp BlindGameSpec α) (d : SecAdvance.State) (b : BindingState) (a : Bool) :
    ProbComp (α × SecAdvance.State × BindingState × Bool) :=
  (simulateQ ((combinedHandler tgt) monitor) p).run (d, b, a)

theorem combined_interleaved {α : Type} (monitor : Monitor)
    (p : OracleComp BlindGameSpec α) (d : SecAdvance.State) (b : BindingState) (a : Bool) :
    (combined tgt) monitor p d b a =
      (fun (z : (α × BindingState) × SecAdvance.State × Bool) => (z.1.1, z.2.1, z.1.2, z.2.2)) <$>
        (simulateQ (advanceHandler tgt) (interleaved monitor p b)).run (d, a) := by
  induction p using OracleComp.inductionOn generalizing d b a with
  | pure x =>
    simp only [combined, interleaved, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q k ih =>
    let view (z : (α × BindingState) × SecAdvance.State × Bool) :=
      (z.1.1, z.2.1, z.1.2, z.2.2)
    rw [combined, run_simulateQ_query_bind, interleaved, run_simulateQ_query_bind]
    cases q with
    | inl q =>
      change ((do
        let x ← ((advanceHandler tgt) q).run (d, a)
        pure (x.1, x.2.1, b, x.2.2)) >>= fun x =>
          (combined tgt) monitor (k x.1) x.2.1 x.2.2.1 x.2.2.2) =
        view <$> (simulateQ (advanceHandler tgt) (SecAdvance.TapeSpec.query q >>= fun x =>
          interleaved monitor (k x) b)).run (d, a)
      rw [run_simulateQ_query_bind, map_bind]
      simp only [bind_assoc, pure_bind]
      exact bind_congr (fun x => ih x.1 x.2.1 b x.2.2)
    | inr q =>
      change ((do let x ← (monitor q).run b; pure (x.1, d, x.2, a)) >>= fun x =>
        (combined tgt) monitor (k x.1) x.2.1 x.2.2.1 x.2.2.2) =
        view <$> (simulateQ (advanceHandler tgt)
          ((liftM ((monitor q).run b) : OracleComp SecAdvance.TapeSpec _) >>= fun x =>
            interleaved monitor (k x.1) x.2)).run (d, a)
      simp only [simulateQ_bind, StateT.run_bind, advanceHandler_coins, bind_map_left,
        map_bind, bind_assoc, pure_bind]
      exact bind_congr (fun x => ih x.1 d x.2 a)

theorem combined_liftBlind {α : Type} (monitor : Monitor)
    (p : OracleComp (BlindCore.Blind Address) α) (d : SecAdvance.State)
    (b : BindingState) (a : Bool) :
    (combined tgt) monitor (liftBlind p) d b a =
      (fun z : α × BindingState => (z.1, d, z.2, a)) <$> ((simulateQ monitor p).run b) := by
  induction p using OracleComp.inductionOn generalizing b with
  | pure x => simp only [liftBlind, combined, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q k ih =>
    simp only [liftBlind, simulateQ_bind, simulateQ_spec_query, combined, StateT.run_bind, map_bind]
    change ((((combinedHandler tgt) monitor) (.inr q)).run (d, b, a) >>= fun z =>
      (combined tgt) monitor (liftBlind (k z.1)) z.2.1 z.2.2.1 z.2.2.2) = _
    simp only [combinedHandler, StateT.run, bind_assoc, pure_bind]
    exact bind_congr fun z => ih z.1 z.2

theorem combined_bind {α β : Type} (monitor : Monitor) (p : OracleComp BlindGameSpec α)
    (k : α → OracleComp BlindGameSpec β) (d : SecAdvance.State) (b : BindingState) (a : Bool) :
    (combined tgt) monitor (p >>= k) d b a =
      (combined tgt) monitor p d b a >>= fun z => (combined tgt) monitor (k z.1) z.2.1 z.2.2.1 z.2.2.2 := by
  simp only [combined, simulateQ_bind, StateT.run_bind]

theorem combined_pure {α : Type} (monitor : Monitor) (x : α)
    (d : SecAdvance.State) (b : BindingState) (a : Bool) :
    (combined tgt) monitor (pure x) d b a = pure (x, d, b, a) := by
  simp only [combined, simulateQ_pure, StateT.run_pure]

open private AdvanceMark from ShrincsGolfCandidate.F5_2871.SecAdvance in
theorem combined_query (monitor : Monitor) (q : SecAdvance.TapeSpec.Domain)
    (d : SecAdvance.State) (b : BindingState) (a : Bool) :
    (combined tgt) monitor (BlindGameSpec.query (.inl q)) d b a =
      (fun x : SecAdvance.TapeSpec.Range q × SecAdvance.State =>
        (x.1, x.2, b, a || @decide ((AdvanceMark tgt) d q x.1) (Classical.propDecidable _))) <$>
          ((SecAdvance.programmed tgt) q).run d := by
  classical
  simp only [combined, simulateQ_spec_query, combinedHandler, advanceHandler, StateT.run, bind_assoc,
    pure_bind, map_eq_pure_bind]

open private AdvanceMark from ShrincsGolfCandidate.F5_2871.SecAdvance in
theorem executeStep_combined (t : Tables) (q : GameSpec.Domain) (s : BlindGameState)
    (d : SecAdvance.State) (b : BindingState) (a : Bool) :
    (executeStep tgt) t q (s, d, b, a) =
      (fun (z : (Option (GameSpec.Range q) × BlindGameState) × SecAdvance.State × BindingState × Bool) =>
        (z.1.1, z.1.2, z.2)) <$>
      (combined tgt) (BlindCore.fixedMonitor t.low t.residual) ((blindStep tgt) t.high q s) d b a := by
  classical
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [executeStep, blindStep, combined_bind, combined_query, combined_pure, map_bind,
      bind_map_left, map_pure, SecAdvance.programmed, SecAdvance.ordinary, StateT.run,
      AdvanceMark, decide_false, Bool.or_false]
    rfl
  · by_cases room : s.remaining = 0
    · simp only [executeStep, blindStep, room, if_true, combined_pure, map_pure]
    · by_cases tag : tagOf q = 3
      · simp only [executeStep, blindStep, room, tag, if_false, if_true, combined_bind,
          combined_query, combined_pure, map_bind, bind_map_left, map_pure, SecAdvance.programmed,
          SecAdvance.ordinary, StateT.run, AdvanceMark, decide_false, Bool.or_false]
        rfl
      · simp only [executeStep, blindStep, room, tag, if_false, combined_bind, combined_liftBlind,
          combined_pure, map_bind, bind_map_left, map_pure]
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [executeStep, blindStep, cap, if_true, combined_pure, map_pure]
    · simp only [executeStep, blindStep, cap, if_false, combined_bind, combined_query,
        combined_liftBlind, map_bind, bind_map_left, SecAdvance.programmed, StateT.run, AdvanceMark]
      apply bind_congr; intro row
      apply bind_congr; intro x
      by_cases marked : d.signed msg = none ∧ (SecAdvance.advance tgt) d msg row.1 <;>
        split <;> simp only [combined_pure, map_pure, marked, decide_false]

theorem executeRun_combined {α : Type} (t : Tables) (p : OracleComp GameSpec α)
    (s : BlindGameState) (d : SecAdvance.State) (b : BindingState) (a : Bool) :
    (executeRun tgt) t p (s, d, b, a) =
      (fun (z : (Option α × BlindGameState) × SecAdvance.State × BindingState × Bool) =>
        (z.1.1, z.1.2, z.2)) <$>
        (combined tgt) (BlindCore.fixedMonitor t.low t.residual) ((blindRun tgt) t.high p s) d b a := by
  induction p using OracleComp.inductionOn generalizing s d b a with
  | pure x => simp only [executeRun, blindRun, construct_pure, combined_pure, map_pure]
  | query_bind q k ih =>
    simp only [executeRun, blindRun, construct_query_bind, executeStep_combined, combined_bind,
      bind_map_left, map_bind]
    apply bind_congr
    rintro ⟨⟨answer, next⟩, d', b', a'⟩
    cases answer with
    | none => simp only [combined_pure, map_pure]
    | some x => exact ih x next d' b' a'

def gameView {α : Type}
    (z : ((Option α × BlindGameState) × BindingState) × SecAdvance.State × (List Query × Bool)) :
    Option α × MonitorState :=
  (z.1.1.1, z.1.1.2, z.2.1, z.1.2, z.2.2.2)

theorem executeGame_combined (t : Tables) (a : F5Adversary) (Q : Nat) :
    (executeGame (tableTgt t.low)) t a Q =
      (fun z : (Option GameOutput × BlindGameState) × SecAdvance.State × BindingState × Bool =>
        (z.1.1, z.1.2, z.2)) <$>
      (combined (tableTgt t.low)) (BlindCore.fixedMonitor t.low t.residual) (blindGame t.high a Q)
        SecAdvance.initial (fun _ => none, false) false := by
  simp only [blindGame, combined_bind, combined_liftBlind, startReveals_fixed, map_pure, pure_bind,
    executeGame, executeRun_combined, tgtOfNodes_table]
  rfl

theorem executeGame_observedFixed (t : Tables) (a : F5Adversary) (Q : Nat) :
    𝒮[(executeGame (tableTgt t.low)) t a Q] =
      𝒮[SecAdvance.sample LIFETIME >>= fun tape =>
        (fun out => gameView (advanceView ([], false) out)) <$>
        (tapeObserve (tableTgt t.low)) ((signingHistory (tableTgt t.low)) tape)
          (interleaved (BlindCore.fixedMonitor t.low t.residual) (blindGame t.high a Q)
            (fun _ => none, false)) (SecAdvance.initial, tape)] := by
  let p := interleaved (BlindCore.fixedMonitor t.low t.residual) (blindGame t.high a Q)
    (fun _ => none, false)
  have pre := congrArg (Functor.map gameView)
    (tapeObserve_advance_presample (tgt := tableTgt t.low) p SecAdvance.initial
      (signingHistory (tableTgt t.low)) LIFETIME)
  have rhs : 𝒮[SecAdvance.sample LIFETIME >>= fun tape =>
      (fun out => gameView (advanceView ([], false) out)) <$>
      (tapeObserve (tableTgt t.low)) ((signingHistory (tableTgt t.low)) tape) p (SecAdvance.initial, tape)] =
        𝒮[gameView <$> (trackAdvance (tableTgt t.low)) p (SecAdvance.initial, []) ([], false)] := by
    simpa only [evalSPMF_map, ← evalSPMF_map, map_bind, Functor.map_map] using pre
  refine Eq.trans ?_ rhs.symm
  simp only [executeGame_combined, combined_interleaved, advanceHandler_law, trackAdvance_empty,
    Bool.false_or, Functor.map_map, List.nil_append, gameView, p]

variable (tgt) in
noncomputable def compileTape {α : Type} (history : List HMsgDecoded)
    (p : OracleComp BlindGameSpec α) :
    SecCoverage.TapeState → OracleComp (BlindCore.Blind Address) (TapeObservation α) :=
  OracleComp.construct (fun x ts => pure ⟨⟨x, ts, [], false⟩, false⟩)
    (fun q _ tail ts => match q with
      | .inl q => do
        let (x, next) ← liftM ((SecCoverage.step tgt) q ts)
        (recordTapeStep tgt) history ts q x <$> tail x next
      | .inr q => do
        let x ← (BlindCore.Blind Address).query q
        tail x ts) p

noncomputable def moveMonitor {α : Type} (z : TapeObservation α × BindingState) :
    TapeObservation (α × BindingState) :=
  ⟨{value := (z.1.coverage.value, z.2), state := z.1.coverage.state,
    calls := z.1.coverage.calls, hit := z.1.coverage.hit}, z.1.advanced⟩

theorem compileTape_law {α : Type} (monitor : Monitor)
    (coin : ∀ (w : unifSpec.Domain) (b : BindingState),
      ((monitor (.inl (.inl (.inl w)))).run b) = (fun x => (x, b)) <$> query (spec := unifSpec) w)
    (history : List HMsgDecoded)
    (p : OracleComp BlindGameSpec α) (ts : SecCoverage.TapeState) (b : BindingState) :
    (tapeObserve tgt) history (interleaved monitor p b) ts =
      moveMonitor <$> ((simulateQ monitor ((compileTape tgt) history p ts)).run b) := by
  induction p using OracleComp.inductionOn generalizing ts b with
  | pure x =>
    simp only [interleaved, simulateQ_pure, StateT.run_pure, tapeObserve_pure, compileTape,
      construct_pure, map_pure, moveMonitor]
  | query_bind q k ih =>
    rw [interleaved, run_simulateQ_query_bind]
    cases q with
    | inl q =>
      change (tapeObserve tgt) history (SecAdvance.TapeSpec.query q >>= fun x =>
        interleaved monitor (k x) b) ts = _
      rw [tapeObserve_query_bind]
      simp only [compileTape, construct_query_bind, simulateQ_bind, StateT.run_bind, map_bind]
      have coins : ((simulateQ monitor (liftM ((SecCoverage.step tgt) q ts) :
          OracleComp (BlindCore.Blind Address) _)).run b) =
            (fun v => (v, b)) <$> (SecCoverage.step tgt) q ts := by
        induction ((SecCoverage.step tgt) q ts) using OracleComp.inductionOn with
        | pure x => simp only [liftM_pure, simulateQ_pure, StateT.run_pure, map_pure]
        | query_bind w f h =>
          rw [liftM_bind]
          change ((simulateQ monitor ((BlindCore.Blind Address).query (.inl (.inl (.inl w))) >>=
            fun x => liftM (f x))).run b) = _
          rw [run_simulateQ_query_bind, coin, bind_map_left, map_bind]
          exact bind_congr h
      rw [coins, bind_map_left]
      apply bind_congr; intro x
      rw [ih]; simp only [simulateQ_map, StateT.run_map, Functor.map_map]; rfl
    | inr q =>
      change (tapeObserve tgt) history ((liftM ((monitor q).run b) : OracleComp SecAdvance.TapeSpec _) >>=
        fun z => interleaved monitor (k z.1) z.2) ts = _
      rw [tapeObserve_bind, tapeObserve_coins]
      simp only [bind_map_left, compileTape, construct_query_bind, run_simulateQ_query_bind, map_bind]
      apply bind_congr; intro x
      rw [ih, Functor.map_map]; rfl

theorem compileTape_bind {α β : Type} (hist : List HMsgDecoded)
    (p : OracleComp BlindGameSpec α) (k : α → OracleComp BlindGameSpec β)
    (ts : SecCoverage.TapeState) :
    (compileTape tgt) hist (p >>= k) ts =
      (compileTape tgt) hist p ts >>= fun head => mergeTapeObservation head <$>
        (compileTape tgt) hist (k head.coverage.value) head.coverage.state := by
  induction p using OracleComp.inductionOn generalizing ts with
  | pure x =>
    simp only [pure_bind, compileTape, construct_pure]
    exact (id_map' _).symm
  | query_bind q f ih =>
    simp only [bind_assoc, compileTape, construct_query_bind]
    cases q with
    | inl q =>
      simp only [bind_assoc, bind_map_left]
      apply bind_congr; intro x
      change (recordTapeStep tgt) hist ts q x.1 <$> (compileTape tgt) hist (f x.1 >>= k) x.2 =
        ((compileTape tgt) hist (f x.1) x.2 >>= fun head =>
          mergeTapeObservation ((recordTapeStep tgt) hist ts q x.1 head) <$>
            (compileTape tgt) hist (k head.coverage.value) head.coverage.state)
      rw [ih, map_bind]
      apply bind_congr; intro head
      simp only [Functor.map_map]; congr 1; funext tail
      simp only [mergeTapeObservation, recordTapeStep, SecCoverage.record, List.append_assoc, Bool.or_assoc]
    | inr q =>
      simp only [bind_assoc]
      exact bind_congr (fun x => ih x ts)

theorem compileTape_liftBlind {α : Type} (hist : List HMsgDecoded)
    (p : OracleComp (BlindCore.Blind Address) α) (ts : SecCoverage.TapeState) :
    (compileTape tgt) hist (liftBlind p) ts = (fun x => TapeObservation.mk ⟨x, ts, [], false⟩ false) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp only [liftBlind, simulateQ_pure, compileTape, construct_pure, map_pure]
  | query_bind q k ih =>
    simp only [liftBlind, simulateQ_bind, simulateQ_spec_query, compileTape, construct_query_bind, map_bind]
    exact bind_congr (fun x => ih x)

/-! ### Tracking Fresh Residual Reads and Choosing a Shared Finite Footprint -/

open SecFinalTransfer (Tracks FreshReads)

theorem tracks_bind {α β : Type} (p : OracleComp (BlindCore.Blind Address) α)
    (k : α → OracleComp (BlindCore.Blind Address) β) (post : β → QueryCache HashSpec → Prop)
    (cache : QueryCache HashSpec) :
    Tracks (p >>= k) post cache ↔ Tracks p (fun x c => Tracks (k x) post c) cache := by
  induction p using OracleComp.inductionOn generalizing cache with
  | pure x => simp only [pure_bind, Tracks, construct_pure]
  | query_bind q f ih =>
    rw [bind_assoc]
    simp only [Tracks, construct_query_bind]
    rcases q with (⟨⟨coin | r⟩ | access⟩ | ⟨r, target⟩)
    all_goals first
      | exact forall_congr' (fun x => ih x _)
      | exact and_congr_right (fun _ => forall_congr' (fun x => ih x _))

theorem tracks_mono {α : Type} (p : OracleComp (BlindCore.Blind Address) α)
    (post next : α → QueryCache HashSpec → Prop) (cache : QueryCache HashSpec)
    (changePost : ∀ x c, post x c → next x c) (tracked : Tracks p post cache) :
    Tracks p next cache := by
  induction p using OracleComp.inductionOn generalizing cache with
  | pure x => exact changePost x cache tracked
  | query_bind q f ih =>
    simp only [Tracks, construct_query_bind] at tracked ⊢
    rcases q with (⟨w | access⟩ | ⟨r, target⟩)
    · cases w with
      | inl coin => exact fun x => ih x _ (tracked x)
      | inr q => exact ⟨tracked.1, fun x => ih x _ (tracked.2 x)⟩
    · exact fun x => ih x _ (tracked x)
    · exact ⟨tracked.1, fun x => ih x _ (tracked.2 x)⟩

abbrev TracksCache {α : Type} (get : α → SecBlindGame.State Address)
    (p : OracleComp (BlindCore.Blind Address) α) (cache : QueryCache HashSpec) : Prop :=
  Tracks p (fun x c => c = (get x).cache) cache

theorem readResidual_tracks (q : Query) (target : Option Address)
    (s : SecBlindGame.State Address) (fresh : s.cache q = none) :
    TracksCache Prod.snd (SecBlindGame.readResidual q target s) s.cache := by
  cases target <;> simp only [SecBlindGame.readResidual, SecBlindGame.raw, BlindCore.test] <;> exact ⟨fresh, fun _ => rfl⟩

theorem request_tracks (hi : SecBlindGame.HighTable Address) (q : Query)
    (s : SecBlindGame.State Address) :
    TracksCache Prod.snd (SecBlindGame.request decode hi q s) s.cache := by
  cases cached : s.cache q with
  | some _ => simp only [SecBlindGame.request, cached]; rfl
  | none =>
    cases frame : decode q with
    | none => simpa only [SecBlindGame.request, cached, frame] using readResidual_tracks q none s cached
    | some f =>
      cases ins : SecBlindGame.inspect s.seen f.inputs with
      | known =>
        simp only [SecBlindGame.request, cached, frame, ins, SecBlindGame.disclose]
        exact fun _ => rfl
      | different =>
        simpa only [SecBlindGame.request, cached, frame, ins] using
          readResidual_tracks q (some f.site) s cached
      | guess d x =>
        simp only [SecBlindGame.request, cached, frame, ins, BlindCore.probe]
        exact fun _ => readResidual_tracks q (some f.site) s cached

theorem readWotsGrind_tracks (wire : Nat → Query) (l : Fin 4) (target : Nat)
    (fuel start : Nat) (s : SecBlindGame.State Address) :
    TracksCache Prod.snd (readWotsGrind wire l target fuel start s) s.cache := by
  induction fuel generalizing start s with
  | zero => rfl
  | succ fuel ih =>
    have step : TracksCache Prod.snd (readSignHash (wire start) s) s.cache := by
      cases cached : s.cache (wire start) with
      | none => simpa only [readSignHash, cached] using readResidual_tracks (wire start) none s cached
      | some _ => simp only [readSignHash, cached]; rfl
    simp only [readWotsGrind, tracks_bind]
    refine tracks_mono _ _ _ _ ?_ step
    rintro ⟨x, next⟩ _ rfl
    split
    · rfl
    · exact ih _ next

theorem exposeSites_tracks (sites : List Address) (seen : BlindCore.Record Address)
    (cache : QueryCache HashSpec) {post : BlindCore.Record Address → QueryCache HashSpec → Prop}
    (stable : ∀ s, post s cache) : Tracks (exposeSites sites seen) post cache := by
  induction sites generalizing seen with
  | nil => exact stable _
  | cons a sites ih =>
    simp only [exposeSites, SecBlindGame.disclose, Tracks, construct_query_bind]
    exact fun _ => ih _

theorem openLayer_tracks (d : HMsgDecoded) (l : Fin 4)
    (s : SecBlindGame.State Address) :
    TracksCache (fun x => x.2.2) (openLayer d l s) s.cache := by
  change Tracks (exposeSites (earlySites d l) s.seen >>= _) _ s.cache
  rw [tracks_bind]
  apply exposeSites_tracks; intro seen
  let circuit := {s with seen := seen}
  let wire := wotsWire (recordTable seen) d l
  let target := tableCarryTarget (recordTable seen) d l
  change Tracks (readWotsGrind wire l target (htGm l + 1) 0 circuit >>= _) _ circuit.cache
  rw [tracks_bind]
  refine tracks_mono _ _ _ _ ?_ (readWotsGrind_tracks wire l target (htGm l + 1) 0 circuit)
  rintro ⟨_ | ⟨ctr, answer⟩, next⟩ _ rfl
  · rfl
  · rw [tracks_bind]; exact exposeSites_tracks _ _ _ (fun _ => rfl)

attribute [local irreducible] Tracks exposeSites bgsOpens in
theorem openSign_tracks (row : Row) (s : SecBlindGame.State Address) :
    TracksCache (fun x => x.2.2) ((openSign tgt) row s) s.cache := by
  cases stop : (SecAdvance.stop tgt) row with
  | none => simp only [openSign, stop]; unfold TracksCache Tracks; rfl
  | some ctr =>
    simp only [openSign, stop]
    unfold TracksCache
    generalize decodeHMsg (row.2 (Fin.ofNat _ ctr)) = d
    rw [tracks_bind]; refine tracks_mono _ _ _ _ ?_ (openLayer_tracks d 0 s)
    rintro ⟨_ | l0, _, s0⟩ _ rfl; · unfold Tracks; rfl
    dsimp only; rw [tracks_bind]; refine tracks_mono _ _ _ _ ?_ (openLayer_tracks d 1 s0)
    rintro ⟨_ | l1, _, s1⟩ _ rfl; · unfold Tracks; rfl
    dsimp only; rw [tracks_bind]; refine tracks_mono _ _ _ _ ?_ (openLayer_tracks d 2 s1)
    rintro ⟨_ | l2, _, s2⟩ _ rfl; · unfold Tracks; rfl
    dsimp only; rw [tracks_bind]; refine tracks_mono _ _ _ _ ?_ (openLayer_tracks d 3 s2)
    rintro ⟨_ | l3, _, s3⟩ _ rfl; · unfold Tracks; rfl
    dsimp only; rw [tracks_bind]
    exact exposeSites_tracks _ _ _ (fun _ => by unfold Tracks; rfl)

def GameTracks {α : Type} (p : OracleComp BlindGameSpec α)
    (post : α → QueryCache HashSpec → Prop) : QueryCache HashSpec → Prop :=
  OracleComp.construct post (fun q _ tail cache =>
    match q with
    | .inr (.inl (.inl (.inr r))) => cache r = none ∧ ∀ x, tail x (cache.cacheQuery r x)
    | .inr (.inr (r, _)) => cache r = none ∧ ∀ x, tail x (cache.cacheQuery r x)
    | _ => ∀ x, tail x cache) p

theorem gameTracks_bind {α β : Type} (p : OracleComp BlindGameSpec α)
    (k : α → OracleComp BlindGameSpec β) (post : β → QueryCache HashSpec → Prop)
    (cache : QueryCache HashSpec) :
    GameTracks (p >>= k) post cache ↔ GameTracks p (fun x c => GameTracks (k x) post c) cache := by
  induction p using OracleComp.inductionOn generalizing cache with
  | pure x => simp only [pure_bind, GameTracks, construct_pure]
  | query_bind q f ih =>
    rw [bind_assoc]
    simp only [GameTracks, construct_query_bind]
    rcases q with (left | (⟨⟨coin | r⟩ | access⟩ | ⟨r, target⟩))
    all_goals first
      | exact forall_congr' (fun x => ih x _)
      | exact and_congr_right (fun _ => forall_congr' (fun x => ih x _))

theorem gameTracks_liftBlind {α : Type} (p : OracleComp (BlindCore.Blind Address) α)
    (post : α → QueryCache HashSpec → Prop) (cache : QueryCache HashSpec) :
    GameTracks (liftBlind p) post cache ↔ Tracks p post cache := by
  induction p using OracleComp.inductionOn generalizing cache with
  | pure x => simp only [liftBlind, simulateQ_pure, GameTracks, Tracks, construct_pure]
  | query_bind q k ih =>
    simp only [liftBlind, simulateQ_bind, simulateQ_spec_query, GameTracks, Tracks, construct_query_bind]
    rcases q with (⟨⟨coin | r⟩ | access⟩ | ⟨r, target⟩)
    all_goals first
      | exact forall_congr' (fun x => ih x _)
      | exact and_congr_right (fun _ => forall_congr' (fun x => ih x _))

theorem tracks_liftCoins {α : Type} (p : ProbComp α) (cache : QueryCache HashSpec)
    (post : α → QueryCache HashSpec → Prop) (stable : ∀ x, post x cache) :
    Tracks (liftM p : OracleComp (BlindCore.Blind Address) α) post cache := by
  induction p using OracleComp.inductionOn with
  | pure x => simpa only [liftM_pure, Tracks, construct_pure] using stable x
  | query_bind q k ih =>
    rw [liftM_bind]
    change Tracks ((liftM ((BlindCore.Blind Address).query (.inl (.inl (.inl q)))) :
      OracleComp (BlindCore.Blind Address) _) >>= fun x => liftM (k x)) post cache
    simp only [Tracks, construct_query_bind]
    exact ih

theorem compileTape_tracks {α : Type} (history : List HMsgDecoded)
    (p : OracleComp BlindGameSpec α) (ts : SecCoverage.TapeState)
    (post : α → QueryCache HashSpec → Prop) (cache : QueryCache HashSpec)
    (tracked : GameTracks p post cache) :
    Tracks ((compileTape tgt) history p ts) (fun z c => post z.coverage.value c) cache := by
  induction p using OracleComp.inductionOn generalizing ts cache with
  | pure x => exact tracked
  | query_bind q k ih =>
    simp only [GameTracks, construct_query_bind] at tracked
    simp only [compileTape, construct_query_bind]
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

abbrev GameKeepsCache {α : Type} (p : OracleComp BlindGameSpec (α × BlindGameState))
    (s : BlindGameState) : Prop :=
  GameTracks p (fun z c => c = z.2.circuit.cache) s.circuit.cache

theorem gameTracks_tapeQuery {q : SecAdvance.TapeSpec.Domain}
    (post : SecAdvance.TapeSpec.Range q → QueryCache HashSpec → Prop) (cache : QueryCache HashSpec) :
    GameTracks (BlindGameSpec.query (.inl q)) post cache ↔ ∀ x, post x cache := by
  nth_rewrite 1 [← bind_pure (liftM (BlindGameSpec.query (.inl q)) : OracleComp BlindGameSpec _)]
  simp only [GameTracks, construct_query_bind, construct_pure]; rfl

theorem blindStep_tracks (hi : SecBlindGame.HighTable Address) (q : GameSpec.Domain)
    (s : BlindGameState) : GameKeepsCache ((blindStep tgt) hi q s) s := by
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [blindStep, GameKeepsCache, GameTracks, construct_query_bind, construct_pure, eq_self]
    exact fun _ => True.intro
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true]; rfl
    · by_cases tag : tagOf q = 3
      · simp only [blindStep, room, tag, if_false, if_true, GameKeepsCache, GameTracks,
          construct_query_bind, construct_pure, eq_self]
        exact fun _ => True.intro
      · simp only [blindStep, room, tag, if_false, GameKeepsCache, gameTracks_bind,
          gameTracks_liftBlind]
        exact tracks_mono _ _ _ _ (fun _ _ h => h) (request_tracks hi q s.circuit)
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true]; rfl
    · simp only [blindStep, cap, if_false, GameKeepsCache, gameTracks_bind]
      rw [gameTracks_tapeQuery]; intro row
      rw [gameTracks_liftBlind]
      refine tracks_mono _ _ _ _ ?_ (openSign_tracks row s.circuit)
      rintro ⟨reply, cost, circuit⟩ _ rfl
      split <;> rfl

theorem gameTracks_mono {α : Type} (p : OracleComp BlindGameSpec α)
    (post next : α → QueryCache HashSpec → Prop) (cache : QueryCache HashSpec)
    (changePost : ∀ x c, post x c → next x c) (tracked : GameTracks p post cache) :
    GameTracks p next cache := by
  induction p using OracleComp.inductionOn generalizing cache with
  | pure x => exact changePost x cache tracked
  | query_bind q f ih =>
    simp only [GameTracks, construct_query_bind] at tracked ⊢
    rcases q with (left | (⟨⟨coin | r⟩ | access⟩ | ⟨r, target⟩))
    all_goals first
      | exact fun x => ih x _ (tracked x)
      | exact ⟨tracked.1, fun x => ih x _ (tracked.2 x)⟩

theorem blindRun_tracks (hi : SecBlindGame.HighTable Address) {α : Type}
    (p : OracleComp GameSpec α) (s : BlindGameState) :
    GameKeepsCache ((blindRun tgt) hi p s) s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp only [blindRun, construct_pure]; rfl
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, GameKeepsCache, gameTracks_bind]
    refine gameTracks_mono _ _ _ _ ?_ (blindStep_tracks hi q s)
    rintro ⟨_ | answer, next⟩ _ rfl
    · rfl
    · exact ih answer next

/-- The compiled run after the start reveals `v` (keygen root and the two level-7 sites). -/
noncomputable def compiledTail (t : Nat → Nat) (hist : List HMsgDecoded)
    (hi : SecBlindGame.HighTable Address) (a : F5Adversary) (Q : Nat)
    (v : BitVec 256 × BitVec 256 × BitVec 256) (ts : SecCoverage.TapeState) :
    OracleComp (BlindCore.Blind Address) (TapeObservation (Option GameOutput × BlindGameState)) :=
  mergeTapeObservation (TapeObservation.mk ⟨v, ts, [], false⟩ false) <$>
    (compileTape t) hist ((blindRun (tgtOfNodes v.2.1 v.2.2)) hi
      (queryGame a (packNode16 (merkleWords v.1)))
      ⟨⟨startSeen v.1 v.2.1 v.2.2, ∅⟩, Q - KEYGEN_CALLS, [], []⟩) ts

theorem compileTape_blindGame (hist : List HMsgDecoded) (hi : SecBlindGame.HighTable Address)
    (a : F5Adversary) (Q : Nat) (ts : SecCoverage.TapeState) :
    (compileTape tgt) hist (blindGame hi a Q) ts =
      startReveals >>= fun v => compiledTail tgt hist hi a Q v ts := by
  simp only [blindGame, compileTape_bind, compileTape_liftBlind, bind_map_left, compiledTail]

/-- Table-independent compiled game: the gate target and signing history are computed from
    the revealed level-7 labels. -/
noncomputable def compiledGame (hi : SecBlindGame.HighTable Address) (a : F5Adversary) (Q : Nat)
    (tape : List Row) :
    OracleComp (BlindCore.Blind Address) (TapeObservation (Option GameOutput × BlindGameState)) :=
  startReveals >>= fun v =>
    compiledTail (tgtOfNodes v.2.1 v.2.2) ((signingHistory (tgtOfNodes v.2.1 v.2.2)) tape) hi a Q v
      (SecAdvance.initial, tape)

theorem compiledGame_monitor (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (a : F5Adversary) (Q : Nat) (tape : List Row) (b : BindingState) :
    (simulateQ (BlindCore.monitor g) (compiledGame hi a Q tape)).run b =
      (simulateQ (BlindCore.monitor g) ((compileTape (tableTgt g)) ((signingHistory (tableTgt g)) tape)
        (blindGame hi a Q) (SecAdvance.initial, tape))).run b := by
  obtain ⟨st, bad⟩ := b
  rw [compileTape_blindGame, compiledGame, simulateQ_bind, simulateQ_bind, StateT.run_bind,
    StateT.run_bind, startReveals_monitor, pure_bind, pure_bind]
  simp only [tgtOfNodes_table]

theorem compiledGame_fixed (g : BlindCore.Table Address) (r : Hash) (hi : SecBlindGame.HighTable Address)
    (a : F5Adversary) (Q : Nat) (tape : List Row) (b : BindingState) :
    (simulateQ (BlindCore.fixedMonitor g r) (compiledGame hi a Q tape)).run b =
      (simulateQ (BlindCore.fixedMonitor g r) ((compileTape (tableTgt g)) ((signingHistory (tableTgt g)) tape)
        (blindGame hi a Q) (SecAdvance.initial, tape))).run b := by
  obtain ⟨st, bad⟩ := b
  rw [compileTape_blindGame, compiledGame, simulateQ_bind, simulateQ_bind, StateT.run_bind,
    StateT.run_bind, startReveals_fixed, pure_bind, pure_bind]
  simp only [tgtOfNodes_table]

theorem compiledTail_fresh (t : Nat → Nat) (hist : List HMsgDecoded)
    (hi : SecBlindGame.HighTable Address) (a : F5Adversary) (Q : Nat)
    (v : BitVec 256 × BitVec 256 × BitVec 256) (ts : SecCoverage.TapeState) :
    FreshReads (compiledTail t hist hi a Q v ts) ∅ := by
  have h := compileTape_tracks (tgt := t) hist ((blindRun (tgtOfNodes v.2.1 v.2.2)) hi
      (queryGame a (packNode16 (merkleWords v.1)))
      ⟨⟨startSeen v.1 v.2.1 v.2.2, ∅⟩, Q - KEYGEN_CALLS, [], []⟩) ts (fun _ _ => True) ∅
    (gameTracks_mono _ _ _ _ (fun _ _ _ => True.intro) (blindRun_tracks hi _ _))
  change Tracks (_ <$> _) (fun _ _ => True) ∅
  rw [map_eq_bind_pure_comp, tracks_bind]
  exact tracks_mono _ _ _ _ (fun _ _ _ => by simp only [Function.comp_apply, Tracks, construct_pure]) h

theorem compiledGame_fresh (hi : SecBlindGame.HighTable Address) (a : F5Adversary)
    (Q : Nat) (tape : List Row) :
    FreshReads (compiledGame hi a Q tape) ∅ := by
  change Tracks (startReveals >>= _) (fun _ _ => True) ∅
  simp only [startReveals, SecBlindGame.disclose, tracks_bind]
  intro root n0 n1
  exact compiledTail_fresh _ _ hi a Q _ _

noncomputable def residualFootprint (a : F5Adversary) (Q : Nat) : Finset Query :=
  SecTransfer.footprint (do
    let tape ← (liftM (SecAdvance.sample LIFETIME) : OracleComp World _)
    let tables ← (liftM ($ᵗ (BlindCore.Table Address × SecBlindGame.HighTable Address)) :
      OracleComp World _)
    (simulateQ (SecFinalTransfer.worldMonitor tables.1) (compiledGame tables.2 a Q tape)).run
      (fun _ => none, false))

theorem compiledGame_covered (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (Q : Nat) (tape : List Row)
    (draw : tape ∈ support (SecAdvance.sample LIFETIME))
    (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address) :
    SecTransfer.footprint ((simulateQ (SecFinalTransfer.worldMonitor g) (compiledGame hi a Q tape)).run
      (fun _ => none, false)) ⊆ commonQueries layout image a (residualFootprint a Q) := by
  let run (t : List Row) (tables : BlindCore.Table Address × SecBlindGame.HighTable Address) :=
    (simulateQ (SecFinalTransfer.worldMonitor tables.1) (compiledGame tables.2 a Q t)).run
      (fun _ => none, false)
  let draws : ProbComp (BlindCore.Table Address × SecBlindGame.HighTable Address) := $ᵗ _
  exact ((SecTransfer.footprint_after_coins draws (run tape) (g, hi) (by simp [draws])).trans
    (SecTransfer.footprint_after_coins _ (fun t => (liftM draws : OracleComp World _) >>= run t)
      tape draw)).trans (residual_in_common layout image a _)

theorem tape_fixed_eager (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (Q : Nat) (tape : List Row)
    (draw : tape ∈ support (SecAdvance.sample LIFETIME))
    (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address) :
    let E := commonQueries layout image a (residualFootprint a Q)
    𝒮[(tapeObserve (tableTgt g)) ((signingHistory (tableTgt g)) tape) (tapeBlindGame g hi a Q) (SecAdvance.initial, tape)] =
      𝒮[($ᵗ Words E) >>= fun words =>
        (tapeObserve (tableTgt g)) ((signingHistory (tableTgt g)) tape)
          (interleaved (BlindCore.fixedMonitor g (SecTransfer.extend E ∅ words)) (blindGame hi a Q)
            (fun _ => none, false)) (SecAdvance.initial, tape)] := by
  intro E
  let b : BindingState := (fun _ => none, false)
  have online : (tapeObserve (tableTgt g)) ((signingHistory (tableTgt g)) tape) (tapeBlindGame g hi a Q) (SecAdvance.initial, tape) =
      moveMonitor <$> ((simulateQ (BlindCore.monitor g) (compiledGame hi a Q tape)).run b) := by
    rw [compiledGame_monitor]
    exact compileTape_law (BlindCore.monitor g) (fun _ _ => rfl) _ _ _ _
  rw [online]
  have fixed (words : Words E) :
      (tapeObserve (tableTgt g)) ((signingHistory (tableTgt g)) tape)
        (interleaved (BlindCore.fixedMonitor g (SecTransfer.extend E ∅ words)) (blindGame hi a Q) b)
        (SecAdvance.initial, tape) =
      moveMonitor <$> ((simulateQ (BlindCore.fixedMonitor g (SecTransfer.extend E ∅ words))
        (compiledGame hi a Q tape)).run b) := by
    rw [compiledGame_fixed]
    exact compileTape_law (BlindCore.fixedMonitor g (SecTransfer.extend E ∅ words)) (fun _ _ => rfl) _ _ _ _
  change 𝒮[moveMonitor <$> _] = 𝒮[($ᵗ Words E) >>= fun words =>
    (tapeObserve (tableTgt g)) ((signingHistory (tableTgt g)) tape)
      (interleaved (BlindCore.fixedMonitor g (SecTransfer.extend E ∅ words)) (blindGame hi a Q) b)
      (SecAdvance.initial, tape)]
  simp only [fixed, ← map_bind, evalSPMF_map]
  exact congrArg (Functor.map moveMonitor)
    (SecFinalTransfer.monitorEager g _ b (compiledGame_fresh hi a Q tape) E
      (compiledGame_covered layout image a Q tape draw g hi))

def observedWin (z : ObservedWorld × SecretKey) : Prop :=
  ∃ x, z.1.1.coverage.value.1.1 = some x ∧ Won x z.1.1.coverage.value.1.2.log

def bindingFlag (z : ObservedWorld × SecretKey) : Prop :=
  z.1.1.coverage.value.2.2 = true

open private same_mean from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem transfer_to_observed_win (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (Q : Nat) (enough : KEYGEN_CALLS ≤ Q) :
    Pr[CutWin Won Q | plantedRun layout image a (residualFootprint a Q)] ≤
      Pr[fun z => observedWin z ∨ observedKey z ∨ observedAdvance z ∨ bindingFlag z | observedWithKey a Q] := by
  refine (plantedRun_compare layout image a _ Q enough).trans_eq ?_
  let E := commonQueries layout image a (residualFootprint a Q)
  let run (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
      (words : Words E) (tape : List Row) :=
    (tapeObserve (tableTgt g)) ((signingHistory (tableTgt g)) tape)
      (interleaved (BlindCore.fixedMonitor g (SecTransfer.extend E ∅ words)) (blindGame hi a Q)
        (fun _ => none, false)) (SecAdvance.initial, tape)
  let draw (sk : SecretKey) : ProbComp (ObservedWorld × SecretKey) := do
    let g ← $ᵗ BlindCore.Table Address
    let hi : SecBlindGame.HighTable Address := fun _ => 0
    let tape ← SecAdvance.sample LIFETIME
    let word ← $ᵗ Words E
    let out ← run g hi word tape
    pure ((out, g, hi), sk)
  let event (z : ObservedWorld × SecretKey) :=
    observedWin z ∨ observedKey z ∨ observedAdvance z ∨ bindingFlag z
  have move (t : Tables) (out : ObservedGame) (g : BlindCore.Table Address)
      (hi : SecBlindGame.HighTable Address) :
      MonitorWin t Won (gameView (advanceView ([], false) out)) ↔ event ((out, g, hi), t.key) := by
    rfl
  have mixed :
      Pr[fun z => MonitorWin z.1 Won z.2 |
        tableDraw layout image a (residualFootprint a Q) >>= fun t => (fun out => (t, out)) <$>
          (executeGame (tableTgt t.low)) t a Q] =
      Pr[event | ($ᵗ SecretKey) >>= draw] := by
    simp only [tableDraw, bind_assoc, pure_bind, probEvent_bind_eq_expectedValue]
    apply expectedValue_congr_of_support; intro sk _
    let k (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address) : ProbComp _ := do
      let words ← $ᵗ Words E
      let tape ← SecAdvance.sample LIFETIME
      let out ← run g hi words tape
      pure ((out, g, hi), sk)
    have folded :
        expectedValue ($ᵗ Words Address) (fun seeds =>
          expectedValue ($ᵗ Words Address) (fun rows =>
            expectedValue ($ᵗ Words E) (fun ordinary =>
              Pr[fun z => MonitorWin z.1 Won z.2 |
                (fun out => (⟨E, structured_in_common layout image a _, sk, seeds, rows, ordinary⟩, out)) <$>
                  (executeGame (tableTgt (Tables.low
                    ⟨E, structured_in_common layout image a _, sk, seeds, rows, ordinary⟩)))
                    ⟨E, structured_in_common layout image a _, sk, seeds, rows, ordinary⟩ a Q]))) =
        Pr[event | ($ᵗ Words Address) >>= fun seeds =>
          ($ᵗ Words Address) >>= fun rows => k (labels (lowHalf seeds) rows) (highHalf rows)] := by
      simp only [k, probEvent_bind_eq_expectedValue, probEvent_map]
      apply expectedValue_congr_of_support; intro seeds _
      apply expectedValue_congr_of_support; intro rows _
      apply expectedValue_congr_of_support; intro ordinary _
      let t : Tables := ⟨E, structured_in_common layout image a _, sk, seeds, rows, ordinary⟩
      change Pr[MonitorWin t Won | (executeGame (tableTgt t.low)) t a Q] = _
      rw [← probEvent_evalSPMF, executeGame_observedFixed, probEvent_evalSPMF,
        probEvent_bind_eq_expectedValue]
      apply expectedValue_congr_of_support; intro tape _
      rw [probEvent_map, ← probEvent_bind_eq_expectedValue, ← map_eq_pure_bind, probEvent_map]
      change Pr[(MonitorWin t Won ∘ fun out => gameView (advanceView ([], false) out)) |
        run t.low t.high ordinary tape] = _
      exact probEvent_ext (fun out _ => move t out _ _)
    rw [folded, ← probEvent_evalSPMF, plantedLabels_law k, probEvent_evalSPMF]
    simp only [draw, probEvent_bind_eq_expectedValue]
    apply expectedValue_congr_of_support; intro g _
    rw [show k g (fun _ => 0) = ($ᵗ Words E) >>= fun w => SecAdvance.sample LIFETIME >>= fun tape =>
      run g (fun _ => 0) w tape >>= fun out => pure ((out, g, fun _ => 0), sk) from rfl]
    rw [← probEvent_evalSPMF, evalSPMF_bind_bind_swap, probEvent_evalSPMF]
    simp only [probEvent_bind_eq_expectedValue]
  rw [mixed]
  have swap := evalSPMF_bind_bind_swap ($ᵗ SecretKey) (sampleObservedWorld a Q)
    (fun sk world => pure (world, sk))
  have swapEvent : Pr[event | ($ᵗ SecretKey) >>= fun sk =>
      sampleObservedWorld a Q >>= fun world => pure (world, sk)] =
      Pr[event | observedWithKey a Q] := by
    simp only [observedWithKey, map_eq_pure_bind]
    simpa only [probEvent_evalSPMF] using congrArg (fun law => Pr[event | law]) swap
  rw [← swapEvent]
  simp only [draw, sampleObservedWorld, sampleObservedGame, probEvent_bind_eq_expectedValue,
    bind_assoc, pure_bind]
  apply expectedValue_congr_of_support; intro sk _
  apply expectedValue_congr_of_support; intro g _
  apply expectedValue_congr_of_support; intro tape drawTape
  rw [← SecCoverage.mean_bind]
  exact same_mean (tape_fixed_eager layout image a Q tape drawTape g (fun _ => 0)).symm _

/-! ### Charging Binding Probes to the Public Query Trace -/

theorem compileTape_left (hist : List HMsgDecoded) (q : SecAdvance.TapeSpec.Domain)
    (ts : SecCoverage.TapeState) :
    (compileTape tgt) hist (BlindGameSpec.query (.inl q)) ts =
      (fun z : SecAdvance.TapeSpec.Range q × SecCoverage.TapeState =>
        (recordTapeStep tgt) hist ts q z.1 ⟨⟨z.1, z.2, [], false⟩, false⟩) <$>
        (liftM ((SecCoverage.step tgt) q ts) : OracleComp (BlindCore.Blind Address) _) := by
  nth_rewrite 1 [← bind_pure (liftM (BlindGameSpec.query (.inl q)) : OracleComp BlindGameSpec _)]
  simp only [compileTape, construct_query_bind, construct_pure, map_eq_pure_bind, pure_bind]

theorem compileTape_support {α : Type} (hist : List HMsgDecoded)
    (p : OracleComp BlindGameSpec α) (ts : SecCoverage.TapeState)
    (z : TapeObservation α) (ran : z ∈ support ((compileTape tgt) hist p ts)) :
    z.coverage.value ∈ support p := by
  induction p using OracleComp.inductionOn generalizing ts z with
  | pure x =>
    simp only [compileTape, construct_pure, mem_support_pure_iff] at ran ⊢
    exact congrArg (fun z => z.coverage.value) ran
  | query_bind q k ih =>
    simp only [compileTape, construct_query_bind] at ran
    rw [mem_support_bind_iff]
    cases q with
    | inl q =>
      rw [mem_support_bind_iff] at ran
      obtain ⟨x, _, h⟩ := ran
      rw [support_map] at h
      obtain ⟨out, step, rfl⟩ := h
      exact ⟨x.1, by simp, ih x.1 x.2 out step⟩
    | inr q =>
      rw [mem_support_bind_iff] at ran
      obtain ⟨x, _, step⟩ := ran
      exact ⟨x, by simp, ih x ts _ step⟩

def FreeOfBindingCharge {α : Type} (p : OracleComp (BlindCore.Blind Address) α) : Prop :=
  ∀ (g : BlindCore.Table Address) (out : α × Nat), out ∈ support (BlindCore.billed g p) → out.2 = 0

theorem free_pure {α : Type} (x : α) : FreeOfBindingCharge (pure x) := by
  intro g out ran
  rw [BlindCore.billed_pure, mem_support_pure_iff] at ran
  exact congrArg Prod.snd ran

theorem free_bind {α β : Type} (p : OracleComp (BlindCore.Blind Address) α)
    (k : α → OracleComp (BlindCore.Blind Address) β) (first : FreeOfBindingCharge p)
    (rest : ∀ x, FreeOfBindingCharge (k x)) : FreeOfBindingCharge (p >>= k) := by
  intro g out ran
  rw [BlindCore.billed_bind, mem_support_bind_iff] at ran
  obtain ⟨head, hr, tail⟩ := ran
  rw [support_map] at tail
  obtain ⟨endValue, ht, rfl⟩ := tail
  exact Nat.add_eq_zero_iff.mpr ⟨rest head.1 g endValue ht, first g head hr⟩

theorem free_map {α β : Type} (f : α → β) (p : OracleComp (BlindCore.Blind Address) α)
    (free : FreeOfBindingCharge p) : FreeOfBindingCharge (f <$> p) := by
  rw [map_eq_pure_bind]
  exact free_bind _ _ free (fun _ => free_pure _)

theorem free_coins {α : Type} (p : ProbComp α) :
    FreeOfBindingCharge (liftM p : OracleComp (BlindCore.Blind Address) α) := by
  induction p using OracleComp.inductionOn with
  | pure x => simpa only [liftM_pure] using free_pure x
  | query_bind q k ih =>
    rw [liftM_bind]
    change FreeOfBindingCharge ((liftM ((BlindCore.Blind Address).query (.inl (.inl (.inl q)))) :
      OracleComp (BlindCore.Blind Address) _) >>= fun x => liftM (k x))
    refine free_bind _ _ ?_ ih
    intro g out ran
    have bill : BlindCore.billed g ((BlindCore.Blind Address).query (.inl (.inl (.inl q)))) =
        (fun x => (x, 0)) <$> (query (spec := unifSpec) q) := rfl
    rw [bill, support_map] at ran
    obtain ⟨_, _, rfl⟩ := ran; rfl

theorem free_disclose (a : Address) : FreeOfBindingCharge (SecBlindGame.disclose a) := by
  intro g out ran
  change out ∈ support (pure (g a, 0) : ProbComp _) at ran
  rw [mem_support_pure_iff] at ran
  exact congrArg Prod.snd ran

theorem free_expose (sites : List Address) (seen : BlindCore.Record Address) :
    FreeOfBindingCharge (exposeSites sites seen) := by
  induction sites generalizing seen with
  | nil => exact free_pure seen
  | cons a sites ih => exact free_bind _ _ (free_disclose a) (fun _ => ih _)

theorem free_readSign (q : Query) (s : SecBlindGame.State Address) :
    FreeOfBindingCharge (readSignHash q s) := by
  cases hq : s.cache q with
  | some _ => simpa only [readSignHash, hq] using free_pure (_, s)
  | none =>
    simp only [readSignHash, hq, SecBlindGame.readResidual]
    refine free_bind _ _ ?_ (fun _ => free_pure _)
    intro g out ran
    change out ∈ support ((fun x => (x, 0)) <$> ($ᵗ BitVec 256)) at ran
    rw [support_map] at ran
    obtain ⟨_, _, rfl⟩ := ran; rfl

theorem free_readGrind (wire : Nat → Query) (l : Fin 4) (target fuel start : Nat)
    (s : SecBlindGame.State Address) :
    FreeOfBindingCharge (readWotsGrind wire l target fuel start s) := by
  induction fuel generalizing start s with
  | zero => exact free_pure (_, s)
  | succ fuel ih =>
    apply free_bind _ _ (free_readSign (wire start) s)
    rintro ⟨x, next⟩
    by_cases accept : wotsAcceptAns l x target = true
    · simpa only [accept, if_true] using free_pure (some (start, x), next)
    · simpa only [accept, Bool.false_eq_true, if_false] using ih (start + 1) next

theorem free_openLayer (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) :
    FreeOfBindingCharge (openLayer d l s) := by
  apply free_bind _ _ (free_expose (earlySites d l) s.seen)
  intro seen
  apply free_bind _ _ (free_readGrind _ l _ (htGm l + 1) 0 _)
  rintro ⟨_ | ⟨c, y⟩, next⟩
  · exact free_pure _
  · exact free_bind _ _ (free_expose (layerOpens d l y) next.seen) (fun _ => free_pure _)

theorem free_openSign (row : Row) (s : SecBlindGame.State Address) :
    FreeOfBindingCharge ((openSign tgt) row s) := by
  cases stop : (SecAdvance.stop tgt) row with
  | none => simpa only [openSign, stop] using free_pure (none, 1 + (FTS_MAX_CTR + 1), s)
  | some ctr =>
    let d := decodeHMsg (row.2 (Fin.ofNat _ ctr))
    simp only [openSign, stop]
    apply free_bind _ _ (free_openLayer d 0 s)
    rintro ⟨_ | l0, _, s0⟩; · exact free_pure _
    apply free_bind _ _ (free_openLayer d 1 s0)
    rintro ⟨_ | l1, _, s1⟩; · exact free_pure _
    apply free_bind _ _ (free_openLayer d 2 s1)
    rintro ⟨_ | l2, _, s2⟩; · exact free_pure _
    apply free_bind _ _ (free_openLayer d 3 s2)
    rintro ⟨_ | l3, _, s3⟩; · exact free_pure _
    exact free_bind _ _ (free_expose (bgsOpens d) s3.seen) (fun _ => free_pure _)

theorem free_startReveals : FreeOfBindingCharge startReveals :=
  free_bind _ _ (free_disclose _) fun _ => free_bind _ _ (free_disclose _) fun _ =>
    free_bind _ _ (free_disclose _) fun _ => free_pure _

theorem compileTape_pure {α : Type} (hist : List HMsgDecoded) (x : α)
    (ts : SecCoverage.TapeState) :
    (compileTape tgt) hist (pure x) ts = pure ⟨⟨x, ts, [], false⟩, false⟩ := by
  simp only [compileTape, construct_pure]

theorem compileTape_map {α β : Type} (hist : List HMsgDecoded) (f : α → β)
    (p : OracleComp BlindGameSpec α) (ts : SecCoverage.TapeState) :
    (compileTape tgt) hist (f <$> p) ts =
      (fun z => TapeObservation.mk
        ⟨f z.coverage.value, z.coverage.state, z.coverage.calls, z.coverage.hit⟩ z.advanced) <$>
        (compileTape tgt) hist p ts := by
  rw [map_eq_pure_bind, compileTape_bind]
  simp only [compileTape_pure, map_eq_pure_bind, pure_bind, mergeTapeObservation, List.append_nil,
    Bool.or_false]

theorem free_tapeQuery (hist : List HMsgDecoded) (q : SecAdvance.TapeSpec.Domain)
    (ts : SecCoverage.TapeState) :
    FreeOfBindingCharge ((compileTape tgt) hist (BlindGameSpec.query (.inl q)) ts) := by
  rw [compileTape_left]
  exact free_map _ _ (free_coins _)

theorem billed_supported {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) α) (out : α × Nat)
    (ran : out ∈ support (BlindCore.billed g p)) : out.1 ∈ support p := by
  apply BlindCore.answer_support g p
  rw [← BlindCore.billed_projection, support_map]
  exact ⟨out, ran, rfl⟩

noncomputable def frameRate (q : Query) : ENNReal :=
  if tagOf q = 0 ∧ kindOf q = 9 then 0 else Security.bindingRate q

noncomputable def frameFee (s : BlindGameState) : ENNReal :=
  (s.trace.map frameRate).sum

theorem request_frame_fee (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (q : Query) (s : SecBlindGame.State Address) (paired : PairedExposed s.seen)
    (out : (BitVec 256 × SecBlindGame.State Address) × Nat)
    (ran : out ∈ support (BlindCore.billed g (SecBlindGame.request decode hi q s))) :
    BlindCore.invoice out ≤ frameRate q := by
  by_cases kind : tagOf q = 0 ∧ kindOf q = 9
  · have bill := SecBlindGame.request_bill decode g hi q s out
      (fun _ decoded => paired.ready decoded) ran
    rw [decode_kind_nine kind.1 kind.2] at bill
    simp only [Option.isSome_none, Bool.false_eq_true, if_false, Nat.le_zero] at bill
    simp only [BlindCore.invoice, bill, Nat.cast_zero, zero_mul, frameRate, if_pos kind, le_refl]
  · have fee := request_fee_with_wots g hi q s paired out ran
    simpa only [wotsRate, frameRate, if_neg kind, add_zero] using fee

theorem fee_digest {q : Query} (tag : tagOf q = 3) : frameRate q = 0 := by
  simp only [frameRate, tag, Security.bindingRate, reduceCtorEq, false_and, if_false]

theorem compiledStep_billed (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (hist : List HMsgDecoded) (q : GameSpec.Domain) (s : BlindGameState)
    (ts : SecCoverage.TapeState) (inv : ExposureInvariant s.circuit.seen)
    (out : TapeObservation (Option (GameSpec.Range q) × BlindGameState) × Nat)
    (ran : out ∈ support (BlindCore.billed g ((compileTape tgt) hist ((blindStep tgt) hi q s) ts))) :
    BlindCore.invoice out + frameFee s ≤ frameFee out.1.coverage.value.2 := by
  classical
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [blindStep, ← map_eq_pure_bind, compileTape_map, BlindCore.billed_map, support_map] at ran
    obtain ⟨head, headRan, rfl⟩ := ran
    have bill := free_tapeQuery hist (.inl (.inl coin)) ts g head headRan
    simp only [BlindCore.invoice, bill, Nat.cast_zero, zero_mul, zero_add, le_rfl]
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, compileTape_pure, BlindCore.billed_pure,
        mem_support_pure_iff] at ran
      subst out
      simp only [BlindCore.invoice, Nat.cast_zero, zero_mul, zero_add, le_rfl]
    · by_cases tag : tagOf q = 3
      · simp only [blindStep, room, tag, if_false, if_true, ← map_eq_pure_bind, compileTape_map,
          BlindCore.billed_map, support_map] at ran
        obtain ⟨head, headRan, rfl⟩ := ran
        have bill := free_tapeQuery hist (.inl (.inr q)) ts g head headRan
        simp only [BlindCore.invoice, bill, Nat.cast_zero, zero_mul, frameFee, List.map_cons,
          List.sum_cons, fee_digest tag, zero_add, le_rfl]
      · simp only [blindStep, room, tag, if_false, ← map_eq_pure_bind, compileTape_map,
          compileTape_liftBlind, BlindCore.billed_map, support_map] at ran
        obtain ⟨_, ⟨head, headRan, rfl⟩, rfl⟩ := ran
        have fee := request_frame_fee g hi q s.circuit inv.1 head headRan
        change BlindCore.invoice head + frameFee s ≤ frameRate q + frameFee s
        exact add_le_add_left fee _
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, compileTape_pure, BlindCore.billed_pure,
        mem_support_pure_iff] at ran
      subst out
      simp only [BlindCore.invoice, Nat.cast_zero, zero_mul, zero_add, le_rfl]
    · simp only [blindStep, cap, if_false] at ran
      rw [compileTape_bind, BlindCore.billed_bind, mem_support_bind_iff] at ran
      simp only [BlindCore.billed_map, support_map] at ran
      obtain ⟨head, headRan, tail, tailRan, rfl⟩ := ran
      have headFee := free_tapeQuery hist (.inr msg) ts g head headRan
      obtain ⟨inner, innerRan, rfl⟩ := tailRan
      have freeInner : FreeOfBindingCharge ((compileTape tgt) hist
          (liftBlind ((openSign tgt) head.1.coverage.value s.circuit) >>= fun x =>
            if x.2.1 > s.remaining then pure (none, {s with circuit := x.2.2})
            else pure (some x.1, signNext s msg x.1 x.2.1 x.2.2)) head.1.coverage.state) := by
        rw [compileTape_bind]
        apply free_bind
        · rw [compileTape_liftBlind]; exact free_map _ _ (free_openSign _ _)
        · intro sign
          split <;> (simp only [compileTape_pure, map_pure]; exact free_pure _)
      have innerFee := freeInner g inner innerRan
      have trace : inner.1.coverage.value.2.trace = s.trace := by
        have sup := compileTape_support _ _ _ _ (billed_supported g _ inner innerRan)
        rw [mem_support_bind_iff] at sup
        obtain ⟨x, _, ht⟩ := sup
        split at ht <;> rw [mem_support_pure_iff] at ht <;> rw [ht]
      simp only [BlindCore.invoice, headFee, innerFee, Nat.cast_zero, zero_mul,
        zero_add, frameFee, mergeTapeObservation, trace, le_rfl]

theorem compiledRun_billed (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (hist : List HMsgDecoded) {α : Type} (p : OracleComp GameSpec α) (s : BlindGameState)
    (ts : SecCoverage.TapeState) (inv : ExposureInvariant s.circuit.seen)
    (out : TapeObservation (Option α × BlindGameState) × Nat)
    (ran : out ∈ support (BlindCore.billed g ((compileTape tgt) hist ((blindRun tgt) hi p s) ts))) :
    BlindCore.invoice out + frameFee s ≤ frameFee out.1.coverage.value.2 := by
  induction p using OracleComp.inductionOn generalizing s ts out with
  | pure x =>
    simp only [blindRun, construct_pure, compileTape_pure, BlindCore.billed_pure,
      mem_support_pure_iff] at ran
    subst out
    simp only [BlindCore.invoice, Nat.cast_zero, zero_mul, zero_add, le_rfl]
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, compileTape_bind, BlindCore.billed_bind,
      BlindCore.billed_map, mem_support_bind_iff, support_map] at ran
    obtain ⟨head, step, _, ⟨tail, rest, rfl⟩, rfl⟩ := ran
    have headFee := compiledStep_billed g hi hist q s ts inv head step
    have headInv := blindStep_exposure hi q s inv _
      (compileTape_support _ _ _ _ (billed_supported g _ head step))
    have tailFee : BlindCore.invoice tail + frameFee head.1.coverage.value.2 ≤
        frameFee tail.1.coverage.value.2 := by
      cases answer : head.1.coverage.value.1 with
      | none =>
        simp only [answer, compileTape_pure, BlindCore.billed_pure, mem_support_pure_iff] at rest
        subst tail
        simp only [BlindCore.invoice, Nat.cast_zero, zero_mul, zero_add, le_rfl]
      | some x =>
        exact ih x _ _ headInv tail (by simpa only [answer, blindRun] using rest)
    dsimp only [BlindCore.invoice, mergeTapeObservation]
    rw [Nat.cast_add, add_mul, add_assoc]
    exact (add_le_add_right headFee _).trans tailFee

theorem compiledGame_billed (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (a : F5Adversary) (Q : Nat) (tape : List Row)
    (out : TapeObservation (Option GameOutput × BlindGameState) × Nat)
    (ran : out ∈ support (BlindCore.billed g (compiledGame hi a Q tape))) :
    BlindCore.invoice out ≤ frameFee out.1.coverage.value.2 := by
  simp only [compiledGame, compiledTail, BlindCore.billed_bind, BlindCore.billed_map, support_map,
    mem_support_bind_iff] at ran
  obtain ⟨head, headRan, _, ⟨tail, rest, rfl⟩, rfl⟩ := ran
  have headFee := free_startReveals g head headRan
  have inv := startSeen_exposure head.1.1 head.1.2.1 head.1.2.2
  have tailFee := compiledRun_billed g hi _ (queryGame a (packNode16 (merkleWords head.1.1)))
    ⟨⟨startSeen head.1.1 head.1.2.1 head.1.2.2, ∅⟩, Q - KEYGEN_CALLS, [], []⟩
    (SecAdvance.initial, tape) inv tail rest
  simpa only [headFee, Nat.add_zero, frameFee, List.map_nil, List.sum_nil, add_zero,
    BlindCore.invoice, mergeTapeObservation]
    using tailFee

open private expectedValue_map from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem frameCharge_fixedTape (a : F5Adversary) (Q : Nat)
    (hi : SecBlindGame.HighTable Address) (tape : List Row) :
    let obs (g : BlindCore.Table Address) :=
      (tapeObserve (tableTgt g)) ((signingHistory (tableTgt g)) tape) (tapeBlindGame g hi a Q)
        (SecAdvance.initial, tape)
    Pr[fun z => z.coverage.value.2.2 = true | ($ᵗ BlindCore.Table Address) >>= obs] ≤
      expectedValue (($ᵗ BlindCore.Table Address) >>= obs) (fun z => frameFee z.coverage.value.1.2) := by
  intro obs
  let p := compiledGame hi a Q tape
  let b : BindingState := (fun _ => none, false)
  have law (g : BlindCore.Table Address) :
      obs g = moveMonitor <$> ((simulateQ (BlindCore.monitor g) p).run b) := by
    have eq := compileTape_law (tgt := tableTgt g) (BlindCore.monitor g) (fun _ _ => rfl)
      ((signingHistory (tableTgt g)) tape) (blindGame hi a Q) (SecAdvance.initial, tape) b
    rw [← compiledGame_monitor] at eq
    exact eq
  have decomp : ($ᵗ BlindCore.Table Address) >>= obs =
      moveMonitor <$> (($ᵗ BlindCore.Table Address) >>= fun g => ((simulateQ (BlindCore.monitor g) p).run b)) := by
    rw [map_bind]; exact bind_congr law
  rw [decomp, probEvent_map, expectedValue_map]
  refine (BlindCore.from_empty p).trans ?_
  simp only [SecCoverage.mean_bind]
  apply expectedValue_mono; intro g
  refine (expectedValue_mono_of_support (fun out ran => compiledGame_billed g hi a Q tape out ran)).trans_eq ?_
  have proj := (BlindCore.billed_projection g p).trans (BlindCore.monitor_projection g p b).symm
  have eq := congrArg (fun m => expectedValue m (fun z => frameFee z.coverage.value.2)) proj
  simpa only [expectedValue_map, moveMonitor] using eq

open private same_mean from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem bindingFlag_charge (a : F5Adversary) (Q : Nat) :
    Pr[bindingFlag | observedWithKey a Q] ≤
      expectedValue (observedWithKey a Q) (fun z => ((observedTrace z).map frameRate).sum) := by
  classical
  unfold bindingFlag
  change Pr[fun z => z.1.1.coverage.value.2.2 = true | observedWithKey a Q] ≤
    expectedValue (observedWithKey a Q) (fun z => frameFee z.1.1.coverage.value.1.2)
  rw [← SecCoverage.mean_indicator,
    observedWithKey_forget a Q (fun z => if z.coverage.value.2.2 = true then 1 else 0),
    observedWithKey_forget a Q (fun z => frameFee z.coverage.value.1.2)]
  let run (tape : List Row) (g : BlindCore.Table Address) :=
    (tapeObserve (tableTgt g)) ((signingHistory (tableTgt g)) tape) (tapeBlindGame g (fun _ => 0) a Q)
      (SecAdvance.initial, tape)
  have swap (f : ObservedGame → ENNReal) :
      expectedValue ($ᵗ BlindCore.Table Address) (fun g =>
        expectedValue ((sampleObservedGame (tableTgt g)) g (fun _ => 0) a Q) f) =
      expectedValue (SecAdvance.sample LIFETIME) (fun tape => expectedValue (($ᵗ BlindCore.Table Address) >>= run tape) f) := by
    have eq := same_mean (evalSPMF_bind_bind_swap ($ᵗ BlindCore.Table Address) (SecAdvance.sample LIFETIME)
      (fun g tape => run tape g)) f
    simpa only [SecCoverage.mean_bind, SecCoverage.mean_pure, sampleObservedGame, run] using eq
  rw [swap, swap]
  apply expectedValue_mono; intro tape
  rw [SecCoverage.mean_indicator]
  exact frameCharge_fixedTape a Q (fun _ => 0) tape

/-! ### WOTS Collision Targets and Cached Certificates -/

theorem wots_query_position {d e : HMsgDecoded} {l k : Fin 4} {i j : Nat}
    {x y : BitVec 256}
    (eq : reqWotsDigest l.val (htLeafIdx d.pos.val l) i (htTreeAddr d.pos.val l) x =
      reqWotsDigest k.val (htLeafIdx e.pos.val k) j (htTreeAddr e.pos.val k) y) :
    l = k ∧ htLeafIdx d.pos.val l = htLeafIdx e.pos.val k ∧
      htTreeAddr d.pos.val l = htTreeAddr e.pos.val k := by
  have words := qBlock1_words eq
  have header := congrArg BitVec.toNat words.1
  have leafSmall (d : HMsgDecoded) (l : Fin 4) : htLeafIdx d.pos.val l < 4096 :=
    (htLeafIdx_lt_pow d.pos.val l).trans_le (by fin_cases l <;> decide)
  have size (a b c : Nat) :
      36 + 2 ^ 8 * (a % 16) + 2 ^ 12 * (b % 4096) + 2 ^ 24 * (c % 2 ^ 24) < 2 ^ 64 := by
    have ha := Nat.mod_lt a (by decide : 0 < 16)
    have hb := Nat.mod_lt b (by decide : 0 < 4096)
    have hc := Nat.mod_lt c (by decide : 0 < 2 ^ 24)
    omega
  have leftSize := size l.val (htLeafIdx d.pos.val l) i
  have rightSize := size k.val (htLeafIdx e.pos.val k) j
  have leftLeaf := leafSmall d l
  have rightLeaf := leafSmall e k
  simp only [w0WotsDigest, BitVec.toNat_ofNat] at header
  rw [Nat.mod_eq_of_lt leftSize, Nat.mod_eq_of_lt rightSize] at header
  simp only [Nat.mod_eq_of_lt (l.isLt.trans (by decide : 4 < 16)),
    Nat.mod_eq_of_lt (k.isLt.trans (by decide : 4 < 16)),
    Nat.mod_eq_of_lt leftLeaf, Nat.mod_eq_of_lt rightLeaf] at header
  exact ⟨Fin.ext (by omega), by omega, words.2.1⟩

def WotsQueryAt (d : HMsgDecoded) (l : Fin 4) (q : Query) : Prop :=
  ∃ (i : Nat) (x : BitVec 256),
    q = reqWotsDigest l.val (htLeafIdx d.pos.val l) i (htTreeAddr d.pos.val l) x

def WotsThreat (g : BlindCore.Table Address) (r : Hash) (q : Query) : Prop :=
  ∃ (d : HMsgDecoded) (l : Fin 4), WotsQueryAt d l q ∧
    WotsCollision r l (htLeafIdx d.pos.val l) (htTreeAddr d.pos.val l)
      (g (htInputSite d l)) (tableCarryTarget g d l) q

theorem wotsThreat_at (g : BlindCore.Table Address) (r : Hash)
    (d : HMsgDecoded) (l : Fin 4) (q : Query) (position : WotsQueryAt d l q) :
    WotsThreat g r q ↔ WotsCollision r l (htLeafIdx d.pos.val l) (htTreeAddr d.pos.val l)
      (g (htInputSite d l)) (tableCarryTarget g d l) q := by
  refine ⟨?_, fun hit => ⟨d, l, position, hit⟩⟩
  rintro ⟨e, k, ⟨j, y, he⟩, collision⟩
  obtain ⟨i, x, hd⟩ := position
  obtain ⟨same, leaf, tree⟩ := wots_query_position (hd.symm.trans he)
  subst k
  rw [← leaf, ← tree, ← htInputSite_of_position d e l leaf tree,
    ← tableCarryTarget_of_position g d e l leaf tree] at collision
  exact collision

theorem wotsThreat_fresh_charge (g : BlindCore.Table Address)
    (E : Finset Query) (memo : QueryCache HashSpec) (q : Query)
    (inside : q ∈ E) (fresh : memo q = none) :
    Pr[fun w : Words E => WotsThreat g (SecTransfer.extend E memo w) q | ($ᵗ Words E)] ≤
      wotsRate q := by
  classical
  by_cases position : ∃ (d : HMsgDecoded) (l : Fin 4), WotsQueryAt d l q
  · obtain ⟨d, l, pos⟩ := position
    have tag : tagOf q = 0 := by obtain ⟨i, x, rfl⟩ := pos; exact tagOf_reqWotsDigest ..
    have kind : kindOf q = 9 := by obtain ⟨i, x, rfl⟩ := pos; exact kindOf_reqWotsDigest ..
    rw [wotsRate, if_pos ⟨tag, kind⟩]
    refine le_trans (probEvent_ext (fun w _ => wotsThreat_at g _ d l q pos)).le ?_
    exact wots_fresh_charge E memo l _ _ _ (tableCarryTarget g d l) q inside fresh
  · have zero : Pr[fun w : Words E => WotsThreat g (SecTransfer.extend E memo w) q | ($ᵗ Words E)] = 0 := by
      apply probEvent_eq_zero_iff.mpr
      rintro w _ ⟨d, l, pos, _⟩; exact position ⟨d, l, pos⟩
    rw [zero]; exact zero_le

theorem wotsThreat_clear_on_signing_read (g : BlindCore.Table Address) (r : Hash)
    (d : HMsgDecoded) (l : Fin 4) (j : Nat)
    (within : ∀ c, wotsStop g r d l = some c → j ≤ c) :
    ¬ WotsThreat g r (wotsWire g d l j) := by
  rw [wotsThreat_at g r d l (wotsWire g d l j) ⟨j, g (htInputSite d l), rfl⟩]
  exact wotsCollision_impossible_on_grind_prefix r l _ _ _ (tableCarryTarget g d l) j within

def CachedWotsThreat (g : BlindCore.Table Address) (s : SecBlindGame.State Address)
    (q : Query) : Prop :=
  ∃ (d : HMsgDecoded) (l : Fin 4),
    WotsQueryAt d l q ∧ s.cache q ≠ none ∧
    ∃ c, wotsStop g (fun p => (s.cache p).getD 0) d l = some c ∧
      (∀ j ≤ c, s.cache (wotsWire g d l j) ≠ none) ∧
      wotsWire g d l c ≠ q ∧
      merkleWords ((s.cache q).getD 0) = merkleWords ((s.cache (wotsWire g d l c)).getD 0)

theorem findCtrAux_prefix_congr (p q : Nat → Bool) (fuel start c : Nat)
    (found : findCtrAux p fuel start = some c) (same : ∀ j ≤ c, p j = q j) :
    findCtrAux q fuel start = some c := by
  induction fuel generalizing start with
  | zero => simp only [findCtrAux, reduceCtorEq] at found
  | succ fuel ih =>
    have within := (findCtrAux_some p _ _ _ found).1
    rw [findCtrAux, ← same start within]
    cases test : p start with
    | true => simpa only [findCtrAux, test, if_true] using found
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact ih (start + 1) (by simpa only [findCtrAux, test, Bool.false_eq_true, if_false] using found)

theorem cachedWotsThreat_sound (g : BlindCore.Table Address) (r : Hash)
    (s : SecBlindGame.State Address) (valid : SecBlindGame.Coherent decode g r s)
    (q : Query) (hit : CachedWotsThreat g s q) : WotsThreat g r q := by
  obtain ⟨d, l, pos, answered, c, stop, knownPrefix, different, collision⟩ := hit
  have get (p : Query) (mem : s.cache p ≠ none) : (s.cache p).getD 0 = r p := by
    cases cached : s.cache p with
    | none => exact (mem cached).elim
    | some x => exact valid.cache p x cached
  refine ⟨d, l, pos, c, ?_, different, ?_⟩
  · apply findCtrAux_prefix_congr _ _ _ _ _ stop
    intro j hj
    change wotsAcceptAns l ((s.cache (wotsWire g d l j)).getD 0) (tableCarryTarget g d l) =
      wotsAcceptAns l (r (wotsWire g d l j)) (tableCarryTarget g d l)
    rw [get _ (knownPrefix j hj)]
  · rw [get q answered, get _ (knownPrefix c le_rfl)] at collision
    exact collision

/-! ### Terminal Extraction & Combined Binding Charge -/

theorem audit_terminal_win (a : F5Adversary) (Q : Nat)
    (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address) (sk : SecretKey)
    (tape : List Row) (out : ObservedGame)
    (ran : out ∈ support ((tapeObserve tgt) ((signingHistory tgt) tape) (tapeBlindGame g hi a Q)
      (SecAdvance.initial, tape)))
    (f : Forgery F5Sizes)
    (returned : out.coverage.value.1.1 = some (some f, true))
    (fresh : ¬ out.coverage.value.1.2.log.Contains f.message f.signature)
    (noCoverage : out.coverage.hit = false) (noAdvance : out.advanced = false)
    (htab : tgt = tableTgt g)
    (base : Hash) (htgt : tgt = gcTgtF base (skSeedOf sk)) (sig : Sig) (gc : GcCleared sig)
    (rep : WireCodec.encodeSig sig = f.signature)
    (read : reqHMsgFolded sig.salt f.message ∈ out.coverage.value.1.2.trace)
    (checks : let h := signedHash base sk out.coverage.state.1
      verifyStructF h (keygenF h sk) f.message sig = true ∧
        Extraction.VerificationAudit h sk f.message sig ∧
        Extraction.BgsExposureAudit h (skSeedOf sk) ((signingHistory tgt) tape) (Extraction.decipher h f.message sig) sig ∧
        ∀ e ∈ out.coverage.value.1.2.log, e.2 = (signStructF h sk e.1).map WireCodec.encodeSig) : False := by
  let q := reqHMsgFolded sig.salt f.message
  have trace := observe_blindGame_trace g hi ((signingHistory tgt) tape) a Q (SecAdvance.initial, tape) out
    htab ran
  have digestRead : q ∈ digestTrace out.coverage.value.1.2.trace :=
    List.mem_filter.mpr ⟨read, beq_iff_eq.mpr (tagOf_reqHMsgFolded ..)⟩
  have recorded : q ∈ out.coverage.calls := by
    rw [← trace, List.mem_reverse] at digestRead; exact digestRead
  have logged := observed_blindGame_logged g hi ((signingHistory tgt) tape) a Q tape out htab ran
    (by rw [returned]; rfl)
  exact observed_terminal_clear _ _ (digestOnly_blindGame g hi a Q) tape out ran
    noCoverage noAdvance base sk f.message f.signature htgt sig rep _ gc recorded fresh logged checks

def observedWots (z : ObservedWorld × SecretKey) : Prop :=
  ∃ q ∈ observedTrace z, CachedWotsThreat z.1.2.1 z.1.1.coverage.value.1.2.circuit q

theorem wots_and_frameRate (q : Query) :
    frameRate q + wotsRate q ≤ Security.bindingRate q := by
  by_cases kind : tagOf q = 0 ∧ kindOf q = 9
  · simp only [frameRate, wotsRate, if_pos kind, zero_add, Security.bindingRate, if_pos kind.1]
    exact le_self_add
  · simp only [frameRate, wotsRate, if_neg kind, add_zero, le_rfl]

open private expectedValue_add from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem combined_binding_charge (a : F5Adversary) (Q : Nat)
    (wots : Pr[observedWots | observedWithKey a Q] ≤
      expectedValue (observedWithKey a Q) (fun z => ((observedTrace z).map wotsRate).sum)) :
    Pr[fun z => bindingFlag z ∨ observedWots z | observedWithKey a Q] ≤
      expectedValue (observedWithKey a Q) (fun z => ((observedTrace z).map Security.bindingRate).sum) := by
  refine (probEvent_or_le _ _ _).trans ((add_le_add (bindingFlag_charge a Q) wots).trans ?_)
  rw [← expectedValue_add]
  apply expectedValue_mono; intro z
  let qs := observedTrace z
  change (qs.map frameRate).sum + (qs.map wotsRate).sum ≤ (qs.map Security.bindingRate).sum
  induction qs with
  | nil => simp only [List.map_nil, List.sum_nil, add_zero, le_rfl]
  | cons q qs ih =>
    simpa only [List.map_cons, List.sum_cons, add_add_add_comm] using
      add_le_add (wots_and_frameRate q) ih

/-! ### Signing Reads Preserve Cached Answers and Introduce No WOTS Collision -/

def CacheExtends (before after : SecBlindGame.State Address) : Prop :=
  ∀ q y, before.cache q = some y → after.cache q = some y

theorem CacheExtends.trans {before middle after : SecBlindGame.State Address}
    (first : CacheExtends before middle) (second : CacheExtends middle after) :
    CacheExtends before after :=
  fun q y old => second q y (first q y old)

open private readResidual_fixed from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem readSignHash_cache (g : BlindCore.Table Address) (r : Hash) (q : Query)
    (s : SecBlindGame.State Address) (bad : Bool)
    (unframed : decode q = none) (valid : SecBlindGame.Coherent decode g r s)
    (out : (BitVec 256 × SecBlindGame.State Address) × BindingState)
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g r)
      (readSignHash q s)).run (s.seen, bad))) :
    out.1.1 = r q ∧ out.2 = (out.1.2.seen, bad) ∧ SecBlindGame.Coherent decode g r out.1.2 ∧
      CacheExtends s out.1.2 ∧ out.1.2.cache q = some (r q) ∧
      ∀ p ≠ q, out.1.2.cache p = s.cache p := by
  obtain ⟨next, _, coherence, effect⟩ := readSignHash_fixed g r q s bad unframed valid
  rw [effect, mem_support_pure_iff] at run
  subst out
  refine ⟨rfl, rfl, coherence, ?_⟩
  cases hq : s.cache q with
  | none =>
    have eq : next = {s with cache := s.cache.cacheQuery q (r q)} := by
      rw [readSignHash, hq, readResidual_fixed] at effect
      have mem : ((r q, next), next.seen, bad) ∈ support
          (pure ((r q, {s with cache := s.cache.cacheQuery q (r q)}), s.seen, bad) :
            ProbComp ((BitVec 256 × SecBlindGame.State Address) × BindingState)) := by
        simp only [Option.map_none, Option.getD_none, Bool.or_false] at effect
        rw [effect, mem_support_pure_iff]
      rw [mem_support_pure_iff] at mem
      exact congrArg (fun z => z.1.2) mem
    subst next
    refine ⟨?_, QueryCache.cacheQuery_self _ _ _, fun p hp => QueryCache.cacheQuery_of_ne _ _ hp⟩
    intro p y old
    have ne : p ≠ q := by rintro rfl; rw [hq] at old; cases old
    exact (QueryCache.cacheQuery_of_ne _ _ ne).trans old
  | some x =>
    have eq : next = s := by
      rw [readSignHash, hq, simulateQ_pure, StateT.run_pure] at effect
      have mem : ((r q, next), next.seen, bad) ∈ support
          (pure ((x, s), s.seen, bad) : ProbComp ((BitVec 256 × SecBlindGame.State Address) × BindingState)) := by
        rw [effect, mem_support_pure_iff]
      rw [mem_support_pure_iff] at mem
      exact congrArg (fun z => z.1.2) mem
    subst next
    exact ⟨fun _ _ h => h, hq.trans (congrArg some (valid.cache q x hq)), fun _ _ => rfl⟩

def WotsTest (r : Hash) (wire : Nat → Query) (l : Fin 4) (target j : Nat) : Bool :=
  wotsAcceptAns l (r (wire j)) target

theorem readWotsGrind_cache (g : BlindCore.Table Address) (r : Hash)
    (wire : Nat → Query) (l : Fin 4) (target : Nat) (unframed : ∀ i, decode (wire i) = none)
    (fuel start : Nat) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode g r s)
    (out : (Option (Nat × BitVec 256) × SecBlindGame.State Address) × BindingState)
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g r)
      (readWotsGrind wire l target fuel start s)).run (s.seen, bad))) :
    CacheExtends s out.1.2 ∧
      (∀ j, start ≤ j → j < start + fuel →
        (∀ c, findCtrAux (WotsTest r wire l target) fuel start = some c → j ≤ c) →
        out.1.2.cache (wire j) = some (r (wire j))) ∧
      (∀ q y, out.1.2.cache q = some y → s.cache q = none →
        ∃ j, q = wire j ∧
          ∀ c, findCtrAux (WotsTest r wire l target) fuel start = some c → j ≤ c) := by
  induction fuel generalizing start s with
  | zero =>
    simp only [readWotsGrind, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run
    subst out
    refine ⟨fun _ _ h => h, fun j lower upper _ => (Nat.not_lt_of_ge lower upper).elim, ?_⟩
    intro q y found empty; rw [empty] at found; cases found
  | succ fuel ih =>
    simp only [readWotsGrind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at run
    obtain ⟨step, stepRan, ran⟩ := run
    obtain ⟨reply, matched, sound, preserved, answered, unchanged⟩ :=
      readSignHash_cache g r (wire start) s bad (unframed start) valid step stepRan
    rw [reply, matched] at ran
    by_cases accept : WotsTest r wire l target start = true
    · have htest : wotsAcceptAns l (r (wire start)) target = true := accept
      simp only [htest, if_true, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
      subst out
      refine ⟨preserved, ?_, ?_⟩
      · intro j lower _ within
        have eq : j = start := Nat.le_antisymm (within start (by simp only [findCtrAux, accept, if_true])) lower
        rw [eq]; exact answered
      · intro q y cached before
        by_cases eq : q = wire start
        · exact ⟨start, eq, fun c hc => (findCtrAux_some _ _ _ _ hc).1⟩
        · rw [unchanged q eq, before] at cached; cases cached
    · have htest : ¬ wotsAcceptAns l (r (wire start)) target = true := accept
      simp only [htest, Bool.false_eq_true, if_false] at ran
      obtain ⟨preserves, known, source⟩ := ih (start + 1) step.1.2 sound ran
      have stop : findCtrAux (WotsTest r wire l target) (fuel + 1) start =
          findCtrAux (WotsTest r wire l target) fuel (start + 1) := by
        simp only [findCtrAux, accept, Bool.false_eq_true, if_false]
      refine ⟨preserved.trans preserves, ?_, ?_⟩
      · intro j lower upper within
        by_cases eq : j = start
        · subst j; exact preserves _ _ answered
        · exact known j (by omega) (by omega) (fun c found => within c (stop.trans found))
      · intro q y cached before
        by_cases eq : q = wire start
        · exact ⟨start, eq, fun c hc => (findCtrAux_some _ _ _ _ hc).1⟩
        · obtain ⟨j, hq, within⟩ := source q y cached ((unchanged q eq).trans before)
          exact ⟨j, hq, fun c found => within c (stop.symm.trans found)⟩

theorem openLayer_no_new_wots (g : BlindCore.Table Address) (r : Hash)
    (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode g r s)
    (out : (Option (HtLayerSig l) × Nat × SecBlindGame.State Address) × BindingState)
    (ran : out ∈ support ((simulateQ (BlindCore.fixedMonitor g r)
      (openLayer d l s)).run (s.seen, bad))) :
    CacheExtends s out.1.2.2 ∧
      ∀ q y, s.cache q = none → out.1.2.2.cache q = some y → ¬ WotsThreat g r q := by
  let circuit := preparedLayer g d l s
  have wire := input_view g d l s
  have target_eq := target_view g d l s
  have noFrame (i : Nat) : decode (wotsWire g d l i) = none :=
    decode_kind_nine (tagOf_reqWotsDigest ..) (kindOf_reqWotsDigest ..)
  simp only [openLayer, simulateQ_bind, StateT.run_bind, exposeSites_fixed, pure_bind] at ran
  change out ∈ support (((simulateQ (BlindCore.fixedMonitor g r)
      (readWotsGrind (wotsWire (recordTable circuit.seen) d l) l (tableCarryTarget (recordTable circuit.seen) d l)
        (htGm l + 1) 0 circuit)).run (circuit.seen, bad)) >>= _) at ran
  rw [wire, target_eq, mem_support_bind_iff] at ran
  obtain ⟨step, stepRan, tail⟩ := ran
  have validCircuit : SecBlindGame.Coherent decode g r circuit :=
    installLabels_coherent g r s valid (earlySites d l)
  obtain ⟨preserved, _, source⟩ := readWotsGrind_cache g r (wotsWire g d l) l (tableCarryTarget g d l) noFrame
    (htGm l + 1) 0 circuit bad validCircuit step stepRan
  obtain ⟨next, _, _, fixed⟩ := readWotsGrind_fixed g r (wotsWire g d l) l (tableCarryTarget g d l) noFrame
    (htGm l + 1) 0 circuit bad validCircuit
  rw [fixed, mem_support_pure_iff] at stepRan
  rw [stepRan] at tail
  have sameCache : out.1.2.2.cache = step.1.2.cache := by
    rw [stepRan]
    cases ans : (findCtrAux (WotsTest r (wotsWire g d l) l (tableCarryTarget g d l)) (htGm l + 1) 0) with
    | none =>
      change out ∈ support ((simulateQ (BlindCore.fixedMonitor g r)
        (match (findCtrAux (WotsTest r (wotsWire g d l) l (tableCarryTarget g d l)) (htGm l + 1) 0).map
          (fun c => (c, r (wotsWire g d l c))) with
        | none => pure (none, htGm l + 1, next)
        | some (c, y) => exposeSites (layerOpens d l y) next.seen >>= fun seen =>
            pure (some (layerReceipt (recordTable seen) d l c y), c + 1, {next with seen := seen}))).run
          (next.seen, bad)) at tail
      simp only [ans, Option.map_none, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at tail
      exact congrArg (fun z => z.1.2.2.cache) tail
    | some c =>
      change out ∈ support ((simulateQ (BlindCore.fixedMonitor g r)
        (match (findCtrAux (WotsTest r (wotsWire g d l) l (tableCarryTarget g d l)) (htGm l + 1) 0).map
          (fun c => (c, r (wotsWire g d l c))) with
        | none => pure (none, htGm l + 1, next)
        | some (c, y) => exposeSites (layerOpens d l y) next.seen >>= fun seen =>
            pure (some (layerReceipt (recordTable seen) d l c y), c + 1, {next with seen := seen}))).run
          (next.seen, bad)) at tail
      simp only [ans, Option.map_some, simulateQ_bind, StateT.run_bind, exposeSites_fixed, pure_bind,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at tail
      exact congrArg (fun z => z.1.2.2.cache) tail
  refine ⟨fun q y old => sameCache ▸ preserved q y old, ?_⟩
  intro q y before after
  rw [sameCache] at after
  obtain ⟨j, rfl, within⟩ := source q y after before
  exact wotsThreat_clear_on_signing_read g r d l j within

def SigningCacheStep (g : BlindCore.Table Address) (r : Hash)
    (before after : SecBlindGame.State Address) : Prop :=
  CacheExtends before after ∧
    ∀ q y, before.cache q = none → after.cache q = some y → ¬ WotsThreat g r q

theorem SigningCacheStep.refl (g : BlindCore.Table Address) (r : Hash)
    (s : SecBlindGame.State Address) :
    SigningCacheStep g r s s := by
  refine ⟨fun _ _ h => h, ?_⟩
  intro q y empty hit; rw [empty] at hit; cases hit

theorem SigningCacheStep.trans {g : BlindCore.Table Address} {r : Hash}
    {before middle after : SecBlindGame.State Address}
    (first : SigningCacheStep g r before middle) (second : SigningCacheStep g r middle after) :
    SigningCacheStep g r before after := by
  refine ⟨first.1.trans second.1, ?_⟩
  intro q y empty found
  cases mid : middle.cache q with
  | none => exact second.2 q y mid found
  | some x => exact first.2 q x empty mid

theorem layer_cache_fixed (g : BlindCore.Table Address) (r : Hash)
    (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode g r s) :
    ∃ next : SecBlindGame.State Address, SecBlindGame.Coherent decode g r next ∧
      SigningCacheStep g r s next ∧
      ((simulateQ (BlindCore.fixedMonitor g r) (openLayer d l s)).run (s.seen, bad)) =
        pure ((signLayerReceipt g r d l, grindCalls (htGm l + 1) (wotsStop g r d l), next),
          next.seen, bad) := by
  obtain ⟨next, coherent, effect⟩ := openLayer_fixed g r d l s bad valid
  refine ⟨next, coherent, ?_, effect⟩
  exact openLayer_no_new_wots g r d l s bad valid
    ((signLayerReceipt g r d l, grindCalls (htGm l + 1) (wotsStop g r d l), next), next.seen, bad)
    (by rw [effect, mem_support_pure_iff])

theorem openSign_no_new_wots (g : BlindCore.Table Address) (r : Hash)
    (row : Row) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode g r s)
    (out : (Option (Bytes SIG_BYTES) × Nat × SecBlindGame.State Address) × BindingState)
    (ran : out ∈ support ((simulateQ (BlindCore.fixedMonitor g r) ((openSign tgt) row s)).run (s.seen, bad))) :
    SigningCacheStep g r s out.1.2.2 := by
  cases stop : (SecAdvance.stop tgt) row with
  | none =>
    simp only [openSign, stop, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
    subst out; exact SigningCacheStep.refl g r s
  | some c =>
    let d := decodeHMsg (row.2 (Fin.ofNat _ c))
    obtain ⟨s0, valid0, cache0, step0⟩ := layer_cache_fixed g r d 0 s bad valid
    simp only [openSign, stop, ← show d = decodeHMsg (row.2 (Fin.ofNat _ c)) from rfl,
      simulateQ_bind, StateT.run_bind, step0, pure_bind] at ran
    cases t0 : signLayerReceipt g r d 0 with
    | none => simp only [t0, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran; subst out; exact cache0
    | some l0 =>
      obtain ⟨s1, valid1, cache1, step1⟩ := layer_cache_fixed g r d 1 s0 bad valid0
      simp only [t0, simulateQ_bind, StateT.run_bind, step1, pure_bind] at ran
      cases t1 : signLayerReceipt g r d 1 with
      | none => simp only [t1, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran; subst out; exact cache0.trans cache1
      | some l1 =>
        obtain ⟨s2, valid2, cache2, step2⟩ := layer_cache_fixed g r d 2 s1 bad valid1
        simp only [t1, simulateQ_bind, StateT.run_bind, step2, pure_bind] at ran
        cases t2 : signLayerReceipt g r d 2 with
        | none =>
          simp only [t2, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
          subst out; exact (cache0.trans cache1).trans cache2
        | some l2 =>
          obtain ⟨s3, _, cache3, step3⟩ := layer_cache_fixed g r d 3 s2 bad valid2
          simp only [t2, simulateQ_bind, StateT.run_bind, step3, pure_bind] at ran
          cases t3 : signLayerReceipt g r d 3 with
          | none =>
            simp only [t3, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
            subst out; exact ((cache0.trans cache1).trans cache2).trans cache3
          | some l3 =>
            simp only [t3, simulateQ_bind, StateT.run_bind, exposeSites_fixed, pure_bind,
              simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
            subst out; exact ((cache0.trans cache1).trans cache2).trans cache3

theorem complete_wots (t : Tables) (memo : QueryCache HashSpec)
    (digest : Words t.queries) (l lf ctr : Nat) (tree : BitVec 64) (child : BitVec 256) :
    t.complete memo digest (reqWotsDigest l lf ctr tree child) =
      t.residual (reqWotsDigest l lf ctr tree child) := by
  let q := reqWotsDigest l lf ctr tree child
  have tag : tagOf q = 0 := tagOf_reqWotsDigest ..
  have kind : kindOf q = 9 := kindOf_reqWotsDigest ..
  have outside : ¬ DigestRegion t.key q :=
    outsideDigest_of_tag t.key q (by rw [tag]; decide) (by rw [tag]; decide)
  rw [Tables.complete, digestHash, if_neg outside]
  exact kindNine_residual t.queries t.all t.key t.seeds t.rows t.ordinary q tag kind

theorem wotsCollision_complete (t : Tables) (memo : QueryCache HashSpec)
    (digest : Words t.queries) (d : HMsgDecoded) (l : Fin 4) (q : Query)
    (pos : WotsQueryAt d l q) :
    WotsCollision (t.complete memo digest) l (htLeafIdx d.pos.val l)
        (htTreeAddr d.pos.val l) (t.low (htInputSite d l)) (tableCarryTarget t.low d l) q ↔
      WotsCollision t.residual l (htLeafIdx d.pos.val l)
        (htTreeAddr d.pos.val l) (t.low (htInputSite d l)) (tableCarryTarget t.low d l) q := by
  have value : t.complete memo digest q = t.residual q := by
    obtain ⟨i, x, rfl⟩ := pos
    exact complete_wots t memo digest _ _ _ _ _
  have stop :
      findWotsCtrF (t.complete memo digest) l (htLeafIdx d.pos.val l)
        (htTreeAddr d.pos.val l) (t.low (htInputSite d l)) (tableCarryTarget t.low d l) =
      findWotsCtrF t.residual l (htLeafIdx d.pos.val l)
        (htTreeAddr d.pos.val l) (t.low (htInputSite d l)) (tableCarryTarget t.low d l) := by
    simp only [findWotsCtrF, complete_wots]
  simp only [WotsCollision, SecCarryHit.WotsCollisionC, stop, value, complete_wots]

private theorem digestHash_outside_fixed (sk : SecretKey) (h digest : Hash) (q : Query)
    (domain : tagOf q = 0 ∨ tagOf q = 1) : digestHash sk h digest q = h q :=
  if_neg (outsideDigest_of_tag sk q (by omega) (by omega))

private theorem digestHash_wotsChain_eq (sk : SecretKey) (h digest : Hash) (l : Fin 4)
    (lf c : Nat) (tree : BitVec 64) :
    ∀ n start (x : NodeC), wotsChainF (digestHash sk h digest) l lf c tree start x n =
      wotsChainF h l lf c tree start x n := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro start x
    simp only [wotsChainF]
    rw [digestHash_outside_fixed sk h digest _ (Or.inl (tagOf_reqWotsStep ..))]
    exact ih _ _

private theorem htTarget_digestHash (key : SecretKey) (h digest : Hash) (seed : Node) (pos : Nat) (l : Fin 4) :
    htTargetF (digestHash key h digest) seed pos l = htTargetF h seed pos l := by
  unfold htTargetF
  apply congrArg (carryTarget l)
  simp only [xmssAuthF, authZero, xmssNodeMF, wotsLeafF]
  have ends : (fun c : Fin (htL l) =>
        wotsChainF (digestHash key h digest) l ((htLeafIdx pos l / 2 ^ 0) ^^^ 1) c.val (htTreeAddr pos l) 0
          (loNodeC (digestHash key h digest (reqPrfWots l.val ((htLeafIdx pos l / 2 ^ 0) ^^^ 1) c.val (htTreeAddr pos l) seed)))
          (htW l - 1)) =
      (fun c => wotsChainF h l ((htLeafIdx pos l / 2 ^ 0) ^^^ 1) c.val (htTreeAddr pos l) 0
          (loNodeC (h (reqPrfWots l.val ((htLeafIdx pos l / 2 ^ 0) ^^^ 1) c.val (htTreeAddr pos l) seed)))
          (htW l - 1)) := by
    funext c
    rw [digestHash_wotsChain_eq, digestHash_outside_fixed key h digest _ (Or.inr (tagOf_reqPrfWots ..))]
  rw [ends]
  exact congrArg loNodeM (digestHash_outside_fixed key h digest _ (Or.inl (tagOf_reqWotsCompress ..)))

theorem complete_carry_target (t : Tables) (memo : QueryCache HashSpec) (digest : Words t.queries)
    (d : HMsgDecoded) (l : Fin 4) :
    htTargetF (t.complete memo digest) (skSeedOf t.key) d.pos.val l = tableCarryTarget t.low d l := by
  unfold Tables.complete
  rw [htTarget_digestHash]
  exact congrArg (fun f : Fin (htH l) → NodeM => carryTarget l (f (authZero l)))
    (xmssAuth_at t.queries t.all t.key t.seeds t.rows t.ordinary d l)

theorem observedWots_binding (z : ObservedWorld × SecretKey)
    (t : Tables) (memo : QueryCache HashSpec) (digest : Words t.queries)
    (d : HMsgDecoded) (l : Fin 4) (sig : HtLayerSig l) (claim : BitVec 256)
    (table : z.1.2.1 = t.low)
    (coherent : SecBlindGame.Coherent decode t.low t.residual z.1.1.coverage.value.1.2.circuit)
    (clear : ¬ observedWots z)
    (read : reqWotsDigest l.val (htLeafIdx d.pos.val l) sig.ctr.toNat
      (htTreeAddr d.pos.val l) claim ∈ observedTrace z)
    (queried : z.1.1.coverage.value.1.2.circuit.cache
      (reqWotsDigest l.val (htLeafIdx d.pos.val l) sig.ctr.toNat
        (htTreeAddr d.pos.val l) claim) ≠ none)
    (known : ∀ c, wotsStop t.low t.residual d l = some c →
      ∀ j ≤ c, z.1.1.coverage.value.1.2.circuit.cache (wotsWire t.low d l j) ≠ none) :
    WotsDigestBinding (t.complete memo digest) (skSeedOf t.key) d.pos.val l sig claim
      (t.low (htInputSite d l)) := by
  let s := z.1.1.coverage.value.1.2.circuit
  let q := reqWotsDigest l.val (htLeafIdx d.pos.val l) sig.ctr.toNat
    (htTreeAddr d.pos.val l) claim
  have pos : WotsQueryAt d l q := ⟨sig.ctr.toNat, claim, rfl⟩
  have answer (p : Query) (cached : s.cache p ≠ none) : (s.cache p).getD 0 = t.residual p := by
    cases read : s.cache p with
    | none => exact (cached read).elim
    | some x => exact coherent.cache p x read
  intro c stopped collision
  rw [complete_carry_target] at stopped
  by_contra opposite
  have threat := (wotsCollision_complete t memo digest d l q pos).mp
    ⟨c, stopped, Ne.symm opposite, collision⟩
  obtain ⟨c', stop', different, hit⟩ := threat
  have halt : wotsStop t.low t.residual d l = some c' := stop'
  have all := known c' halt
  have cachedHalt : wotsStop t.low (fun p => (s.cache p).getD 0) d l = some c' := by
    change findCtrAux (WotsTest (fun p => (s.cache p).getD 0) (wotsWire t.low d l) l (tableCarryTarget t.low d l))
      (htGm l + 1) 0 = some c'
    apply findCtrAux_prefix_congr _ _ _ _ _ halt
    intro j hj
    change wotsAcceptAns l (t.residual (wotsWire t.low d l j)) (tableCarryTarget t.low d l) =
      wotsAcceptAns l ((s.cache (wotsWire t.low d l j)).getD 0) (tableCarryTarget t.low d l)
    rw [answer _ (all j hj)]
  apply clear
  refine ⟨q, read, ?_⟩
  rw [table]
  refine ⟨d, l, pos, queried, c', cachedHalt, all, different, ?_⟩
  rw [answer q queried, answer _ (all c' le_rfl)]
  exact hit

/-! ### Verifier Trace Membership & Security Assembly Hook -/

theorem queryTrace_bind_final {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    queryTrace h (p >>= k) = queryTrace h p ++ queryTrace h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    simp only [pure_bind, queryTrace, construct_pure, List.nil_append, evalWithAnswerFn_pure]
  | query_bind q f ih =>
    rw [bind_assoc]
    simp only [queryTrace, construct_query_bind, List.cons_append, evalWithAnswerFn_bind]
    exact congrArg (List.cons q) (ih (h q))

theorem verifyOracle_hmsg_read (h : Hash) (msg : Message) (pk : PublicKey) (s : Sig)
    (hv : s.validTail = true) :
    reqHMsgFolded s.salt msg ∈ queryTrace h (SecFinalTransfer.verifyOracle msg pk s) := by
  unfold SecFinalTransfer.verifyOracle
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [queryTrace_bind_final]
  exact List.mem_append_left _ (List.mem_cons_self ..)

theorem verifyLayer_wots_read (h : Hash) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim : BitVec 256) (hclear : carryTarget l (s.auth (authZero l)) = 0) :
    reqWotsDigest l.val (htLeafIdx t l) s.ctr.toNat (htTreeAddr t l) claim ∈
      queryTrace h (SecFinalTransfer.htLayerOracle t l s claim) := by
  unfold SecFinalTransfer.htLayerOracle
  simp only [hclear, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [queryTrace_bind_final]
  exact List.mem_append_left _ (List.mem_cons_self ..)

theorem verifyOracle_wotsReads (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (hv : s.validTail = true)
    (accept : hmsgAcceptLo (h (reqHMsgFolded s.salt msg)) = true)
    (x y z : BitVec 256) (path : VerifyPath h sk (decipher h msg s) (effSig h msg s) x y z) :
    let d := decipher h msg s
    let e := effSig h msg s
    let claims : Fin 4 → BitVec 256 := ![bgsVerifyF h d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL, x, y, z]
    ∀ l : Fin 4,
      reqWotsDigest l.val (htLeafIdx d.pos.val l) (e.ht l).ctr.toNat
        (htTreeAddr d.pos.val l) (claims l) ∈
      queryTrace h (SecFinalTransfer.verifyOracle msg (keygenF h sk) s) := by
  let d := decipher h msg s
  let e := effSig h msg s
  let b := bgsVerifyF h d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
  let t := d.pos.val
  let pk := keygenF h sk
  intro d' e' claims l
  have clearedOf {l : Fin 4} {c r : BitVec 256} (hs : verifyHtLayer256F h t l c (e.ht l) = some r) :
      carryTarget l ((e.ht l).auth (authZero l)) = 0 := by
    by_contra hne
    unfold verifyHtLayer256F at hs
    rw [if_pos hne] at hs
    cases hs
  have appendTrace (q : Query) (mem : q ∈ queryTrace h (SecFinalTransfer.htOracle t e [0, 1, 2, 3] b)) :
      q ∈ queryTrace h (SecFinalTransfer.verifyOracle msg pk s) := by
    unfold SecFinalTransfer.verifyOracle
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [queryTrace_bind_final]
    apply List.mem_append_right
    have hev : evalWithAnswerFn h (SecFinalTransfer.queryH (reqHMsgFolded s.salt msg)) =
        h (reqHMsgFolded s.salt msg) := rfl
    rw [hev]
    simp only [accept, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [queryTrace_bind_final, SecFinalTransfer.eval_bgsOracle, map_eq_pure_bind, queryTrace_bind_final]
    exact List.mem_append_right _ (List.mem_append_left _ mem)
  have step (l : Fin 4) (ls : List (Fin 4)) (a : BitVec 256)
      (hc : carryTarget l ((e.ht l).auth (authZero l)) = 0) :
      reqWotsDigest l.val (htLeafIdx t l) (e.ht l).ctr.toNat (htTreeAddr t l) a ∈
        queryTrace h (SecFinalTransfer.htOracle t e (l :: ls) a) := by
    rw [SecFinalTransfer.htOracle, queryTrace_bind_final]
    exact List.mem_append_left _ (verifyLayer_wots_read h t l (e.ht l) a hc)
  have tail (l : Fin 4) (ls : List (Fin 4)) (a c : BitVec 256) (q : Query)
      (next : verifyHtLayer256F h t l a (e.ht l) = some c)
      (mem : q ∈ queryTrace h (SecFinalTransfer.htOracle t e ls c)) :
      q ∈ queryTrace h (SecFinalTransfer.htOracle t e (l :: ls) a) := by
    rw [SecFinalTransfer.htOracle, queryTrace_bind_final, SecFinalTransfer.eval_htLayerOracle, next]
    exact List.mem_append_right _ mem
  obtain ⟨h0, h1, h2, r3, h3, _⟩ := path
  apply appendTrace
  fin_cases l
  · exact step 0 [1, 2, 3] b (clearedOf h0)
  · exact tail 0 [1, 2, 3] b x _ h0 (step 1 [2, 3] x (clearedOf h1))
  · exact tail 0 [1, 2, 3] b x _ h0 (tail 1 [2, 3] x y _ h1 (step 2 [3] y (clearedOf h2)))
  · exact tail 0 [1, 2, 3] b x _ h0 (tail 1 [2, 3] x y _ h1 (tail 2 [3] y z _ h2 (step 3 [] z (clearedOf h3))))

end ShrincsGolfCandidate.F5_2871.SecFinish
