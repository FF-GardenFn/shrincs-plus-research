import ShrincsGolfCandidate.F5_2871.SaltTape
import ShrincsGolfCandidate.F5_2871.SecCodec
import ShrincsGolfCandidate.F5_2871.BlindCore
import ShrincsGolfCandidate.F5_2871.Rates

/-!
# F5_2871 advance game (folded 129-bit salt, `2^25` walk)

The signer's `H_MSG` prefix is installed under the 129-bit salt `saltOf x = x.extractLsb' 0 129`
of the PRF reply `x`. Search position `c : Fin (2^25)` asks `cellQuery m x c = reqHMsgFolded
(foldSalt (saltOf x) c.val) m`. The fee of a raw `H_MSG` query is `Rates.rHi`.
-/

namespace ShrincsGolfCandidate.F5_2871.SecAdvance

open ShrincsGolf Requests SecCodec Spec BgsCode OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

-- gate target of the signer's walk (fixed by the key and the tree answers)
variable {tgt : Nat → Nat}

def Addresses (m : Message) (q : Query) : Prop :=
  ∃ s : Salt, reqHMsgFolded s m = q

abbrev Counter := Fin (2 ^ 25)

/-- The `H_MSG` request of search position `c` for message `m` under the PRF reply `x`. -/
def cellQuery (m : Message) (x : BitVec 256) (c : Counter) : Query :=
  reqHMsgFolded (foldSalt (saltOf x) c.val) m

/-- `q` is a cell of the signer's search for `m` under the PRF reply `x`. -/
def Matches (m : Message) (x : BitVec 256) (q : Query) : Prop :=
  ∃ c : Counter, cellQuery m x c = q

theorem matches_addresses {m : Message} {x : BitVec 256} {q : Query}
    (h : Matches m x q) : Addresses m q := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨_, rfl⟩

theorem addresses_message {m m' : Message} {q : Query}
    (h : Addresses m q) (h' : Addresses m' q) : m = m' := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨s', hc'⟩ := h'
  exact (hMsg_input_injective hc'.symm).2

theorem matches_message {m m' : Message} {x x' : BitVec 256} {q : Query}
    (h : Matches m x q) (h' : Matches m' x' q) : m = m' :=
  addresses_message (matches_addresses h) (matches_addresses h')

theorem foldSalt_injective (s : Salt) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : foldSalt s a = foldSalt s b) : a = b :=
  foldSalt_injective_step s ha hb h

theorem cellQuery_injective (m : Message) (x : BitVec 256) :
    Function.Injective (cellQuery m x) := by
  intro a b eq
  have hs := (hMsg_input_injective eq).1
  exact Fin.ext (foldSalt_injective _ (a.isLt.trans (by decide)) (b.isLt.trans (by decide)) hs)

theorem tagOf_cellQuery (m : Message) (x : BitVec 256) (c : Counter) : tagOf (cellQuery m x c) = 3 :=
  tagOf_reqHMsgFolded ..

/-- The folded-salt fee of a raw `H_MSG` query: `Rates.rHi`. -/
noncomputable def advanceRate (q : Query) : ENNReal :=
  if tagOf q = 3 then Rates.rHi else 0

/-- A tape row contains a full PRF reply and independent `H_MSG` answers. -/
abbrev Row := BitVec 256 × (Counter → BitVec 256)

def draw : ProbComp Row := do
  let r ← $ᵗ BitVec 256
  let ds ← $ᵗ (Counter → BitVec 256)
  pure (r, ds)

def sample : Nat → ProbComp (List Row)
  | 0 => pure []
  | n + 1 => do
    let row ← draw
    let tail ← sample n
    return row :: tail

theorem sample_length {n : Nat} {t : List Row} (h : t ∈ support (sample n)) :
    t.length = n := by
  induction n generalizing t with
  | zero => simpa [sample] using h
  | succ n ih =>
    simp only [sample, mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨r, _, tail, ht, rfl⟩ := h
    simp only [List.length_cons, ih ht]

theorem draw_randomizer : 𝒮[Prod.fst <$> draw] = 𝒮[$ᵗ BitVec 256] := by
  simp only [draw, map_bind, map_pure]
  apply evalSPMF_ext
  intro x
  rw [probOutput_bind_eq_tsum]
  simp only [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  simp only [← probOutput_bind_eq_tsum, bind_pure]

variable (tgt) in
def stop (r : Row) : Option Nat :=
  findCtrAux (fun ctr => (hmsgAcceptT tgt) (r.2 (Fin.ofNat _ ctr))) (2 ^ 25) 0

def digestQuery (m : Message) (r : Row) (c : Counter) : Query :=
  cellQuery m r.1 c

variable (tgt) in
def Active (r : Row) (c : Counter) : Prop :=
  ∀ n, (stop tgt) r = some n → c.val ≤ n

theorem digestQuery_injective (m : Message) (r : Row) :
    Function.Injective (digestQuery m r) :=
  cellQuery_injective m r.1

variable (tgt) in
noncomputable def programmedAnswer (m : Message) (r : Row) (q : Query) : Option (BitVec 256) := by
  classical
  exact if he : ∃ c, (Active tgt) r c ∧ digestQuery m r c = q then some (r.2 (Classical.choose he)) else none

theorem programmedAnswer_at (m : Message) (r : Row) (c : Counter) (hc : (Active tgt) r c) :
    (programmedAnswer tgt) m r (digestQuery m r c) = some (r.2 c) := by
  classical
  have he : ∃ j, (Active tgt) r j ∧ digestQuery m r j = digestQuery m r c := ⟨c, hc, rfl⟩
  rw [programmedAnswer, dif_pos he, digestQuery_injective m r (Classical.choose_spec he).2]

theorem programmedAnswer_address {m : Message} {r : Row} {q : Query} {x : BitVec 256}
    (h : (programmedAnswer tgt) m r q = some x) : Matches m r.1 q := by
  unfold programmedAnswer at h
  split at h
  next hex => exact ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
  next => cases h

attribute [local irreducible] programmedAnswer stop digestQuery

structure State where
  cache : QueryCache HashSpec
  signed : Message → Option Row

def initial : State := ⟨∅, fun _ => none⟩

variable (tgt) in
noncomputable def install (s : State) (m : Message) (r : Row) : State where
  cache := fun q => ((programmedAnswer tgt) m r q).or (s.cache q)
  signed := Function.update s.signed m (some r)

theorem install_cache (s : State) (m : Message) (r : Row) (q : Query) :
    ((install tgt) s m r).cache q = ((programmedAnswer tgt) m r q).or (s.cache q) := rfl

def cellMemo (s : State) (m : Message) (x : BitVec 256) : Selective.Memo :=
  fun c => s.cache (cellQuery m x c)

variable (tgt) in
/-- The bad event of a first signing: the first accepting cell of the row, read through the
cache, is a cell that is already cached. -/
def advance (s : State) (m : Message) (r : Row) : Prop :=
  (Selective.conflict tgt) (cellMemo s m r.1) r.2

variable (tgt) in
/-- The row the signer installs: cached cells are kept, and off the bad event the first accepting
answer is the first accepting answer of the offline row. -/
noncomputable def effective (s : State) (m : Message) (r : Row) : Row :=
  (r.1, (Selective.blindRow tgt) (cellMemo s m r.1) r.2)

@[simp] theorem effective_fst (s : State) (m : Message) (r : Row) : ((effective tgt) s m r).1 = r.1 := rfl

theorem effective_advance (s : State) (m : Message) (r : Row) :
    (advance tgt) s m ((effective tgt) s m r) ↔ (advance tgt) s m r :=
  Selective.conflict_blindRow _ _

theorem effective_safe (s : State) (m : Message) (r : Row) (clear : ¬(advance tgt) s m r) :
    ((effective tgt) s m r).2 =
      Selective.overlay (cellMemo s m r.1) ((Selective.transplant tgt) (cellMemo s m r.1) r.2) := by
  classical
  have safe : ¬(Selective.conflict tgt) (cellMemo s m r.1) r.2 := clear
  simp [effective, Selective.blindRow, safe]

theorem effective_covered (s : State) (m : Message) (r : Row) (k : Counter)
    (win : (Selective.first tgt) ((effective tgt) s m r).2 = some k) :
    ∃ j, (Selective.first tgt) r.2 = some j ∧ ((effective tgt) s m r).2 k = r.2 j :=
  Selective.blindRow_covered _ _ _ win

variable (tgt) in
noncomputable def signFrom (s : State) (m : Message) (t : List Row) : ProbComp (Row × State × List Row) :=
  match s.signed m with
  | some r => pure (r, s, t)
  | none =>
    match t with
    | [] => (fun u => let r := (effective tgt) s m u; (r, (install tgt) s m r, [])) <$> draw
    | u :: ts => let r := (effective tgt) s m u; pure (r, (install tgt) s m r, ts)

variable (tgt) in
def Coherent (s : State) : Prop :=
  ∀ m r, s.signed m = some r →
    ∀ c, (Active tgt) r c → s.cache (digestQuery m r c) = some (r.2 c)

theorem initial_coherent : (Coherent tgt) initial := by simp [Coherent, initial]

theorem install_coherent {s : State} (h : (Coherent tgt) s) (m : Message) (r : Row) :
    (Coherent tgt) ((install tgt) s m r) := by
  intro n t he c hc
  by_cases hn : n = m
  · subst n
    have ht : r = t := by
      change Function.update s.signed m (some r) m = some t at he
      simpa only [Function.update_self, Option.some.injEq] using he
    subst t
    rw [install_cache, programmedAnswer_at m r c hc]
    rfl
  · have hs : s.signed n = some t := by
      simpa only [install, Function.update_of_ne hn] using he
    have miss : (programmedAnswer tgt) m r (digestQuery n t c) = none := by
      cases hq : (programmedAnswer tgt) m r (digestQuery n t c) with
      | none => rfl
      | some x =>
        have hit := programmedAnswer_address hq
        have hh : Matches n t.1 (digestQuery n t c) := ⟨c, by unfold digestQuery; rfl⟩
        exact (hn (matches_message hh hit)).elim
    rw [install_cache, miss, Option.none_or]
    exact h n t hs c hc

def raw (q : Query) (s : State) : ProbComp (BitVec 256 × State) :=
  (fun z => (z.1, {s with cache := z.2})) <$> (HashSpec.randomOracle q).run s.cache

def Extends (before after : State) : Prop :=
  ∀ q y, before.cache q = some y → after.cache q = some y

theorem Extends.refl (s : State) : Extends s s :=
  fun _ _ h => h

theorem Extends.trans {a b c : State} (ab : Extends a b) (bc : Extends b c) : Extends a c :=
  fun q y h => bc q y (ab q y h)

theorem install_extends (s : State) (m : Message) (r : Row) (clear : ¬(advance tgt) s m r) :
    Extends s ((install tgt) s m ((effective tgt) s m r)) := by
  classical
  intro q a memo
  rw [install_cache]
  cases eq : (programmedAnswer tgt) m ((effective tgt) s m r) q with
  | none => exact memo
  | some b =>
    unfold programmedAnswer at eq
    split at eq
    next witness =>
      let c := Classical.choose witness
      have atc := (Classical.choose_spec witness).2
      have loc : cellMemo s m r.1 c = some a := by
        change s.cache (cellQuery m r.1 c) = _
        have resolve (j : Counter) : digestQuery m ((effective tgt) s m r) j = cellQuery m r.1 j := by
          unfold digestQuery; rw [effective_fst]
        have addr : cellQuery m r.1 c = q := (resolve c).symm.trans atc
        rw [addr, memo]
      have kept : ((effective tgt) s m r).2 c = a := Selective.blindRow_keeps _ _ clear c a loc
      have same : b = a := (Option.some.inj eq).symm.trans kept
      rw [same]; rfl
    next => cases eq

theorem raw_extends (s : State) (q : Query) (out : BitVec 256 × State)
    (run : out ∈ support (raw q s)) : Extends s out.2 ∧ out.2.cache q = some out.1 := by
  rw [raw, support_map] at run
  obtain ⟨⟨value, cache⟩, h, rfl⟩ := run
  rw [randomOracle.run_eq] at h
  cases hc : s.cache q with
  | some previous =>
    simp only [hc, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Extends.refl s, hc⟩
  | none =>
    simp only [hc, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, rfl⟩ := h
    refine ⟨?_, QueryCache.cacheQuery_self _ _ _⟩
    intro r y old
    have ne : r ≠ q := by
      rintro rfl
      rw [hc] at old
      cases old
    exact (QueryCache.cacheQuery_of_ne _ _ ne).trans old

open private expectedValue_bind expectedValue_pure expectedValue_const from ShrincsGolfCandidate.F5_2871.BlindCore

abbrev TapeSpec := World + (Message →ₒ Row)

def ordinary : QueryImpl World (StateT State ProbComp)
  | .inl n => fun s => (fun x => (x, s)) <$> query (spec := unifSpec) n
  | .inr q => fun s => raw q s

variable (tgt) in
/-- The signer can request a row; the public side only sees ordinary replies. -/
noncomputable def programmed : QueryImpl TapeSpec (StateT State ProbComp)
  | .inl q => ordinary q
  | .inr m => fun s => (fun z => (z.1, z.2.1)) <$> (signFrom tgt) s m []

variable (tgt) in
noncomputable def digestRun {α : Type} (p : OracleComp TapeSpec α) : State → List Row → ProbComp (α × State) :=
  OracleComp.construct (fun a s _ => pure (a, s)) (fun q _ rec s t =>
    match q with
    | .inl q => (ordinary q).run s >>= fun z => rec z.1 z.2 t
    | .inr m => (signFrom tgt) s m t >>= fun z => rec z.1 z.2.1 z.2.2) p

/-- Presampling a tape and discarding its unused suffix has the same law as
    drawing on each first signing request, including after tape exhaustion. -/
theorem digest_presample {α : Type} (p : OracleComp TapeSpec α) (s : State) (n : Nat) :
    𝒮[sample n >>= fun t => (digestRun tgt) p s t] = 𝒮[(simulateQ (programmed tgt) p).run s] := by
  induction p using OracleComp.inductionOn generalizing s n with
  | pure a =>
    change 𝒮[sample n >>= fun _ => pure (a, s)] = 𝒮[(pure (a, s) : ProbComp _)]
    apply evalSPMF_ext
    intro x
    rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind]
    cases q with
    | inl q =>
      change 𝒮[sample n >>= fun t => (ordinary q).run s >>= fun z => (digestRun tgt) (k z.1) z.2 t] =
        𝒮[(ordinary q).run s >>= fun z => (simulateQ (programmed tgt) (k z.1)).run z.2]
      rw [evalSPMF_bind_bind_swap]
      exact evalSPMF_bind_congr' _ fun z => ih z.1 z.2 n
    | inr m =>
      change 𝒮[sample n >>= fun t => (signFrom tgt) s m t >>= fun z => (digestRun tgt) (k z.1) z.2.1 z.2.2] =
        𝒮[((fun z => (z.1, z.2.1)) <$> (signFrom tgt) s m []) >>= fun z => (simulateQ (programmed tgt) (k z.1)).run z.2]
      cases hs : s.signed m with
      | some r =>
        simpa only [signFrom, hs, pure_bind, map_pure] using ih r s n
      | none =>
        simp only [signFrom, hs, Functor.map_map, bind_map_left]
        cases n with
        | zero =>
          simp only [sample, pure_bind, bind_map_left]
          exact evalSPMF_bind_congr' _ fun r => by
            simpa only [sample, pure_bind] using ih ((effective tgt) s m r) ((install tgt) s m ((effective tgt) s m r)) 0
        | succ n =>
          simp only [sample, bind_assoc, pure_bind]
          exact evalSPMF_bind_congr' _ fun r => ih ((effective tgt) s m r) ((install tgt) s m ((effective tgt) s m r)) n

variable (tgt) in
/-- Track a deterministic observation alongside the digest oracle, using the
    same effects and tape consumption as the untracked interpreter. -/
noncomputable def trackedHandler {σ : Type}
    (record : (q : TapeSpec.Domain) → TapeSpec.Range q → State → σ → σ) :
    QueryImpl TapeSpec (StateT (State × σ × List Row) ProbComp) :=
  fun q st =>
    let result : ProbComp (TapeSpec.Range q × State × List Row) := match q with
      | .inl w => (fun x => (x.1, x.2, st.2.2)) <$> (ordinary w).run st.1
      | .inr m => (signFrom tgt) st.1 m st.2.2
    (fun x => (x.1, x.2.1, record q x.1 st.1 st.2.1, x.2.2)) <$> result

theorem tracked_presample {α σ : Type}
    (record : (q : TapeSpec.Domain) → TapeSpec.Range q → State → σ → σ)
    (p : OracleComp TapeSpec α) (s : State) (ghost : σ) (n : Nat) :
    let run (t : List Row) := (fun z : α × (State × σ × List Row) => (z.1, z.2.1, z.2.2.1)) <$>
      (simulateQ ((trackedHandler tgt) record) p).run (s, ghost, t)
    𝒮[sample n >>= run] = 𝒮[run []] := by
  dsimp only
  induction p using OracleComp.inductionOn generalizing s ghost n with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    apply evalSPMF_ext
    intro x
    rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  | query_bind q k ih =>
    have exec (t : List Row) :
        (simulateQ ((trackedHandler tgt) record) ((liftM (TapeSpec.query q) : OracleComp TapeSpec _) >>= k)).run
            (s, ghost, t) =
          (((trackedHandler tgt) record q).run (s, ghost, t) >>= fun z =>
            (simulateQ ((trackedHandler tgt) record) (k z.1)).run z.2) := by
      rw [run_simulateQ_query_bind]
    simp only [exec, map_bind]
    simp only [trackedHandler, StateT.run]
    cases q with
    | inl w =>
      simp only [Functor.map_map, bind_map_left]
      rw [evalSPMF_bind_bind_swap]
      exact evalSPMF_bind_congr' _ fun x => ih x.1 x.2 (record (.inl w) x.1 s ghost) n
    | inr m =>
      simp only [bind_map_left, signFrom]
      cases hs : s.signed m with
      | some r =>
        simp only [pure_bind]
        exact ih r s (record (.inr m) r s ghost) n
      | none =>
        cases n with
        | zero => rfl
        | succ n =>
          simp only [sample, bind_assoc, pure_bind, bind_map_left]
          exact evalSPMF_bind_congr' _ fun r =>
            ih ((effective tgt) s m r) ((install tgt) s m ((effective tgt) s m r)) (record (.inr m) ((effective tgt) s m r) s ghost) n

end ShrincsGolfCandidate.F5_2871.SecAdvance
