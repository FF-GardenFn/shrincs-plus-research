import ShrincsGolf
import ShrincsGolf.Statements
import ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase

/-! A single physical tree. Each level has its own finite table on *both*
operands. Neither the trial number nor past/future disclosure is a table key.
The zero trial uses exactly the same read as any other trial. -/
namespace ShrincsGolfCandidate.M167_2832.SecCircuit.PadTable

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase
open scoped ENNReal

noncomputable section

abbrev Raw := BitVec 256
abbrev Cell (N : Type) := (N × N) × Raw
abbrev Column (N : Type) := (N × N) → Raw

/-- A product in bottom-to-top order. A path ends with the last reduced word;
a table or a sibling vector ends with unit. -/
@[reducible] def Chain (A Z : Type) : Nat → Type
  | 0 => Z
  | n+1 => A × Chain A Z n

abbrev Path (N : Type) := Chain (Cell N) N
abbrev Cols (N : Type) := Chain (Column N) Unit
abbrev Sibs (N : Type) := Chain N Unit

inductive Level : Nat → Type where
  | here {n} : Level (n+1)
  | higher {n} : Level n → Level (n+1)

def coord {A Z : Type} : {c : Nat} → Level c → Chain A Z c → A
  | _, .here, s => s.1
  | _, .higher j, s => coord j s.2

def tip {A Z : Type} : {c : Nat} → Chain A Z c → Z
  | 0, z => z
  | n+1, s => tip (A := A) (Z := Z) (c := n) s.2

variable {N T B : Type}

def lastWord {c : Nat} (r : Path N c) : N := tip (A := Cell N) (Z := N) (c := c) r

/-- The row sequence within one trial; the level is its position in this list. -/
def cells {A Z : Type} : {c : Nat} → Chain A Z c → List A
  | 0, _ => []
  | n+1, r => r.1 :: cells (A := A) (Z := Z) (c := n) r.2

def path (red : Raw → N) : {c : Nat} → Sibs N c → Cols N c → N → Path N c
  | 0, _, _, u => u
  | n+1, s, g, u =>
    let q := (s.1, u)
    let v := g.1 q
    ((q, v), path red (c := n) s.2 g.2 (red v))

/-- The table is filled at *exact* complete inputs, including the left operand. -/
def lookup [DecidableEq N] (q : N × N) : List (Cell N) → Option Raw
  | [] => none
  | row :: rows => if q = row.1 then some row.2 else lookup q rows

def install [DecidableEq N] (rows : List (Cell N)) (g : Column N) : Column N :=
  fun q => (lookup q rows).getD (g q)

def fill [DecidableEq N] : {c : Nat} → List (Path N c) → Cols N c → Cols N c
  | 0, _, g => g
  | n+1, past, g =>
    (install (past.map Prod.fst) g.1, fill (c := n) (past.map Prod.snd) g.2)

private theorem fill_succ [DecidableEq N] {n : Nat} (old : List (Path N (n+1)))
    (g : Cols N (n+1)) : fill (c := n+1) old g =
      (install (old.map Prod.fst) g.1, fill (c := n) (old.map Prod.snd) g.2) := rfl

def stackDraw {A : Type} (m : ProbComp A) : (c : Nat) → ProbComp (Chain A Unit c)
  | 0 => pure ()
  | n+1 => do
    let v ← m
    let vs ← stackDraw m n
    return (v,vs)

def wordDraw : ProbComp Raw := $ᵗ Raw

@[instance_reducible] def columnSampler (N : Type) [Fintype N] : SampleableType (Column N) := by
  classical exact inferInstance

def columnDraw (N : Type) [Fintype N] : ProbComp (Column N) :=
  @uniformSample _ (columnSampler N)

def tables (N : Type) [Fintype N] (c : Nat) : ProbComp (Cols N c) :=
  stackDraw (columnDraw N) c

private theorem tables_succ_bind [Fintype N] (n : Nat) (k : Cols N (n+1) → ProbComp B) :
    (tables N (n+1) >>= k) = (columnDraw N >>= fun h => tables N n >>= fun gs => k (h,gs)) := by
  change ((columnDraw N >>= fun h => tables N n >>= fun gs => pure (h,gs)) >>= k) = _
  simp only [bind_assoc, pure_bind]

/-- Move just the first column ahead of an independent draw, leaving the tail tables after it. -/
private theorem tables_succ_swap_head [Fintype N] {A : Type} (n : Nat) (m : ProbComp A)
    (k : A → Cols N (n+1) → ProbComp B) :
    𝒮[m >>= fun a => tables N (n+1) >>= k a] =
      𝒮[columnDraw N >>= fun h => m >>= fun a => tables N n >>= fun gs => k a (h,gs)] := by
  have hexpand (a : A) :
      𝒮[tables N (n+1) >>= k a] =
        𝒮[columnDraw N >>= fun h => tables N n >>= fun gs => k a (h,gs)] :=
    congrArg (fun p : ProbComp B => 𝒮[p]) (tables_succ_bind (N := N) n (k a))
  exact (evalSPMF_bind_congr' m hexpand).trans
    (evalSPMF_bind_bind_swap m (columnDraw N) (fun a h => tables N n >>= fun gs => k a (h,gs)))

private theorem refresh [Fintype N] [DecidableEq N] (q : N × N)
    (k : Column N → ProbComp B) :
    𝒮[wordDraw >>= fun v => columnDraw N >>= fun g => k (Function.update g q v)] =
      𝒮[columnDraw N >>= k] := by
  let _ : SampleableType (Column N) := columnSampler N
  have h := evalSPMF_uniformSample_bind_update (R := Raw) q
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [wordDraw, columnDraw, evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

def readCell [DecidableEq N] (rows : List (Cell N)) (q : N × N) : ProbComp Raw :=
  match lookup q rows with
  | some v => pure v
  | none => wordDraw

private theorem readCell_head [DecidableEq N] (q : N × N) (v : Raw) (rows : List (Cell N)) :
    readCell ((q,v) :: rows) q = pure v := by
  have found : lookup q ((q,v) :: rows) = some v := by
    rw [lookup, if_pos (show q = q from rfl)]
  rw [readCell, found]

private theorem install_old [DecidableEq N] {rows : List (Cell N)} {q : N × N} {v : Raw}
    (hv : lookup q rows = some v) (g : Column N) :
    install ((q,v)::rows) g = install rows g := by
  funext p
  by_cases e : p = q
  · subst p; simp [install, lookup, hv]
  · simp [install, lookup, e]

private theorem install_new [DecidableEq N] {rows : List (Cell N)} {q : N × N}
    (hv : lookup q rows = none) (v : Raw) (g : Column N) :
    install ((q,v)::rows) g = install rows (Function.update g q v) := by
  funext p
  by_cases e : p = q
  · subst p; simp [install, lookup, hv]
  · simp [install, lookup, e]

theorem cell_joint [Fintype N] [DecidableEq N] (rows : List (Cell N)) (q : N × N)
    (k : Raw → Column N → ProbComp B) :
    𝒮[readCell rows q >>= fun v => columnDraw N >>= fun g => k v (install ((q,v)::rows) g)] =
    𝒮[columnDraw N >>= fun g => k (install rows g q) (install rows g)] := by
  cases h : lookup q rows with
  | some v =>
    simp only [readCell, h, pure_bind, install_old h]
    apply evalSPMF_bind_congr' _; intro g
    rw [show install rows g q = v by simp [install,h]]
  | none =>
    rw [readCell,h]
    have H := refresh q (fun g => k (install rows g q) (install rows g))
    refine Eq.trans ?_ H
    apply evalSPMF_bind_congr' _; intro v
    apply evalSPMF_bind_congr' _; intro g
    rw [install_new h, show install rows (Function.update g q v) q = v by simp [install,h]]

/-- Each prior trial contributed one row at this column. Within a trial
there is no second visit to the column, so we can descend with just the tails. -/
def drawPath [DecidableEq N] (red : Raw → N) :
    {c : Nat} → Sibs N c → List (Path N c) → N → ProbComp (Path N c)
  | 0, _, _, u => pure u
  | n+1, s, past, u => do
    let v ← readCell (past.map Prod.fst) (s.1,u)
    let r ← drawPath red (c := n) s.2 (past.map Prod.snd) (red v)
    return (((s.1,u),v),r)

/-- Retain the actual path *and* its completion, also from a nonempty cache. -/
theorem path_joint [Fintype N] [DecidableEq N] (red : Raw → N) (c : Nat)
    (s : Sibs N c) (old : List (Path N c)) (u : N) (k : Path N c → Cols N c → ProbComp B) :
    𝒮[drawPath red s old u >>= fun r => tables N c >>= fun g => k r (fill (r::old) g)] =
    𝒮[tables N c >>= fun g => k (path red s (fill old g) u) (fill old g)] := by
  revert s old u k
  induction c with
  | zero => intro s old u k; simp only [drawPath,tables,stackDraw,pure_bind,fill,path]
  | succ n ih =>
    intro s old u k
    let q := (s.1,u)
    let heads := old.map Prod.fst
    let tails := old.map Prod.snd
    let K (v : Raw) (h : Column N) := tables N n >>= fun gs =>
      k ((q,v), path red s.2 (fill tails gs) (red v)) (h, fill tails gs)
    trans 𝒮[readCell heads q >>= fun v => columnDraw N >>= fun h =>
      K v (install ((q,v)::heads) h)]
    · simp only [drawPath, bind_assoc, pure_bind]
      apply evalSPMF_bind_congr' (readCell heads q); intro v
      let cont (r : Path N n) (g : Cols N (n+1)) :=
        k ((q,v),r) (fill (c := n+1) (((q,v),r) :: old) g)
      refine (tables_succ_swap_head (N := N) n (drawPath red (c := n) s.2 tails (red v)) cont).trans ?_
      apply evalSPMF_bind_congr' (columnDraw N); intro h
      have htail := ih s.2 tails (red v)
        (fun r gs => k ((q,v),r) (install ((q,v)::heads) h,gs))
      simpa only [cont, fill_succ, List.map_cons, K] using htail
    · refine (cell_joint heads q K).trans ?_
      let kFull (g : Cols N (n+1)) := k (path red s (fill old g) u) (fill old g)
      exact congrArg (fun m : ProbComp B => 𝒮[m]) (tables_succ_bind (N := N) n kFull).symm

/-- Build the ordinary zero path from the already sampled raw coordinates of
the circuit, retaining the addresses needed to preload the dictionary. -/
def fromTape (red : Raw → N) : {c : Nat} → Sibs N c → Chain Raw Unit c → N → Path N c
  | 0, _, _, u => u
  | n+1, s, v, u => (((s.1,u),v.1),fromTape red (c := n) s.2 v.2 (red v.1))

theorem zero_path_law [DecidableEq N] (red : Raw → N) (c : Nat) (s : Sibs N c) (u : N)
    (k : Path N c → ProbComp B) :
    𝒮[drawPath red s [] u >>= k] = 𝒮[stackDraw wordDraw c >>= fun v => k (fromTape red s v u)] := by
  revert s u k
  induction c with
  | zero => intro s u k; simp only [drawPath,stackDraw,fromTape,pure_bind]
  | succ n ih =>
    intro s u k
    simp only [drawPath,stackDraw,List.map_nil,readCell,lookup,fromTape,bind_assoc,pure_bind]
    apply evalSPMF_bind_congr' _; intro v
    exact ih s.2 (red v) (fun r => k (((s.1,u),v),r))

/-- A successful winner is stored separately for convenience, and occurs just
once in the chronological row stream. The newest trial is at the head of rev. -/
structure Record (A : Type) where
  rev : List A
  winner : Option A

abbrev Attempt (T N : Type) (c : Nat) := T × Path N c

def rowStream {c : Nat} (r : Record (Attempt T N c)) : List (T × Nat × Cell N) :=
  r.rev.reverse.flatMap fun a =>
    (cells (A := Cell N) (Z := N) (c := c) a.2).zipIdx.map fun e => (a.1,e.2,e.1)

def stopAtHit (ok : T → Bool) : List T → List T → Record T
  | [], old => ⟨old,none⟩
  | t::ts, old => if ok t then ⟨t::old,some t⟩ else stopAtHit ok ts (t::old)

theorem first_nil (ok : T → Bool) (old : List T) :
    stopAtHit ok [] old = ⟨old,none⟩ := rfl

theorem first_yes (ok : T → Bool) (t : T) (ts old : List T) (h : ok t = true) :
    stopAtHit ok (t::ts) old = ⟨t::old,some t⟩ := by rw [stopAtHit, if_pos h]

theorem first_no (ok : T → Bool) (t : T) (ts old : List T) (h : ok t ≠ true) :
    stopAtHit ok (t::ts) old = stopAtHit ok ts (t::old) := by rw [stopAtHit, if_neg h]

private theorem reverse_cons_append (t : T) (old rest : List T) :
    (t :: old).reverse ++ rest = old.reverse ++ (t :: rest) := by
  rw [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Exact chronological specification, including no-hit and a hit at zero. -/
theorem first_spec (ok : T → Bool) (ts old : List T) :
    match (stopAtHit ok ts old).winner with
    | none => (stopAtHit ok ts old).rev.reverse = old.reverse ++ ts ∧ ∀ t ∈ ts, ok t ≠ true
    | some w => ∃ pre post, ts = pre ++ w::post ∧
        (stopAtHit ok ts old).rev.reverse = old.reverse ++ (pre ++ [w]) ∧
        ok w = true ∧ ∀ t ∈ pre, ok t ≠ true := by
  induction ts generalizing old with
  | nil =>
    rw [first_nil]
    exact ⟨(List.append_nil _).symm, fun t ht => (List.not_mem_nil ht).elim⟩
  | cons t ts ih =>
    by_cases ht : ok t = true
    · rw [first_yes _ _ _ _ ht]
      refine ⟨[], ts, (List.nil_append _).symm, ?_, ht, fun z hz => (List.not_mem_nil hz).elim⟩
      rw [List.reverse_cons, List.nil_append]
    · rw [first_no _ _ _ _ ht]
      have step := ih (t::old)
      generalize stopAtHit ok ts (t::old) = r at step ⊢
      generalize r.winner = outcome at step ⊢
      cases outcome with
      | none =>
        exact ⟨step.1.trans (reverse_cons_append t old ts),
          fun z hz => (List.mem_cons.mp hz).elim (fun e => by subst z; exact ht) (step.2 z)⟩
      | some w =>
        obtain ⟨pre,post,hL,hrev,hw,hm⟩ := step
        have chron := hrev.trans (reverse_cons_append t old (pre ++ [w]))
        refine ⟨t :: pre, post, ?_, ?_, hw,
          fun z hz => (List.mem_cons.mp hz).elim (fun e => by subst z; exact ht) (hm z)⟩
        · rw [List.cons_append]
          exact congrArg (t :: ·) hL
        · rw [List.cons_append]
          exact chron

def passed (redTest : N → Bool) {c : Nat} (a : Attempt T N c) : Bool :=
  redTest (lastWord a.2)

def attempt (red : Raw → N) {c : Nat} (s : Sibs N c) (g : Cols N c)
    (start : T → N) (t : T) : Attempt T N c := (t,path red s g (start t))

def replay (red : Raw → N) {c : Nat} (s : Sibs N c) (g : Cols N c)
    (start : T → N) (hit : N → Bool) (ts : List T) (old : List (Attempt T N c)) :=
  stopAtHit (passed hit) (ts.map (attempt red s g start)) old

/-- Continuation form keeps the kernel small at the concrete fuel. old contains
the actual trials, not just a set of compressed outputs. -/
def scan [DecidableEq N] (red : Raw → N) {c : Nat} (s : Sibs N c)
    (start : T → N) (hit : N → Bool) (k : Record (Attempt T N c) → ProbComp B) :
    List T → List (Attempt T N c) → ProbComp B
  | [], old => k ⟨old,none⟩
  | t::ts, old => drawPath red s (old.map Prod.snd) (start t) >>= fun r =>
    if hit (lastWord r) then k ⟨(t,r)::old,some (t,r)⟩
    else scan red s start hit k ts ((t,r)::old)

theorem scan_nil [DecidableEq N] (red : Raw → N) {c : Nat} (s : Sibs N c)
    (start : T → N) (hit : N → Bool) (k : Record (Attempt T N c) → ProbComp B) (old) :
    scan red s start hit k [] old = k ⟨old,none⟩ := rfl

theorem scan_cons [DecidableEq N] (red : Raw → N) {c : Nat} (s : Sibs N c)
    (start : T → N) (hit : N → Bool) (k : Record (Attempt T N c) → ProbComp B) (t ts old) :
    scan red s start hit k (t::ts) old =
      drawPath red s (old.map Prod.snd) (start t) >>= fun r =>
        if hit (lastWord r) then k ⟨(t,r)::old,some (t,r)⟩
        else scan red s start hit k ts ((t,r)::old) := rfl

attribute [irreducible] scan stopAtHit

theorem scan_bind [DecidableEq N] (red : Raw → N) {c : Nat} (s : Sibs N c)
    (start : T → N) (hit : N → Bool) (ts : List T) (old : List (Attempt T N c))
    (k : Record (Attempt T N c) → ProbComp B) :
    (scan red s start hit pure ts old >>= k) = scan red s start hit k ts old := by
  induction ts generalizing old with
  | nil => rw [scan_nil,scan_nil,pure_bind]
  | cons t ts ih =>
    rw [scan_cons,scan_cons,bind_assoc]
    apply congrArg (fun f => drawPath red s (old.map Prod.snd) (start t) >>= f)
    funext r
    by_cases h : hit (lastWord r) = true
    · rw [if_pos h,if_pos h,pure_bind]
    · rw [if_neg h,if_neg h,ih]

theorem replay_cons (red : Raw → N) {c : Nat} (s : Sibs N c) (g : Cols N c)
    (start : T → N) (hit : N → Bool) (t : T) (ts : List T) (old : List (Attempt T N c))
    (p : Path N c) (hp : path red s g (start t) = p) :
    replay red s g start hit (t::ts) old =
      if hit (lastWord p) then ⟨(t,p)::old,some (t,p)⟩ else replay red s g start hit ts ((t,p)::old) := by
  unfold replay
  rw [List.map_cons,show attempt red s g start t = (t,p) by unfold attempt; rw [hp]]
  by_cases e : hit (lastWord p) = true
  · rw [first_yes (passed hit) (t,p) _ _ e,if_pos e]
  · rw [first_no (passed hit) (t,p) _ _ e,if_neg e]

/-- Sample the record, overlay exactly its dictionary onto an independent
table; or complete the initial table stopAtHit and record its deterministic replay.
The continuation can inspect *both* the record and the full table. -/
theorem stopped_completion_joint [Fintype N] [DecidableEq N] (red : Raw → N) {c : Nat}
    (s : Sibs N c) (start : T → N) (hit : N → Bool) (ts : List T)
    (old : List (Attempt T N c)) (k : Record (Attempt T N c) → Cols N c → ProbComp B) :
    𝒮[scan red s start hit pure ts old >>= fun r => tables N c >>= fun g =>
      k r (fill (r.rev.map Prod.snd) g)] =
    𝒮[tables N c >>= fun g =>
      let h := fill (old.map Prod.snd) g
      k (replay red s h start hit ts old) h] := by
  rw [scan_bind]
  induction ts generalizing old with
  | nil =>
    rw [scan_nil]
    change _ = 𝒮[tables N c >>= fun g =>
      k (stopAtHit (passed hit) [] old) (fill (old.map Prod.snd) g)]
    rw [first_nil]
  | cons t ts ih =>
    rw [scan_cons]
    let follow (r : Path N c) (g : Cols N c) :=
      if hit (lastWord r) then k ⟨(t,r)::old,some (t,r)⟩ g
      else k (replay red s g start hit ts ((t,r)::old)) g
    trans 𝒮[drawPath red s (old.map Prod.snd) (start t) >>= fun r =>
      tables N c >>= fun g => follow r (fill (r :: old.map Prod.snd) g)]
    · apply evalSPMF_bind_congr' _; intro r
      have paths : ((t,r) :: old).map Prod.snd = r :: old.map Prod.snd := by
        rw [List.map_cons]
      by_cases h : hit (lastWord r) = true
      · rw [if_pos h]
        apply evalSPMF_bind_congr' _; intro g
        change 𝒮[k ⟨(t,r)::old,some (t,r)⟩ (fill (((t,r)::old).map Prod.snd) g)] = _
        simp only [paths, follow, if_pos h]
      · rw [if_neg h, ih ((t,r)::old)]
        apply evalSPMF_bind_congr' _; intro g
        simp only [paths, follow, if_neg h]
    · refine (path_joint red c s (old.map Prod.snd) (start t) follow).trans ?_
      apply evalSPMF_bind_congr' _; intro g
      let h := fill (old.map Prod.snd) g
      let p := path red s h (start t)
      change 𝒮[follow p h] = 𝒮[k (replay red s h start hit (t::ts) old) h]
      rw [replay_cons red s h start hit t ts old p rfl]
      by_cases e : hit (lastWord p) = true
      · simp only [follow, if_pos e]
      · simp only [follow, if_neg e]

theorem fill_empty [DecidableEq N] (c : Nat) (g : Cols N c) :
    fill ([] : List (Path N c)) g = g := by
  induction c with
  | zero => rfl
  | succ n ih =>
    have head : install [] g.1 = g.1 := by
      funext q
      simp only [install, lookup, Option.getD_none]
    simp only [fill_succ, List.map_nil, head, ih g.2]

/-- The word recorded for this level is the completed table's answer at
the full input. Thus even two misses at the same input replay identically. -/
theorem path_answer (red : Raw → N) {c : Nat} (j : Level c)
    (s : Sibs N c) (g : Cols N c) (u : N) :
    let row := coord j (path red s g u)
    row.2 = coord j g row.1 := by
  revert s g u
  induction j with
  | here => intro s g u; rfl
  | higher j ih => intro s g u; exact ih s.2 g.2 _

/-- Equality *after reduction* at a common level forces identical suffixes,
including the last answer; equality of the raw words is unnecessary. -/
theorem suffix_eq (red : Raw → N) {c : Nat} (j : Level c)
    (s : Sibs N c) (g : Cols N c) (u v : N)
    (h : red (coord j (path red s g u)).2 = red (coord j (path red s g v)).2) :
    lastWord (path red s g u) = lastWord (path red s g v) := by
  revert s g u v h
  induction j with
  | here =>
    intro s g u v h
    change red (g.1 (s.1,u)) = red (g.1 (s.1,v)) at h
    change lastWord (path red s.2 g.2 (red (g.1 (s.1,u)))) =
      lastWord (path red s.2 g.2 (red (g.1 (s.1,v))))
    rw [h]
  | higher j ih => intro s g u v h; exact ih s.2 g.2 _ _ h

theorem miss_not_binding (red : Raw → N) {c : Nat} (j : Level c)
    (s : Sibs N c) (g : Cols N c) (hit : N → Bool) (u v : N)
    (miss : hit (lastWord (path red s g u)) ≠ true)
    (win : hit (lastWord (path red s g v)) = true) :
    red (coord j (path red s g u)).2 ≠ red (coord j (path red s g v)).2 :=
  fun e => miss ((congrArg hit (suffix_eq red j s g u v e)).trans win)

theorem miss_start_ne (red : Raw → N) {c : Nat} (s : Sibs N c) (g : Cols N c)
    (hit : N → Bool) (u v : N) (miss : hit (lastWord (path red s g u)) ≠ true)
    (win : hit (lastWord (path red s g v)) = true) : u ≠ v := by
  intro e
  rw [e] at miss
  exact miss win

theorem first_source (ok : T → Bool) (ts old : List T) {a : T}
    (ha : a ∈ (stopAtHit ok ts old).rev) : a ∈ ts ∨ a ∈ old := by
  induction ts generalizing old with
  | nil => rw [first_nil] at ha; exact Or.inr ha
  | cons t ts ih =>
    by_cases h : ok t = true
    · rw [first_yes _ _ _ _ h] at ha
      exact (List.mem_cons.mp ha).elim (fun e => Or.inl (List.mem_cons.mpr (.inl e))) Or.inr
    · rw [first_no _ _ _ _ h] at ha
      rcases ih _ ha with htail | hprev
      · exact Or.inl (List.mem_cons_of_mem t htail)
      · exact (List.mem_cons.mp hprev).elim (fun e => Or.inl (List.mem_cons.mpr (.inl e))) Or.inr

theorem found_source (ok : T → Bool) (ts old : List T) {w : T}
    (hw : (stopAtHit ok ts old).winner = some w) :
    w ∈ ts ∧ ok w = true ∧ ∀ a ∈ (stopAtHit ok ts old).rev, a ∈ old ∨ a = w ∨ ok a ≠ true := by
  have h := first_spec ok ts old
  rw [hw] at h
  obtain ⟨pre,post,eqL,eqR,win,lose⟩ := h
  refine ⟨by rw [eqL]; exact List.mem_append_right pre List.mem_cons_self, win, ?_⟩
  intro a ha
  have hr := List.mem_reverse.mpr ha
  rw [eqR,List.mem_append] at hr
  rcases hr with hp | hp
  · exact Or.inl (List.mem_reverse.mp hp)
  · rcases List.mem_append.mp hp with hp | hp
    · exact Or.inr (Or.inr (lose _ hp))
    · exact Or.inr (Or.inl (List.mem_singleton.mp hp))

/-- This is the binding form used after frame inversion: a cached reduced
answer matching the winner at that level came from the winning complete key. -/
theorem binding_cached_query (red : Raw → N) {c : Nat} (j : Level c) (s : Sibs N c)
    (g : Cols N c) (start : T → N) (hit : N → Bool) (ts : List T)
    {w a : Attempt T N c} (hw : (replay red s g start hit ts []).winner = some w)
    (ha : a ∈ (replay red s g start hit ts []).rev)
    (hm : red (coord j a.2).2 = red (coord j w.2).2) :
    (coord j a.2).1 = (coord j w.2).1 := by
  obtain ⟨wm,win,split⟩ := found_source _ _ _ hw
  rcases split a ha with nil | eq | miss
  · exact (List.not_mem_nil nil).elim
  · rw [eq]
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp wm
    obtain hmemb | hn := first_source _ _ _ ha
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp hmemb
      exact (miss_not_binding red j s g hit (start u) (start v) miss win hm).elim
    · exact (List.not_mem_nil hn).elim

/-- A preloaded, already built zero path does no fresh sampling, even if its
answer happens to equal an answer at a different level. -/
theorem replay_built [DecidableEq N] (red : Raw → N) (c : Nat) (s : Sibs N c)
    (g : Cols N c) (u : N) (old : List (Path N c)) :
    drawPath red s (path red s g u :: old) u = pure (path red s g u) := by
  revert s g u old
  induction c with
  | zero => intro s g u old; rfl
  | succ n ih =>
    intro s g u old
    have tail := ih s.2 g.2 (red (g.1 (s.1,u))) (old.map Prod.snd)
    simp only [drawPath, path, List.map_cons, readCell_head, pure_bind, tail]

/-- The dictionary and the row stream are two views of the same record. -/
def recordReplay [DecidableEq N] {c : Nat} (r : Record (Attempt T N c))
    (j : Level c) (q : N × N) : Option Raw :=
  lookup q (r.rev.map fun a => coord j a.2)

theorem lookup_source [DecidableEq N] (q : N × N) (v : Raw) (rows : List (Cell N))
    (h : lookup q rows = some v) : (q,v) ∈ rows := by
  induction rows with
  | nil => cases h
  | cons r rs ih =>
    obtain ⟨p,w⟩ := r
    by_cases e : q = p
    · rw [lookup,if_pos e] at h
      exact List.mem_cons.mpr (.inl (Prod.ext e (Option.some.inj h).symm))
    · rw [lookup,if_neg e] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem recordReplay_source [DecidableEq N] {c : Nat} (r : Record (Attempt T N c))
    (j : Level c) (q : N × N) (v : Raw) (h : recordReplay r j q = some v) :
    ∃ a ∈ r.rev, coord j a.2 = (q,v) :=
  List.mem_map.mp (lookup_source q v _ h)

theorem lookup_of_consistent [DecidableEq N] (g : Column N) (rows : List (Cell N))
    (ok : ∀ r ∈ rows, r.2 = g r.1) (r : Cell N) (mem : r ∈ rows) :
    lookup r.1 rows = some r.2 := by
  induction rows with
  | nil => exact (List.not_mem_nil mem).elim
  | cons v vs ih =>
    obtain ⟨q,w⟩ := v
    by_cases eq : r.1 = q
    · rw [lookup,if_pos eq]
      exact congrArg some ((ok _ List.mem_cons_self).trans ((congrArg g eq).symm.trans (ok r mem).symm))
    · rw [lookup,if_neg eq]
      apply ih (fun v hv => ok v (List.mem_cons_of_mem _ hv))
      exact (List.mem_cons.mp mem).resolve_left (fun he => eq (congrArg Prod.fst he))

/-- At every level fill uses a visited full key iff the dictionary contains
it, otherwise it leaves the independent base answer in place. -/
theorem fill_at [DecidableEq N] {c : Nat} (j : Level c) (old : List (Path N c))
    (g : Cols N c) (q : N × N) :
    coord j (fill old g) q = (lookup q (old.map (coord j))).getD (coord j g q) := by
  revert old g
  induction j with
  | here => intro old g; rfl
  | higher j ih =>
    intro old g
    have tail := ih (old.map Prod.snd) g.2
    rw [fill_succ]
    change coord j (fill (old.map Prod.snd) g.2) q =
      (lookup q (old.map fun p => coord j p.2)).getD (coord j g.2 q)
    simpa only [List.map_map, Function.comp_def] using tail

def Completes {c : Nat} (g : Cols N c) (r : Record (Attempt T N c)) : Prop :=
  ∀ a ∈ r.rev, ∀ j : Level c, (coord j a.2).2 = coord j g (coord j a.2).1

theorem replay_completes (red : Raw → N) {c : Nat} (s : Sibs N c) (g : Cols N c)
    (start : T → N) (hit : N → Bool) (ts : List T) :
    Completes g (replay red s g start hit ts []) := by
  intro a ha j
  rcases first_source _ _ _ ha with hm | hn
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
    exact path_answer red j s g (start t)
  · exact (List.not_mem_nil hn).elim

theorem recordReplay_consistent [DecidableEq N] {c : Nat} {g : Cols N c}
    {r : Record (Attempt T N c)} (hg : Completes g r) (a : Attempt T N c) (ha : a ∈ r.rev)
    (j : Level c) : recordReplay r j (coord j a.2).1 = some (coord j a.2).2 := by
  unfold recordReplay
  refine lookup_of_consistent (coord j g) (r.rev.map fun v => coord j v.2) ?_
    (coord j a.2) (List.mem_map.mpr ⟨a,ha,rfl⟩)
  intro row hrow
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hrow
  exact hg v hv j

theorem completes_fill [DecidableEq N] {c : Nat} {g : Cols N c} {r : Record (Attempt T N c)}
    (hg : Completes g r) (base : Cols N c) : Completes (fill (r.rev.map Prod.snd) base) r := by
  intro a ha j
  rw [fill_at,List.map_map]
  change (coord j a.2).2 = (recordReplay r j (coord j a.2).1).getD _
  rw [recordReplay_consistent hg a ha j, Option.getD_some]

private theorem path_of_support [DecidableEq N] (red : Raw → N) (c : Nat) (s : Sibs N c)
    (old : List (Path N c)) (u : N) (g : Cols N c) (r : Path N c)
    (hr : r ∈ support (drawPath red s old u))
    (ok : ∀ j : Level c, (coord j r).2 = coord j g (coord j r).1) :
    path red s g u = r := by
  revert s old u g r hr ok
  induction c with
  | zero =>
    intro s old u g r hr _
    rw [drawPath,support_pure,Set.mem_singleton_iff] at hr
    exact hr.symm
  | succ n ih =>
    intro s old u g r hr ok
    rw [drawPath,mem_support_bind_iff] at hr
    obtain ⟨v,_,hr⟩ := hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨p,hp,hr⟩ := hr
    rw [support_pure,Set.mem_singleton_iff] at hr
    subst r
    have hv : v = g.1 (s.1,u) := ok .here
    have htail := ih s.2 (old.map Prod.snd) (red v) g.2 p hp (fun j => ok (.higher j))
    change (((s.1,u),g.1 (s.1,u)),path red s.2 g.2 (red (g.1 (s.1,u)))) = _
    rw [← hv,htail]

/-- Support invariant. Earlier rows remain, and *every* table agreeing with
the recorded answers reproduces exactly this outcome and complete row stream. -/
theorem validRecord_of_support [DecidableEq N] (red : Raw → N) {c : Nat}
    (s : Sibs N c) (start : T → N) (hit : N → Bool) (ts : List T) (old : List (Attempt T N c))
    (r : Record (Attempt T N c)) (hr : r ∈ support (scan red s start hit pure ts old)) :
    (∀ a ∈ old, a ∈ r.rev) ∧ ∀ g, Completes g r → replay red s g start hit ts old = r := by
  induction ts generalizing old r with
  | nil =>
    rw [scan_nil,support_pure,Set.mem_singleton_iff] at hr
    subst r
    exact ⟨fun _ ha => ha, fun _ _ => first_nil _ _⟩
  | cons t ts ih =>
    rw [scan_cons,mem_support_bind_iff] at hr
    obtain ⟨p,hp,hr⟩ := hr
    by_cases e : hit (lastWord p) = true
    · rw [if_pos e,support_pure,Set.mem_singleton_iff] at hr
      subst r
      refine ⟨fun _ ha => List.mem_cons_of_mem _ ha, ?_⟩
      intro g hg
      have eq := path_of_support red c s _ _ g p hp (hg (t,p) List.mem_cons_self)
      rw [replay_cons red s g start hit t ts old p eq,if_pos e]
    · rw [if_neg e] at hr
      obtain ⟨ext,rest⟩ := ih ((t,p)::old) r hr
      refine ⟨fun a ha => ext a (List.mem_cons_of_mem _ ha), ?_⟩
      intro g hg
      have eq := path_of_support red c s _ _ g p hp (hg (t,p) (ext _ List.mem_cons_self))
      rw [replay_cons red s g start hit t ts old p eq,if_neg e]
      exact rest g hg

theorem column_eval [Fintype N] [DecidableEq N] (q : N × N) (k : Raw → ProbComp B) :
    𝒮[columnDraw N >>= fun g => k (g q)] = 𝒮[wordDraw >>= k] := by
  refine (refresh q (fun g => k (g q))).symm.trans ?_
  apply evalSPMF_bind_congr' _; intro v
  simp only [Function.update_self]
  exact evalSPMF_bind_const_of_probFailure_zero _ (by simp [columnDraw]) _

end
end ShrincsGolfCandidate.M167_2832.SecCircuit.PadTable
