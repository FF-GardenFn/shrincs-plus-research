import ShrincsGolfCandidate.M167_2832.SecCircuit
import ShrincsGolfCandidate.M167_2832.SecPadTableProd

/-! A stopped trace on physical SHA frames. The zero raw words are supplied by
the ordinary circuit. They are not redrawn. Complete column tables occur only
in the replay witness and in the equivalent eager law. -/
namespace ShrincsGolfCandidate.M167_2832.SecCircuit

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase
open scoped ENNReal

noncomputable section

namespace PadRows
open PadTable

def offset : {n : Nat} → Level n → Fin n
  | _, .here => 0
  | _, .higher j => (offset j).succ

def level : {n : Nat} → Fin n → Level n
  | 0, j => j.elim0
  | _+1, j => Fin.cases .here (fun u => .higher (level u)) j

theorem offset_level {n : Nat} (j : Fin n) : offset (level j) = j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih => refine Fin.cases rfl (fun u => congrArg Fin.succ (ih u)) j

theorem level_offset {n : Nat} (j : Level n) : level (offset j) = j := by
  induction j with
  | here => rfl
  | higher j ih => exact congrArg Level.higher ih

/-- Value *entering* the j-th join, including the terminal value at j=c. -/
def nodeAt : {c : Nat} → Path Node c → Fin (c+1) → Node
  | 0, p, _ => p
  | _+1, p, j => Fin.cases p.1.1.2 (fun u => nodeAt p.2 u) j

theorem nodeAt_last (c : Nat) (p : Path Node c) : nodeAt p (Fin.last c) = lastWord p := by
  induction c with
  | zero => rfl
  | succ c ih => exact ih p.2

private theorem nodeAt_start_of (red : Raw → Node) (c : Nat) (s : Sibs Node c)
    (g : Cols Node c) (u : Node) : nodeAt (path red s g u) 0 = u := by
  cases c <;> rfl

theorem nodeAt_start (c : Nat) (s : Sibs Node c) (g : Cols Node c) (u : Node) :
    nodeAt (path merkleNodeOf s g u) 0 = u :=
  nodeAt_start_of merkleNodeOf c s g u

theorem nodeAt_tape_start (c : Nat) (s : Sibs Node c) (v : Chain Raw Unit c) (u : Node) :
    nodeAt (fromTape merkleNodeOf s v u) 0 = u := by cases c <;> rfl

theorem nodeAt_before {c : Nat} (j : Level c) (p : Path Node c) :
    nodeAt p (offset j).castSucc = (coord j p).1.2 := by
  induction j with
  | here => rfl
  | higher j ih => exact ih p.2

-- Induct with a variable reducer. The successor cases only pass the next word
-- to the tail; conversion should never need the bit arithmetic in merkleNodeOf.
private theorem nodeAt_after_of (red : Raw → Node) {c : Nat} (j : Level c)
    (s : Sibs Node c) (g : Cols Node c) (u : Node) :
    nodeAt (path red s g u) (offset j).succ = red (coord j (path red s g u)).2 := by
  revert s g u
  induction j with
  | here =>
    intro s g u
    exact nodeAt_start_of red _ s.2 g.2 (red (g.1 (s.1,u)))
  | higher j ih =>
    intro s g u
    exact ih s.2 g.2 (red (g.1 (s.1,u)))

theorem nodeAt_after {c : Nat} (j : Level c) (s : Sibs Node c) (g : Cols Node c) (u : Node) :
    nodeAt (path merkleNodeOf s g u) (offset j).succ =
      merkleNodeOf ((coord j (path merkleNodeOf s g u)).2) :=
  nodeAt_after_of merkleNodeOf j s g u

theorem nodeAt_tape_after {c : Nat} (j : Level c) (s : Sibs Node c) (v : Chain Raw Unit c) (u : Node) :
    nodeAt (fromTape merkleNodeOf s v u) (offset j).succ = merkleNodeOf (coord j v) := by
  induction j generalizing u with
  | here => exact nodeAt_tape_start _ s.2 v.2 _
  | higher j ih => exact ih s.2 v.2 _

private theorem tape_projections {N : Type} (red : Raw → N) {c : Nat} (j : Level c)
    (s : Sibs N c) (v : Chain Raw Unit c) (u : N) :
    let a := coord j (fromTape red s v u)
    a.1.1 = coord j s ∧ a.2 = coord j v := by
  revert s v u
  induction j with
  | here => intro s v u; exact ⟨rfl,rfl⟩
  | higher j ih => intro s v u; exact ih s.2 v.2 (red v.1)

theorem tape_cell {c : Nat} (j : Level c) (s : Sibs Node c) (v : Chain Raw Unit c) (u : Node) :
    let p := fromTape merkleNodeOf s v u
    coord j p = ((coord j s, nodeAt p (offset j).castSucc), coord j v) := by
  have cell := tape_projections merkleNodeOf j s v u
  have before := nodeAt_before j (fromTape merkleNodeOf s v u)
  exact Prod.ext (Prod.ext cell.1 before.symm) cell.2

private theorem path_left_of {N : Type} (red : Raw → N) {c : Nat} (j : Level c)
    (s : Sibs N c) (g : Cols N c) (u : N) :
    (coord j (path red s g u)).1.1 = coord j s := by
  revert s g u
  induction j with
  | here => intro s g u; rfl
  | higher j ih => intro s g u; exact ih s.2 g.2 (red (g.1 (s.1,u)))

theorem path_left {c : Nat} (j : Level c) (s : Sibs Node c) (g : Cols Node c) (u : Node) :
    (coord j (path merkleNodeOf s g u)).1.1 = coord j s :=
  path_left_of merkleNodeOf j s g u

abbrev Depth (k : TreeKey) := padJoins k.1.val
abbrev Tape (k : TreeKey) := Col k → Raw
abbrev AttemptK (k : TreeKey) := Attempt Nat Node (Depth k)
abbrev History (k : TreeKey) := Record (AttemptK k)

def sibs {k : TreeKey} (i : PadInputs k.1.val) : Sibs Node (Depth k) :=
  tabulate _ (fun e => i.sibling (offset e))

def columns (k : TreeKey) (h : Hash) : Cols Node (Depth k) :=
  tabulate _ (fun e uv => h (joinZ k (offset e) uv.1 uv.2))

theorem sibs_level (k : TreeKey) (i : PadInputs k.1.val) (j : Col k) :
    coord (level j) (sibs (k := k) i) = i.sibling j := by
  simp only [sibs, coord_tabulate, offset_level]

theorem columns_level (k : TreeKey) (h : Hash) (j : Col k) (uv : Node × Node) :
    coord (level j) (columns k h) uv = h (joinZ k j uv.1 uv.2) := by
  have atLevel := congrFun (coord_tabulate (level j)
    (fun (e : Level (Depth k)) (p : Node × Node) => h (joinZ k (offset e) p.1 p.2))) uv
  exact atLevel.trans (congrArg (fun c : Col k => h (joinZ k c uv.1 uv.2)) (offset_level j))

def start {l : Nat} (i : PadInputs l) (t : Nat) : Node := i.basePath 0 ^^^ BitVec.ofNat 129 t

def hit {l : Nat} (i : PadInputs l) (y : Node) : Bool := y.toNat % padMod l == i.left.toNat % padMod l

def zeroPath {k : TreeKey} (i : PadInputs k.1.val) (raw : Tape k) : Path Node (Depth k) :=
  fromTape merkleNodeOf (sibs (k := k) i) (tabulate _ (fun e => raw (offset e))) (start i 0)

def spine {k : TreeKey} (a : AttemptK k) : PadSpine k.1.val := ⟨a.1, nodeAt a.2⟩

def result {k : TreeKey} (r : History k) : PadResult (PadSpine k.1.val) :=
  match r.winner with
  | none => .exhausted
  | some a => .found (spine (k := k) a)

def row (k : TreeKey) (a : AttemptK k) (j : Col k) : TriedRow :=
  let cell := coord (level j) a.2
  let h := padBase k.1.val + j.val
  ⟨a.1, h, padIndex k.1.val h / 2, cell.1.1, cell.1.2, cell.2⟩

def pack (k : TreeKey) (i : PadInputs k.1.val) (r : History k) : PadRecord k :=
  ⟨i, r.rev.reverse.flatMap (fun a => (List.finRange (Depth k)).map (row k a)), result (k := k) r⟩

theorem row_mem_pack {k : TreeKey} (i : PadInputs k.1.val) (r : History k) (a : AttemptK k)
    (ha : a ∈ r.rev) (j : Col k) : row k a j ∈ (pack k i r).rows :=
  List.mem_flatMap.mpr ⟨a,List.mem_reverse.mpr ha,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

theorem mem_pack {k : TreeKey} {i : PadInputs k.1.val} {r : History k} {u : TriedRow}
    (hm : u ∈ (pack k i r).rows) : ∃ a ∈ r.rev, ∃ j : Col k, row k a j = u := by
  obtain ⟨a,ha,hu⟩ := List.mem_flatMap.mp hm
  obtain ⟨j,_,e⟩ := List.mem_map.mp hu
  exact ⟨a,List.mem_reverse.mp ha,j,e⟩

theorem row_key (k : TreeKey) (a : AttemptK k) (j : Col k) :
    (row k a j).key k = joinZ k j (coord (level j) a.2).1.1 (coord (level j) a.2).1.2 := rfl

-- Apply congruence while the attempt is still abstract. Consumers can then
-- substitute a physical path without comparing its two wire encodings.
section
attribute [local irreducible] joinZ TriedRow.key

theorem row_key_of_inputs (k : TreeKey) (a : AttemptK k) (j : Col k) (s u : Node)
    (addr : (coord (level j) a.2).1 = (s,u)) :
    (row k a j).key k = joinZ k j s u := by
  have key := congrArg (fun uv : Node × Node => joinZ k j uv.1 uv.2) addr
  exact (row_key k a j).trans key
end

def counters : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, t => t :: counters n (t+1)

private theorem counters_succ (n t : Nat) : counters (n+1) t = t :: counters n (t+1) := rfl

private theorem counters_trials : counters PAD_TRIALS 0 = 0 :: counters (PAD_TRIALS-1) 1 :=
  counters_succ (PAD_TRIALS-1) 0

theorem counters_length (n t : Nat) : (counters n t).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [counters,List.length_cons,ih]

theorem mem_counters {n t j : Nat} : j ∈ counters n t ↔ t ≤ j ∧ j < t+n := by
  induction n generalizing t with
  | zero =>
    constructor
    · intro hm
      change j ∈ ([] : List Nat) at hm
      exact (List.not_mem_nil hm).elim
    · rintro ⟨lo, hi⟩
      exact (Nat.not_lt_of_ge lo hi).elim
  | succ n ih => rw [counters_succ,List.mem_cons,ih]; omega

def replayAt (k : TreeKey) (i : PadInputs k.1.val) (g : Cols Node (Depth k))
    (n t : Nat) (old : List (AttemptK k)) : History k :=
  replay merkleNodeOf (sibs (k := k) i) g (start i) (hit i) (counters n t) old

private theorem replayAt_zero (k : TreeKey) (i : PadInputs k.1.val) (g : Cols Node (Depth k))
    (t : Nat) (old : List (AttemptK k)) : replayAt k i g 0 t old = ⟨old,none⟩ :=
  first_nil (passed (T := Nat) (c := Depth k) (hit i)) old

private theorem replayAt_succ (k : TreeKey) (i : PadInputs k.1.val) (g : Cols Node (Depth k))
    (n t : Nat) (old : List (AttemptK k)) (p : Path Node (Depth k))
    (hp : path merkleNodeOf (sibs (k := k) i) g (start i t) = p) :
    replayAt k i g (n+1) t old =
      if hit i (lastWord p) then ⟨(t,p)::old,some (t,p)⟩ else replayAt k i g n (t+1) ((t,p)::old) :=
  replay_cons merkleNodeOf (sibs (k := k) i) g (start i) (hit i) t (counters n (t+1)) old p hp

attribute [local irreducible] counters

def runHistory (k : TreeKey) (i : PadInputs k.1.val) (g : Cols Node (Depth k)) : History k :=
  replayAt k i g PAD_TRIALS 0 []

private theorem replayAt_completes (k : TreeKey) (i : PadInputs k.1.val)
    (g : Cols Node (Depth k)) (n t : Nat) : Completes g (replayAt k i g n t []) :=
  replay_completes merkleNodeOf (sibs (k := k) i) g (start i) (hit i) (counters n t)

theorem runHistory_completes (k : TreeKey) (i : PadInputs k.1.val) (g : Cols Node (Depth k)) :
    Completes g (runHistory k i g) :=
  replayAt_completes k i g PAD_TRIALS 0

private theorem install_singleton_cell {N : Type} [DecidableEq N] (q : N × N)
    (w : Raw) (g : Column N) : install [(q,w)] g q = w := by
  have found : lookup q [(q,w)] = some w := by
    rw [lookup, if_pos (show q = q from rfl)]
  exact congrArg (fun o : Option Raw => o.getD (g q)) found

private theorem path_fill_tape {N : Type} [DecidableEq N] (red : Raw → N)
    (c : Nat) (s : Sibs N c) (v : Chain Raw Unit c) (g : Cols N c) (u : N) :
    path red s (fill [fromTape red s v u] g) u = fromTape red s v u := by
  induction c generalizing u with
  | zero => rfl
  | succ n ih =>
    change (((s.1,u), install [((s.1,u),v.1)] g.1 (s.1,u)),
        path red s.2 (fill [fromTape red s.2 v.2 (red v.1)] g.2)
          (red (install [((s.1,u),v.1)] g.1 (s.1,u)))) =
      (((s.1,u),v.1), fromTape red s.2 v.2 (red v.1))
    rw [install_singleton_cell (s.1,u) v.1 g.1, ih s.2 v.2 g.2 (red v.1)]

/-- The zero path is an ordinary, already revealed row at each separate frame.
Filling the other cells freely must reproduce that same path. -/
theorem path_fill_zero (c : Nat) (s : Sibs Node c) (v : Chain Raw Unit c)
    (g : Cols Node c) (u : Node) :
    path merkleNodeOf s (fill [fromTape merkleNodeOf s v u] g) u = fromTape merkleNodeOf s v u :=
  path_fill_tape merkleNodeOf c s v g u

theorem zeroPath_built (k : TreeKey) (i : PadInputs k.1.val) (raw : Tape k)
    (g : Cols Node (Depth k)) :
    path merkleNodeOf (sibs (k := k) i) (fill [zeroPath (k := k) i raw] g) (start i 0) =
      zeroPath (k := k) i raw :=
  path_fill_zero (Depth k) (sibs (k := k) i) (tabulate (Depth k) (fun e => raw (offset e))) g (start i 0)

private theorem path_determined_of {N : Type} (red : Raw → N) (c : Nat)
    (s : Sibs N c) (g g' : Cols N c) (u : N)
    (ok : ∀ j : Level c, let a := coord j (path red s g u); a.2 = coord j g' a.1) :
    path red s g' u = path red s g u := by
  induction c generalizing u with
  | zero => rfl
  | succ n ih =>
    have he : g.1 (s.1,u) = g'.1 (s.1,u) := ok .here
    have tail := ih s.2 g.2 g'.2 (red (g.1 (s.1,u))) (fun j => ok (.higher j))
    change (((s.1,u),g'.1 (s.1,u)), path red s.2 g'.2 (red (g'.1 (s.1,u)))) =
      (((s.1,u),g.1 (s.1,u)), path red s.2 g.2 (red (g.1 (s.1,u))))
    rw [← he, tail]

/-- If two tables agree on the actual cells of this path, it replays,
including any repetitions of earlier queries. -/
theorem path_determined (c : Nat) (s : Sibs Node c) (g g' : Cols Node c) (u : Node)
    (ok : ∀ j : Level c, let a := coord j (path merkleNodeOf s g u); a.2 = coord j g' a.1) :
    path merkleNodeOf s g' u = path merkleNodeOf s g u :=
  path_determined_of merkleNodeOf c s g g' u ok

theorem old_mem {A : Type} (ok : A → Bool) (ts old : List A) {a : A} (ha : a ∈ old) :
    a ∈ (stopAtHit ok ts old).rev := by
  induction ts generalizing old with
  | nil => rwa [first_nil]
  | cons t ts ih =>
    by_cases ht : ok t = true
    · rw [first_yes _ _ _ _ ht]; exact List.mem_cons_of_mem _ ha
    · rw [first_no _ _ _ _ ht]; exact ih _ (List.mem_cons_of_mem _ ha)

private theorem mem_replayAt_first (k : TreeKey) (i : PadInputs k.1.val) (g : Cols Node (Depth k))
    (n t : Nat) (old : List (AttemptK k)) {p : Path Node (Depth k)}
    (hp : path merkleNodeOf (sibs (k := k) i) g (start i t) = p) :
    (t,p) ∈ (replayAt k i g (n+1) t old).rev := by
  rw [replayAt_succ k i g n t old p hp]
  split
  · exact List.mem_cons_self
  · exact old_mem (passed (T := Nat) (c := Depth k) (hit i))
      ((counters n (t+1)).map (attempt merkleNodeOf (sibs (k := k) i) g (start i)))
      ((t,p)::old) List.mem_cons_self

/-- Trial zero stays in the history on both a hit and a miss. -/
theorem mem_runHistory_zero (k : TreeKey) (i : PadInputs k.1.val) (g : Cols Node (Depth k))
    {p : Path Node (Depth k)} (hp : path merkleNodeOf (sibs (k := k) i) g (start i 0) = p) :
    (0,p) ∈ (runHistory k i g).rev :=
  mem_replayAt_first k i g (PAD_TRIALS-1) 0 [] hp

theorem replay_determined {c : Nat} (s : Sibs Node c) (g g' : Cols Node c)
    (u : Nat → Node) (ok : Node → Bool) (ts : List Nat) (old : List (Attempt Nat Node c))
    (hc : Completes g' (replay merkleNodeOf s g u ok ts old)) :
    replay merkleNodeOf s g' u ok ts old = replay merkleNodeOf s g u ok ts old := by
  induction ts generalizing old with
  | nil => simp only [replay, List.map_nil, first_nil]
  | cons t ts ih =>
    let p := path merkleNodeOf s g (u t)
    have step := replay_cons merkleNodeOf s g u ok t ts old p rfl
    have mem : (t,p) ∈ (replay merkleNodeOf s g u ok (t::ts) old).rev := by
      rw [step]
      split
      · exact List.mem_cons_self
      · exact old_mem _ _ _ List.mem_cons_self
    have hp := path_determined c s g g' (u t) (hc (t,p) mem)
    rw [replay_cons merkleNodeOf s g' u ok t ts old p hp,step]
    rw [step] at hc
    by_cases h : ok (lastWord p) = true
    · simp only [if_pos h]
    · simp only [if_neg h] at hc ⊢
      exact ih _ hc

noncomputable def kernel (k : TreeKey) (i : PadInputs k.1.val) (raw : Tape k) : ProbComp (History k) :=
  afterZero merkleNodeOf (sibs (k := k) i) (start i) (hit i) 0 (zeroPath (k := k) i raw)
    (counters (PAD_TRIALS-1) 1)

private theorem replayAfterZero_replayAt (k : TreeKey) (i : PadInputs k.1.val)
    (g : Cols Node (Depth k)) (z : Path Node (Depth k))
    (built : path merkleNodeOf (sibs (k := k) i) g (start i 0) = z)
    (n : Nat) (ts : List Nat) (ticks : 0 :: ts = counters n 0) :
    replayAfterZero merkleNodeOf (sibs (k := k) i) g (start i) (hit i) 0 z ts =
      replayAt k i g n 0 [] := by
  have step := replayAfterZero_eq merkleNodeOf (sibs (k := k) i) g (start i) (hit i)
    0 z ts built
  exact step.trans (congrArg (fun us => replay merkleNodeOf (sibs (k := k) i) g
    (start i) (hit i) us []) ticks)

private theorem replayAfterZero_runHistory (k : TreeKey) (i : PadInputs k.1.val)
    (g : Cols Node (Depth k)) (z : Path Node (Depth k))
    (built : path merkleNodeOf (sibs (k := k) i) g (start i 0) = z) :
    replayAfterZero merkleNodeOf (sibs (k := k) i) g (start i) (hit i) 0 z
      (counters (PAD_TRIALS-1) 1) = runHistory k i g :=
  replayAfterZero_replayAt k i g z built PAD_TRIALS (counters (PAD_TRIALS-1) 1) counters_trials.symm

/-- This continuation law retains the history, including the zero row, all
misses and the outcome. The completed columns are never fields of a record. -/
theorem kernel_joint {A : Type} (k : TreeKey) (i : PadInputs k.1.val) (raw : Tape k)
    (K : History k → Cols Node (Depth k) → ProbComp A) :
    𝒮[kernel k i raw >>= fun r => tables Node (Depth k) >>= fun g =>
        K r (fill (r.rev.map Prod.snd) g)] =
    𝒮[tables Node (Depth k) >>= fun g =>
        let g' := fill [zeroPath (k := k) i raw] g
        K (runHistory k i g') g'] := by
  refine (afterZero_joint merkleNodeOf (sibs (k := k) i) (start i) (hit i) 0
    (zeroPath (k := k) i raw) (counters (PAD_TRIALS-1) 1) K).trans ?_
  apply evalSPMF_bind_congr' (tables Node (Depth k))
  intro g
  have hist := replayAfterZero_runHistory k i (fill [zeroPath (k := k) i raw] g)
    (zeroPath (k := k) i raw) (zeroPath_built k i raw g)
  exact congrArg (fun r : History k => 𝒮[K r (fill [zeroPath (k := k) i raw] g)]) hist

end PadRows

attribute [local irreducible] PadRows.counters

def initialRowStream (k : TreeKey) (i : PadInputs k.1.val) (raw : PadRows.Tape k) : List TriedRow :=
  (List.finRange (padJoins k.1.val)).map (PadRows.row k (0, PadRows.zeroPath (k := k) i raw))

def initialTape (v : CircuitVals) (k : TreeKey) : PadRows.Tape k := fun j => v.av (colSite k j)

def initialReplay (v : CircuitVals) (k : TreeKey) : Query → Option (BitVec 256) :=
  replayRows k (initialRowStream k (inputsOfVals v k) (initialTape v k))

/-- The independent ordinary words with which to seed sampleRecord. The
corresponding address/answer stream is initialRowStream k i (initialRows i v). -/
def initialRows {k : TreeKey} (_i : PadInputs k.1.val) (v : CircuitVals) : PadRows.Tape k :=
  initialTape v k

noncomputable def sampleRecord {k : TreeKey} (i : PadInputs k.1.val) (initial : PadRows.Tape k) :
    ProbComp (PadRecord k) := PadRows.pack k i <$> PadRows.kernel k i initial

/-- A semantic certificate, not a condition on future RO cells. There is a
single deterministic completion for all trials at this physical tree. -/
structure ValidRecord {k : TreeKey} (i : PadInputs k.1.val) (initial : PadRows.Tape k)
    (r : PadRecord k) : Prop where
  source : ∃ g : PadTable.Cols Node (padJoins k.1.val),
    PadTable.path merkleNodeOf (PadRows.sibs (k := k) i) g (PadRows.start i 0) =
      PadRows.zeroPath (k := k) i initial ∧
    r = PadRows.pack k i (PadRows.runHistory k i g)

theorem validRecord_of_support {k : TreeKey} {i : PadInputs k.1.val} {initial : PadRows.Tape k}
    {r : PadRecord k} (hr : r ∈ support (sampleRecord (k := k) i initial)) : ValidRecord i initial r := by
  classical
  rw [sampleRecord,support_map] at hr
  obtain ⟨a,ha,rfl⟩ := hr
  let K := fun (x : PadRows.History k) (_ : PadTable.Cols Node (padJoins k.1.val)) =>
    (pure x : ProbComp (PadRows.History k))
  have hl := PadRows.kernel_joint k i initial K
  have forget : 𝒮[PadRows.kernel k i initial >>= fun x =>
      PadTable.tables Node (padJoins k.1.val) >>= fun g =>
      K x (PadTable.fill (x.rev.map Prod.snd) g)] = 𝒮[PadRows.kernel k i initial] := by
    conv_rhs => rw [← bind_pure (PadRows.kernel k i initial)]
    apply evalSPMF_bind_congr' _; intro x
    exact evalSPMF_bind_const_of_probFailure_zero _ (by simp) _
  rw [forget] at hl
  let eager := PadTable.tables Node (padJoins k.1.val) >>= fun g =>
    pure (PadRows.runHistory k i (PadTable.fill [PadRows.zeroPath (k := k) i initial] g))
  have eq : Pr[= a | PadRows.kernel k i initial] = Pr[= a | eager] := by
    rw [← probOutput_evalSPMF,show 𝒮[PadRows.kernel k i initial] = 𝒮[eager] from hl,
      probOutput_evalSPMF]
  have hm : a ∈ support eager := by
    by_contra hn
    exact ((probOutput_eq_zero_iff _ _).mp (eq.trans (probOutput_eq_zero_of_not_mem_support hn))) ha
  obtain ⟨g,_,he⟩ := (mem_support_bind_iff _ _ _).mp hm
  rw [support_pure,Set.mem_singleton_iff] at he
  exact ⟨⟨PadTable.fill [PadRows.zeroPath (k := k) i initial] g, PadRows.zeroPath_built k i initial g,
    congrArg (PadRows.pack k i) he⟩⟩

def ordinaryRecord (v : CircuitVals) (k : TreeKey) : PadRecord k :=
  let i := inputsOfVals v k
  ⟨i,[],.found ⟨0,i.basePath⟩⟩

def ValidForest (v : CircuitVals) (f : ForestZ) : Prop :=
  ∀ k, (searched k → ValidRecord (inputsOfVals v k) (initialTape v k) (f k)) ∧
    (¬ searched k → f k = ordinaryRecord v k)

/-- The single-key condition of ValidForest, at the supplied site words. -/
def validBlockZ (k : TreeKey) (a : Site → BitVec 256) (r : PadRecord k) : Prop :=
  let v : CircuitVals := ⟨fun _ => 0, a⟩
  (searched k → ValidRecord (inputsOfVals v k) (initialTape v k) r) ∧
    (¬ searched k → r = ordinaryRecord v k)

open PadRows

def trial {k : TreeKey} (i : PadInputs k.1.val) (h : Hash) (t : Nat) : PadSpine k.1.val :=
  spine (k := k) (t, PadTable.path merkleNodeOf (sibs (k := k) i) (columns k h) (start i t))

abbrev incoming {k : TreeKey} (i : PadInputs k.1.val) (h : Hash) (t : Nat) :=
  (trial (k := k) i h t).path

theorem incoming_zero (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) :
    incoming (k := k) i h t 0 = start i t := nodeAt_start .. 

private theorem path_cells (k : TreeKey) (i : PadInputs k.1.val) (g : PadTable.Cols Node (Depth k))
    (t : Nat) (j : Col k) :
    let p := PadTable.path merkleNodeOf (sibs (k := k) i) g (start i t)
    (PadTable.coord (level j) p).1 = (i.sibling j,nodeAt p j.castSucc) ∧
      merkleNodeOf (PadTable.coord (level j) p).2 = nodeAt p j.succ := by
  let p := PadTable.path merkleNodeOf (sibs (k := k) i) g (start i t)
  have left := (path_left (level j) (sibs (k := k) i) g (start i t)).trans (sibs_level k i j)
  have before := nodeAt_before (level j) p
  have after := nodeAt_after (level j) (sibs (k := k) i) g (start i t)
  rw [offset_level] at before after
  exact ⟨Prod.ext left before.symm,after.symm⟩

theorem incoming_succ (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) (j : Col k) :
    incoming (k := k) i h t j.succ =
      merkleNodeOf (h (joinZ k j (i.sibling j) (incoming (k := k) i h t j.castSucc))) := by
  let p := PadTable.path merkleNodeOf (sibs (k := k) i) (columns k h) (start i t)
  obtain ⟨addr,out⟩ := path_cells k i (columns k h) t j
  have ans : (PadTable.coord (level j) p).2 =
      PadTable.coord (level j) (columns k h) (PadTable.coord (level j) p).1 :=
    PadTable.path_answer merkleNodeOf (level j) (sibs (k := k) i) (columns k h) (start i t)
  have key := congrArg (PadTable.coord (level j) (columns k h)) addr
  have raw := (ans.trans key).trans (columns_level k h j (i.sibling j,nodeAt p j.castSucc))
  exact out.symm.trans (congrArg merkleNodeOf raw)

/-- This lemma is proved at a variable prefix height before the full scan is
mentioned. In particular the kernel need not compare two evaluated searches. -/
theorem eval_prefix (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat)
    (n : Nat) (hn : n ≤ padJoins k.1.val) :
    evalWithAnswerFn h (padPrefixM k.1.val k.2.val i t n hn) =
      fun j => incoming (k := k) i h t ⟨j.val,by have := j.isLt; omega⟩ := by
  induction n with
  | zero =>
    rw [padPrefixM,evalWithAnswerFn_pure]
    funext j
    have hj : j = 0 := by
      apply Fin.ext
      have hjlt : j.val < 1 := j.isLt
      change j.val = 0
      omega
    subst j; exact (incoming_zero ..).symm
  | succ n ih =>
    rw [padPrefixM,evalWithAnswerFn_bind,ih (by omega),evalWithAnswerFn_bind,
      evalWithAnswerFn_hQuery,evalWithAnswerFn_pure]
    funext j
    dsimp only
    split_ifs with hj
    · rfl
    · have he : j.val = n+1 := by have := j.isLt; omega
      have hh : (⟨j.val,by have := j.isLt; omega⟩ : Fin (padJoins k.1.val+1)) =
          (⟨n,hn⟩ : Col k).succ := Fin.ext he
      rw [hh]
      exact (incoming_succ k i h t ⟨n,hn⟩).symm

abbrev scanM {k : TreeKey} (i : PadInputs k.1.val) (n t : Nat) :=
  padNonzeroM k.1.val k.2.val i n t

abbrev nonzeroScan {k : TreeKey} (i : PadInputs k.1.val) (n t : Nat) :=
  scanM (k := k) i n t

theorem scan_zero (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) :
    evalWithAnswerFn h (scanM (k := k) i 0 t) = .exhausted := by
  rw [scanM,padNonzeroM_zero_eq,evalWithAnswerFn_pure]

private theorem eval_branch {A : Type} (h : Hash) (b : Bool) (p q : OracleComp HashSpec A) :
    evalWithAnswerFn h (if b then p else q) = if b then evalWithAnswerFn h p else evalWithAnswerFn h q := by
  cases b <;> rfl

private theorem trace_branch {A : Type} (h : Hash) (b : Bool) (p q : OracleComp HashSpec A) :
    queryTrace h (if b then p else q) = if b then queryTrace h p else queryTrace h q := by
  cases b <;> rfl

theorem scan_step (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (n t : Nat) :
    evalWithAnswerFn h (scanM (k := k) i (n+1) t) =
      if padAgrees _ i (incoming (k := k) i h t) then .found (trial (k := k) i h t)
      else evalWithAnswerFn h (scanM (k := k) i n (t+1)) := by
  change evalWithAnswerFn h (padNonzeroM _ _ _ (n+1) t) = _
  rw [padNonzeroM_succ_eq,evalWithAnswerFn_bind,eval_prefix]
  change evalWithAnswerFn h (if padAgrees _ i (incoming (k := k) i h t) then
    pure (.found (trial (k := k) i h t)) else scanM (k := k) i n (t+1)) = _
  rw [eval_branch,evalWithAnswerFn_pure]

attribute [local irreducible] padNonzeroM padPrefixM searchPadM

theorem scan_found (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) {n t : Nat}
    {w : PadSpine k.1.val} (hw : evalWithAnswerFn h (scanM (k := k) i n t) = .found w) :
    t ≤ w.tweak ∧ w.tweak < t+n ∧ w = trial (k := k) i h w.tweak ∧ padAgrees _ i w.path = true ∧
    ∀ j, t ≤ j → j < w.tweak → padAgrees _ i (incoming (k := k) i h j) ≠ true := by
  induction n generalizing t with
  | zero => rw [scan_zero] at hw; cases hw
  | succ n ih =>
    rw [scan_step] at hw
    split_ifs at hw with yes
    · injection hw with eq; subst w
      exact ⟨le_rfl,by change t < t+(n+1); omega,rfl,yes,fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩
    · obtain ⟨lo,hi,eq,hit',miss⟩ := ih (t := t+1) hw
      refine ⟨by omega,by omega,eq,hit',?_⟩
      intro j hj hj'
      by_cases he : j = t
      · subst j; exact yes
      · exact miss j (by omega) hj'

theorem scan_exhausted (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (n t : Nat) :
    evalWithAnswerFn h (scanM (k := k) i n t) = .exhausted ↔
      ∀ j, t ≤ j → j < t+n → padAgrees _ i (incoming (k := k) i h j) ≠ true := by
  induction n generalizing t with
  | zero =>
    rw [scan_zero]
    constructor
    · intro _ j lo hi
      exact (Nat.not_lt_of_ge lo hi).elim
    · intro _
      rfl
  | succ n ih =>
    rw [scan_step]
    split_ifs with yes
    · constructor
      · intro he
        cases he
      · intro misses
        have inRange : t < t + (n+1) := by omega
        exact (misses t le_rfl inRange yes).elim
    · rw [ih]
      constructor
      · intro all j lo hi
        by_cases he : j = t
        · subst j; exact yes
        · exact all j (by omega) (by omega)
      · intro all j lo hi; exact all j (by omega) (by omega)

/-- At every cut, an earlier miss is separated from the first winner. This
includes the pad operand at cut zero; it is not a birthday bound. -/
theorem miss_ne_winner (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) {n t : Nat}
    {w : PadSpine k.1.val} (hw : evalWithAnswerFn h (scanM (k := k) i n 0) = .found w)
    (ht : t < w.tweak) (j : Fin (padJoins k.1.val+1)) :
    incoming (k := k) i h t j ≠ incoming (k := k) i h w.tweak j := by
  obtain ⟨_,_,eq,win,miss⟩ := scan_found k i h hw
  have ht0 := miss t (Nat.zero_le _) ht
  let s := sibs (k := k) i
  let g := columns k h
  have W : hit i (PadTable.lastWord (PadTable.path merkleNodeOf s g (start i w.tweak))) = true := by
    have wp := congrArg PadSpine.path eq
    rw [wp] at win
    simpa only [padAgrees,trial,spine,nodeAt_last,hit,s,g] using win
  have M : hit i (PadTable.lastWord (PadTable.path merkleNodeOf s g (start i t))) ≠ true := by
    simpa only [padAgrees,incoming,trial,spine,nodeAt_last,hit,s,g] using ht0
  refine Fin.cases ?_ (fun c => ?_) j
  · rw [incoming_zero,incoming_zero]
    exact PadTable.miss_start_ne merkleNodeOf s g (hit i) _ _ M W
  · have e := PadTable.miss_not_binding merkleNodeOf (level c) s g (hit i) _ _ M W
    have e₁ := nodeAt_after (level c) s g (start i t)
    have e₂ := nodeAt_after (level c) s g (start i w.tweak)
    rw [offset_level] at e₁ e₂
    exact fun he => e (e₁.symm.trans (he.trans e₂))

abbrev miss_not_binding := miss_ne_winner

theorem scan_replayAt (k : TreeKey) (i : PadInputs k.1.val) (h : Hash)
    (n t : Nat) (old : List (AttemptK k)) :
    evalWithAnswerFn h (scanM (k := k) i n t) = result (k := k) (replayAt k i (columns k h) n t old) := by
  induction n generalizing t old with
  | zero => simp only [scan_zero, replayAt_zero, result]
  | succ n ih =>
    rw [scan_step]
    let p := PadTable.path merkleNodeOf (sibs (k := k) i) (columns k h) (start i t)
    have he : padAgrees k.1.val i (incoming (k := k) i h t) = hit i (PadTable.lastWord p) := by
      unfold padAgrees hit; rw [show incoming (k := k) i h t (Fin.last _) = _ from nodeAt_last _ p]
    rw [he]
    rw [replayAt_succ k i (columns k h) n t old p rfl]
    split_ifs <;> first | exact ih _ _ | exact Eq.refl _

/-- All five (respectively three) baseline labels agree with the zero path
from the independent *ordinary* words of the physical circuit. -/
theorem zeroPath_inputs (v : CircuitVals) (k : TreeKey) :
    nodeAt (zeroPath (k := k) (inputsOfVals v k) (initialTape v k)) = (inputsOfVals v k).basePath := by
  funext j
  refine Fin.cases ?_ (fun u => ?_) j
  · rw [zeroPath,nodeAt_tape_start]; simp [start]
  · have he := nodeAt_tape_after (level u) (sibs (k := k) (inputsOfVals v k))
      (PadTable.tabulate _ (fun e => initialTape v k (offset e))) (start (inputsOfVals v k) 0)
    rw [offset_level,PadTable.coord_tabulate,offset_level] at he
    rw [basePath_succ]; exact he

def CompletesRecord {k : TreeKey} (r : PadRecord k) (h : Hash) : Prop :=
  ∀ a ∈ r.rows, h (a.key k) = a.raw

theorem completes_pack_iff (k : TreeKey) (i : PadInputs k.1.val) (a : History k) (h : Hash) :
    CompletesRecord (pack k i a) h ↔ PadTable.Completes (columns k h) a := by
  constructor
  · intro hc u hu e
    have he := hc _ (row_mem_pack i a u hu (offset e))
    rw [row_key] at he
    have col := columns_level k h (offset e) (PadTable.coord (level (offset e)) u.2).1
    simpa only [row, level_offset] using he.symm.trans col.symm
  · intro hc u hu
    obtain ⟨a,ha,j,rfl⟩ := mem_pack hu
    have he := hc a ha (level j)
    exact (he.trans (columns_level k h j (PadTable.coord (level j) a.2).1)).symm

private theorem winner_witness (k : TreeKey) (i : PadInputs k.1.val)
    (g : PadTable.Cols Node (Depth k)) {w : PadSpine k.1.val}
    (win : result (k := k) (runHistory k i g) = .found w) :
    ∃ t : Nat, let p := PadTable.path merkleNodeOf (sibs (k := k) i) g (start i t)
      (runHistory k i g).winner = some (t,p) ∧ (t,p) ∈ (runHistory k i g).rev ∧ nodeAt p = w.path := by
  let as := (counters PAD_TRIALS 0).map (PadTable.attempt merkleNodeOf (sibs (k := k) i) g (start i))
  let ok := PadTable.passed (c := Depth k) (T := Nat) (hit i)
  obtain ⟨a,he⟩ : ∃ a, (runHistory k i g).winner = some a := by
    cases ha : (runHistory k i g).winner with
    | none => rw [result,ha] at win; cases win
    | some a => exact ⟨a,rfl⟩
  rw [result,he] at win
  have wpath := congrArg PadSpine.path (PadResult.found.inj win)
  change (PadTable.stopAtHit ok as []).winner = some a at he
  obtain ⟨t,_,et⟩ := List.mem_map.mp (PadTable.found_source ok as [] he).1
  have spec := PadTable.first_spec ok as []
  rw [he] at spec
  obtain ⟨pre,post,_,chron,_,_⟩ := spec
  have mem : a ∈ (PadTable.stopAtHit ok as []).rev := by
    apply List.mem_reverse.mp
    rw [chron]
    exact List.mem_append_right _ (List.mem_append_right pre List.mem_cons_self)
  subst a
  exact ⟨t,he,mem,wpath⟩

theorem ValidRecord.winner_row {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) {w : PadSpine k.1.val} (win : r.outcome = .found w) (j : Col k) :
    ∃ a ∈ r.rows, a.key k = joinZ k j (i.sibling j) (w.path j.castSucc) ∧
      merkleNodeOf a.raw = w.path j.succ := by
  obtain ⟨g,_,er⟩ := hv.source
  rw [er] at win ⊢
  obtain ⟨t,_,ha,hp⟩ := winner_witness k i g win
  let p := PadTable.path merkleNodeOf (sibs (k := k) i) g (start i t)
  obtain ⟨atJ,out⟩ := path_cells k i g t j
  refine ⟨row k (t,p) j,row_mem_pack i _ _ ha j,?_,?_⟩
  · rw [row_key,atJ,hp]
  · exact out.trans (congrFun hp j.succ)

/-- The physical form needed before applying the disclosure rule. Equality
of the reduced raw at this join pins the complete ordered input, even for a
trial-zero key or after several repeated misses. -/
theorem ValidRecord.binding_row {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) {w : PadSpine k.1.val} (win : r.outcome = .found w)
    {a : TriedRow} (mem : a ∈ r.rows) (j : Col k) (height : a.childHeight = padBase k.1.val+j.val)
    (matchRaw : merkleNodeOf a.raw = w.path j.succ) :
    a.key k = joinZ k j (i.sibling j) (w.path j.castSucc) := by
  obtain ⟨g,_,er⟩ := hv.source
  rw [er] at win mem
  obtain ⟨t,hw,_,hp⟩ := winner_witness k i g win
  obtain ⟨u,hu,j',rfl⟩ := mem_pack mem
  change padBase k.1.val+j'.val = padBase k.1.val+j.val at height
  have e : j' = j := Fin.ext (Nat.add_left_cancel height)
  subst j'
  obtain ⟨addr,out⟩ := path_cells k i g t j
  have key := PadTable.binding_cached_query merkleNodeOf (level j) (sibs (k := k) i) g
    (start i) (hit i) (counters PAD_TRIALS 0) hw hu (matchRaw.trans ((congrFun hp j.succ).symm.trans out.symm))
  rw [row_key,key,addr,hp]

theorem ValidRecord.determined {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) (h : Hash) (hc : CompletesRecord r h) :
    r = pack k i (runHistory k i (columns k h)) ∧
    PadTable.path merkleNodeOf (sibs (k := k) i) (columns k h) (start i 0) = zeroPath (k := k) i raw := by
  obtain ⟨g,hz,eq⟩ := hv.source
  rw [eq] at hc ⊢
  have hg := (completes_pack_iff ..).mp hc
  have det := replay_determined (sibs (k := k) i) g (columns k h) (start i) (hit i) (counters PAD_TRIALS 0) [] hg
  refine ⟨congrArg (pack k i) det.symm,?_⟩
  have mem := mem_runHistory_zero k i g hz
  exact (path_determined _ _ g (columns k h) _ (by rw [hz]; exact hg _ mem)).trans hz

theorem ValidRecord.inputs_eq {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) : r.inputs = i := by
  obtain ⟨g,_,eq⟩ := hv.source
  exact congrArg PadRecord.inputs eq

theorem ValidRecord.replay {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) (h : Hash) (hc : CompletesRecord r h) :
    evalWithAnswerFn h (scanM (k := k) i PAD_TRIALS 0) = r.outcome := by
  have eq := (hv.determined h hc).1
  exact (scan_replayAt k i h PAD_TRIALS 0 []).trans (congrArg PadRecord.outcome eq).symm

theorem ValidRecord.miss_not_binding {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) (h : Hash) (hc : CompletesRecord r h)
    {w : PadSpine k.1.val} (hw : r.outcome = .found w) {t : Nat} (ht : t < w.tweak)
    (j : Fin (Depth k+1)) : incoming (k := k) i h t j ≠ incoming (k := k) i h w.tweak j :=
  miss_ne_winner k i h ((hv.replay h hc).trans hw) ht j

theorem searchPadM_zero_branch (k : TreeKey) (i : PadInputs k.1.val) :
    searchPadM k.1.val k.2.val i =
      if padAgrees _ i i.basePath then pure (.found ⟨0,i.basePath⟩)
      else scanM (k := k) i (PAD_TRIALS-1) 1 := searchPadM_eq k.1.val k.2.val i

theorem ValidRecord.search {k : TreeKey} {v : CircuitVals} {r : PadRecord k}
    (hv : ValidRecord (inputsOfVals v k) (initialTape v k) r) (h : Hash) (hc : CompletesRecord r h) :
    evalWithAnswerFn h (searchPadM k.1.val k.2.val (inputsOfVals v k)) = r.outcome := by
  let i := inputsOfVals v k
  have eq := (hv.determined h hc).2
  have z : incoming (k := k) i h 0 = i.basePath :=
    (congrArg (nodeAt (c := padJoins k.1.val)) eq).trans (zeroPath_inputs v k)
  have sp : trial (k := k) i h 0 = ⟨0,i.basePath⟩ := congrArg (PadSpine.mk 0) z
  have rep := hv.replay h hc
  change evalWithAnswerFn h (scanM (k := k) i ((PAD_TRIALS-1)+1) 0) = r.outcome at rep
  rw [scan_step,z,sp] at rep
  rw [searchPadM_zero_branch]
  by_cases e : padAgrees _ i i.basePath = true
  · rw [if_pos e,evalWithAnswerFn_pure]; rwa [if_pos e] at rep
  · rw [if_neg e]; rwa [if_neg e] at rep

private def trialKey (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) (j : Col k) : Query :=
  joinZ k j (i.sibling j) (incoming (k := k) i h t j.castSucc)

section
attribute [local irreducible] joinZ TriedRow.key

private theorem trialRow_key (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) (j : Col k) :
    let p := PadTable.path merkleNodeOf (sibs (k := k) i) (columns k h) (start i t)
    (row k (t,p) j).key k = trialKey k i h t j := by
  unfold trialKey
  exact row_key_of_inputs k (t, PadTable.path merkleNodeOf (sibs (k := k) i) (columns k h) (start i t))
    j (i.sibling j) (incoming (k := k) i h t j.castSucc) (path_cells k i (columns k h) t j).1
end

private theorem mem_trace_prefix (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) (q : Query)
    (n : Nat) (hn : n ≤ Depth k) :
    q ∈ queryTrace h (padPrefixM k.1.val k.2.val i t n hn) ↔
      ∃ j : Col k, j.val < n ∧ q = trialKey k i h t j := by
  induction n with
  | zero => rw [padPrefixM,queryTrace_pure]; simp only [List.not_mem_nil,Nat.not_lt_zero,
      false_and,exists_false]
  | succ n ih =>
    rw [padPrefixM,queryTrace_bind,eval_prefix,queryTrace_bind,queryTrace_hQuery,queryTrace_pure,
      List.append_nil,List.mem_append,ih,List.mem_singleton]
    let j : Col k := ⟨n,hn⟩
    change ((∃ a : Col k, a.val < n ∧ q = trialKey k i h t a) ∨ q = trialKey k i h t j) ↔ _
    constructor
    · rintro (⟨a,ha,eq⟩ | eq)
      · exact ⟨a,Nat.lt_succ_of_lt ha,eq⟩
      · exact ⟨j,Nat.lt_succ_self _,eq⟩
    · rintro ⟨a,ha,eq⟩
      by_cases small : a.val < n
      · exact Or.inl ⟨a,small,eq⟩
      · have e : a = j := Fin.ext (by change a.val = n; omega)
        subst a; exact Or.inr eq

private theorem trace_scan_zero (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) :
    queryTrace h (scanM (k := k) i 0 t) = [] := by
  rw [scanM,padNonzeroM_zero_eq,queryTrace_pure]

private theorem trace_scan_step (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (n t : Nat) :
    queryTrace h (scanM (k := k) i (n+1) t) =
      queryTrace h (padPrefixM k.1.val k.2.val i t (Depth k) le_rfl) ++
        (if padAgrees _ i (incoming (k := k) i h t) then [] else
          queryTrace h (scanM (k := k) i n (t+1))) := by
  change queryTrace h (padNonzeroM _ _ _ (n+1) t) = _
  rw [padNonzeroM_succ_eq,queryTrace_bind,eval_prefix]
  rw [trace_branch,queryTrace_pure]

private def hasKey (k : TreeKey) (as : List (AttemptK k)) (q : Query) : Prop :=
  ∃ a ∈ as, ∃ j : Col k, q = (row k a j).key k

private theorem hasKey_cons (k : TreeKey) (a : AttemptK k) (as : List (AttemptK k)) (q : Query) :
    hasKey k (a::as) q ↔ (∃ j : Col k, q = (row k a j).key k) ∨ hasKey k as q := by
  constructor
  · rintro ⟨b,hb,j,eq⟩
    rcases List.mem_cons.mp hb with e | e
    · subst b; exact Or.inl ⟨j,eq⟩
    · exact Or.inr ⟨b,e,j,eq⟩
  · rintro (⟨j,eq⟩ | ⟨b,hb,j,eq⟩)
    · exact ⟨a,List.mem_cons_self,j,eq⟩
    · exact ⟨b,List.mem_cons_of_mem _ hb,j,eq⟩

private theorem hasKey_replay (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (q : Query)
    (n t : Nat) (old : List (AttemptK k)) :
    hasKey k (replayAt k i (columns k h) n t old).rev q ↔
      q ∈ queryTrace h (scanM (k := k) i n t) ∨ hasKey k old q := by
  induction n generalizing t old with
  | zero => simp only [trace_scan_zero, replayAt_zero, List.not_mem_nil, false_or]
  | succ n ih =>
    let p := PadTable.path merkleNodeOf (sibs (k := k) i) (columns k h) (start i t)
    have test : padAgrees k.1.val i (incoming (k := k) i h t) = hit i (PadTable.lastWord p) := by
      unfold padAgrees hit; rw [show incoming (k := k) i h t (Fin.last _) = _ from nodeAt_last _ p]
    have tick : q ∈ queryTrace h (padPrefixM k.1.val k.2.val i t (Depth k) le_rfl) ↔
        ∃ j : Col k, q = (row k (t,p) j).key k := by
      rw [mem_trace_prefix]
      constructor
      · rintro ⟨j,_,eq⟩; exact ⟨j,eq.trans (trialRow_key k i h t j).symm⟩
      · rintro ⟨j,eq⟩; exact ⟨j,j.isLt,eq.trans (trialRow_key k i h t j)⟩
    rw [trace_scan_step,test,List.mem_append,tick]
    rw [replayAt_succ k i (columns k h) n t old p rfl]
    by_cases yes : hit i (PadTable.lastWord p) = true
    · rw [if_pos yes,if_pos yes]; simp only [hasKey_cons,List.not_mem_nil,or_false]
    · rw [if_neg yes,if_neg yes]
      change hasKey k (replayAt k i (columns k h) n (t+1) ((t,p)::old)).rev q ↔ _
      rw [ih,hasKey_cons]; tauto

/-- Membership in the record is exactly execution, for every completing H.
This two-way statement includes initial queries and cache hits. -/
theorem ValidRecord.trace_iff {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) (h : Hash) (hc : CompletesRecord r h) (q : Query) :
    q ∈ queryTrace h (scanM (k := k) i PAD_TRIALS 0) ↔ ∃ a ∈ r.rows, q = a.key k := by
  have det := (hv.determined h hc).1
  have eq := hasKey_replay k i h q PAD_TRIALS 0 []
  have empty : ¬ hasKey k [] q := by rintro ⟨a,ha,_⟩; cases ha
  rw [or_iff_left empty] at eq
  constructor
  · intro ht
    obtain ⟨a,ha,j,he⟩ := eq.mpr ht
    rw [det]; exact ⟨row k a j,row_mem_pack i _ a ha j,he⟩
  · rintro ⟨u,hu,he⟩
    rw [det] at hu
    obtain ⟨a,ha,j,rfl⟩ := mem_pack hu
    exact eq.mp ⟨a,ha,j,he⟩

/-- The real program does not re-query trial zero. Its complete trace is the
suffix after those ordinary keys, including repeats in the nonzero suffix. -/
theorem ValidRecord.trace_search {k : TreeKey} {v : CircuitVals} {r : PadRecord k}
    (hv : ValidRecord (inputsOfVals v k) (initialTape v k) r) (h : Hash) (hc : CompletesRecord r h) :
    let i := inputsOfVals v k
    queryTrace h (scanM (k := k) i PAD_TRIALS 0) =
      queryTrace h (padPrefixM k.1.val k.2.val i 0 (Depth k) le_rfl) ++
        queryTrace h (searchPadM k.1.val k.2.val i) := by
  let i := inputsOfVals v k
  have z : incoming (k := k) i h 0 = i.basePath :=
    (congrArg (nodeAt (c := Depth k)) (hv.determined h hc).2).trans (zeroPath_inputs v k)
  have eq := trace_scan_step k i h (PAD_TRIALS-1) 0
  change queryTrace h (scanM (k := k) i ((PAD_TRIALS-1)+1) 0) = _
  rw [eq,z,searchPadM_zero_branch]
  rw [trace_branch,queryTrace_pure]

theorem replayRows_source {k : TreeKey} {rows : List TriedRow} {q : Query} {a : BitVec 256}
    (mem : replayRows k rows q = some a) : ∃ u ∈ rows, q = u.key k ∧ a = u.raw := by
  induction rows with
  | nil => cases mem
  | cons u us ih =>
    rw [replayRows] at mem
    split_ifs at mem with he
    · exact ⟨u,List.mem_cons_self,he,(Option.some.inj mem).symm⟩
    · obtain ⟨w,hw,eq,raw⟩ := ih mem
      exact ⟨w,List.mem_cons_of_mem _ hw,eq,raw⟩

private theorem replayRows_hit (k : TreeKey) (q : Query) (u : TriedRow) (us : List TriedRow)
    (hit : q = u.key k) : replayRows k (u :: us) q = some u.raw := by
  rw [replayRows, if_pos hit]

private theorem replayRows_miss (k : TreeKey) (q : Query) (u : TriedRow) (us : List TriedRow)
    (miss : q ≠ u.key k) : replayRows k (u :: us) q = replayRows k us q := by
  rw [replayRows, if_neg miss]

-- Induct on the rows at an arbitrary query. Only the final application supplies
-- the packed key, so testing two concrete wire encodings is never necessary.
private theorem replayRows_at_query (k : TreeKey) (h : Hash) (q : Query) (rows : List TriedRow)
    (ok : ∀ u ∈ rows, h (u.key k) = u.raw) (mem : ∃ a ∈ rows, q = a.key k) :
    replayRows k rows q = some (h q) := by
  revert ok mem
  induction rows with
  | nil =>
    rintro _ ⟨a,ha,_⟩
    exact (List.not_mem_nil ha).elim
  | cons u us ih =>
    intro ok mem
    by_cases first : q = u.key k
    · have raw : u.raw = h q := (ok u List.mem_cons_self).symm.trans (congrArg h first).symm
      exact (replayRows_hit k q u us first).trans (congrArg some raw)
    · obtain ⟨a,ha,key⟩ := mem
      have rest : a ∈ us := (List.mem_cons.mp ha).resolve_left
        (fun e => first (key.trans (congrArg (TriedRow.key k) e)))
      have tail := ih (fun w hw => ok w (List.mem_cons_of_mem u hw)) ⟨a,rest,key⟩
      exact (replayRows_miss k q u us first).trans tail

theorem replayRows_of_complete {k : TreeKey} {rows : List TriedRow} {h : Hash}
    (ok : ∀ u ∈ rows, h (u.key k) = u.raw) {a : TriedRow} (ha : a ∈ rows) :
    replayRows k rows (a.key k) = some a.raw :=
  (replayRows_at_query k h (a.key k) rows ok ⟨a,ha,rfl⟩).trans (congrArg some (ok a ha))

/-- Atomic first disclosure for a finite product. Each value of B is one whole
block (ordinary boundary and root words together with its stopped record). -/
noncomputable def PadRows.revealPad {B : TreeKey → Type} (draw : (k : TreeKey) → ProbComp (B k))
    (keys : List TreeKey) (sd sd' : List GoodDigest) (visible : (k : TreeKey) → B k) :
    ProbComp ((k : TreeKey) → B k) := by
  classical
  exact PadTable.drawOnto draw (keys.filter fun k => decide (opened sd' k) && !decide (opened sd k)) visible

noncomputable def fillPad {B : TreeKey → Type} (draw : (k : TreeKey) → ProbComp (B k))
    (keys : List TreeKey) (sd : List GoodDigest) (visible : (k : TreeKey) → B k) :
    ProbComp ((k : TreeKey) → B k) := by
  classical
  exact PadTable.drawOnto draw (keys.filter fun k => !decide (opened sd k)) visible

theorem PadRows.revealPad_sampleRem_law {B : TreeKey → Type} (draw : (k : TreeKey) → ProbComp (B k))
    (keys : List TreeKey) (nd : keys.Nodup) (sd sd' : List GoodDigest)
    (hm : ∀ k, opened sd k → opened sd' k) (visible : (k : TreeKey) → B k) :
    𝒮[PadRows.revealPad draw keys sd sd' visible >>= fillPad draw keys sd'] = 𝒮[fillPad draw keys sd visible] := by
  classical
  exact PadTable.revealPad_sampleRem_law draw keys nd (fun k => decide (opened sd k))
    (fun k => decide (opened sd' k)) (fun k hk => decide_eq_true (hm k (of_decide_eq_true hk))) visible

end
end ShrincsGolfCandidate.M167_2832.SecCircuit
