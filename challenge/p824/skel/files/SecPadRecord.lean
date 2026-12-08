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

theorem offset_level {n : Nat} (j : Fin n) : offset (level j) = j := sorry

theorem level_offset {n : Nat} (j : Level n) : level (offset j) = j := sorry

/-- Value *entering* the j-th join, including the terminal value at j=c. -/
def nodeAt : {c : Nat} → Path Node c → Fin (c+1) → Node
  | 0, p, _ => p
  | _+1, p, j => Fin.cases p.1.1.2 (fun u => nodeAt p.2 u) j

theorem nodeAt_last (c : Nat) (p : Path Node c) : nodeAt p (Fin.last c) = lastWord p := sorry

theorem nodeAt_start (c : Nat) (s : Sibs Node c) (g : Cols Node c) (u : Node) :
    nodeAt (path merkleNodeOf s g u) 0 = u := sorry

theorem nodeAt_tape_start (c : Nat) (s : Sibs Node c) (v : Chain Raw Unit c) (u : Node) :
    nodeAt (fromTape merkleNodeOf s v u) 0 = u := sorry

theorem nodeAt_before {c : Nat} (j : Level c) (p : Path Node c) :
    nodeAt p (offset j).castSucc = (coord j p).1.2 := sorry

theorem nodeAt_after {c : Nat} (j : Level c) (s : Sibs Node c) (g : Cols Node c) (u : Node) :
    nodeAt (path merkleNodeOf s g u) (offset j).succ =
      merkleNodeOf ((coord j (path merkleNodeOf s g u)).2) := sorry

theorem nodeAt_tape_after {c : Nat} (j : Level c) (s : Sibs Node c) (v : Chain Raw Unit c) (u : Node) :
    nodeAt (fromTape merkleNodeOf s v u) (offset j).succ = merkleNodeOf (coord j v) := sorry

theorem tape_cell {c : Nat} (j : Level c) (s : Sibs Node c) (v : Chain Raw Unit c) (u : Node) :
    let p := fromTape merkleNodeOf s v u
    coord j p = ((coord j s, nodeAt p (offset j).castSucc), coord j v) := sorry

theorem path_left {c : Nat} (j : Level c) (s : Sibs Node c) (g : Cols Node c) (u : Node) :
    (coord j (path merkleNodeOf s g u)).1.1 = coord j s := sorry

abbrev Depth (k : TreeKey) := padJoins k.1.val
abbrev Tape (k : TreeKey) := Col k → Raw
abbrev AttemptK (k : TreeKey) := Attempt Nat Node (Depth k)
abbrev History (k : TreeKey) := Record (AttemptK k)

def sibs {k : TreeKey} (i : PadInputs k.1.val) : Sibs Node (Depth k) :=
  tabulate _ (fun e => i.sibling (offset e))

def columns (k : TreeKey) (h : Hash) : Cols Node (Depth k) :=
  tabulate _ (fun e uv => h (joinZ k (offset e) uv.1 uv.2))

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
    (ha : a ∈ r.rev) (j : Col k) : row k a j ∈ (pack k i r).rows := sorry

theorem mem_pack {k : TreeKey} {i : PadInputs k.1.val} {r : History k} {u : TriedRow}
    (hm : u ∈ (pack k i r).rows) : ∃ a ∈ r.rev, ∃ j : Col k, row k a j = u := sorry

theorem row_key (k : TreeKey) (a : AttemptK k) (j : Col k) :
    (row k a j).key k = joinZ k j (coord (level j) a.2).1.1 (coord (level j) a.2).1.2 := sorry

def counters : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, t => t :: counters n (t+1)

theorem counters_length (n t : Nat) : (counters n t).length = n := sorry

theorem mem_counters {n t j : Nat} : j ∈ counters n t ↔ t ≤ j ∧ j < t+n := sorry

def replayAt (k : TreeKey) (i : PadInputs k.1.val) (g : Cols Node (Depth k))
    (n t : Nat) (old : List (AttemptK k)) : History k :=
  replay merkleNodeOf (sibs (k := k) i) g (start i) (hit i) (counters n t) old

def runHistory (k : TreeKey) (i : PadInputs k.1.val) (g : Cols Node (Depth k)) : History k :=
  replayAt k i g PAD_TRIALS 0 []

/-- The zero path is an ordinary, already revealed row at each separate frame.
Filling the other cells freely must reproduce that same path. -/
theorem path_fill_zero (c : Nat) (s : Sibs Node c) (v : Chain Raw Unit c)
    (g : Cols Node c) (u : Node) :
    path merkleNodeOf s (fill [fromTape merkleNodeOf s v u] g) u = fromTape merkleNodeOf s v u := sorry

/-- If two tables agree on the actual cells of this path, it replays,
including any repetitions of earlier queries. -/
theorem path_determined (c : Nat) (s : Sibs Node c) (g g' : Cols Node c) (u : Node)
    (ok : ∀ j : Level c, let a := coord j (path merkleNodeOf s g u); a.2 = coord j g' a.1) :
    path merkleNodeOf s g' u = path merkleNodeOf s g u := sorry

theorem old_mem {A : Type} (ok : A → Bool) (ts old : List A) {a : A} (ha : a ∈ old) :
    a ∈ (stopAtHit ok ts old).rev := sorry

theorem replay_determined {c : Nat} (s : Sibs Node c) (g g' : Cols Node c)
    (u : Nat → Node) (ok : Node → Bool) (ts : List Nat) (old : List (Attempt Nat Node c))
    (hc : Completes g' (replay merkleNodeOf s g u ok ts old)) :
    replay merkleNodeOf s g' u ok ts old = replay merkleNodeOf s g u ok ts old := sorry

noncomputable def kernel (k : TreeKey) (i : PadInputs k.1.val) (raw : Tape k) : ProbComp (History k) :=
  afterZero merkleNodeOf (sibs (k := k) i) (start i) (hit i) 0 (zeroPath (k := k) i raw)
    (counters (PAD_TRIALS-1) 1)

/-- This continuation law retains the history, including the zero row, all
misses and the outcome. The completed columns are never fields of a record. -/
theorem kernel_joint {A : Type} (k : TreeKey) (i : PadInputs k.1.val) (raw : Tape k)
    (K : History k → Cols Node (Depth k) → ProbComp A) :
    𝒮[kernel k i raw >>= fun r => tables Node (Depth k) >>= fun g =>
        K r (fill (r.rev.map Prod.snd) g)] =
    𝒮[tables Node (Depth k) >>= fun g =>
        let g' := fill [zeroPath (k := k) i raw] g
        K (runHistory k i g') g'] := sorry

end PadRows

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
    {r : PadRecord k} (hr : r ∈ support (sampleRecord (k := k) i initial)) : ValidRecord i initial r := sorry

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
    incoming (k := k) i h t 0 = start i t := sorry

theorem incoming_succ (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) (j : Col k) :
    incoming (k := k) i h t j.succ =
      merkleNodeOf (h (joinZ k j (i.sibling j) (incoming (k := k) i h t j.castSucc))) := sorry

/-- This lemma is proved at a variable prefix height before the full scan is
mentioned. In particular the kernel need not compare two evaluated searches. -/
theorem eval_prefix (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat)
    (n : Nat) (hn : n ≤ padJoins k.1.val) :
    evalWithAnswerFn h (padPrefixM k.1.val k.2.val i t n hn) =
      fun j => incoming (k := k) i h t ⟨j.val,by have := j.isLt; omega⟩ := sorry

abbrev scanM {k : TreeKey} (i : PadInputs k.1.val) (n t : Nat) :=
  padNonzeroM k.1.val k.2.val i n t

abbrev nonzeroScan {k : TreeKey} (i : PadInputs k.1.val) (n t : Nat) :=
  scanM (k := k) i n t

theorem scan_zero (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) :
    evalWithAnswerFn h (scanM (k := k) i 0 t) = .exhausted := sorry

private theorem eval_branch {A : Type} (h : Hash) (b : Bool) (p q : OracleComp HashSpec A) :
    evalWithAnswerFn h (if b then p else q) = if b then evalWithAnswerFn h p else evalWithAnswerFn h q := sorry

private theorem trace_branch {A : Type} (h : Hash) (b : Bool) (p q : OracleComp HashSpec A) :
    queryTrace h (if b then p else q) = if b then queryTrace h p else queryTrace h q := sorry

theorem scan_step (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (n t : Nat) :
    evalWithAnswerFn h (scanM (k := k) i (n+1) t) =
      if padAgrees _ i (incoming (k := k) i h t) then .found (trial (k := k) i h t)
      else evalWithAnswerFn h (scanM (k := k) i n (t+1)) := sorry

attribute [local irreducible] padNonzeroM padPrefixM searchPadM

theorem scan_found (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) {n t : Nat}
    {w : PadSpine k.1.val} (hw : evalWithAnswerFn h (scanM (k := k) i n t) = .found w) :
    t ≤ w.tweak ∧ w.tweak < t+n ∧ w = trial (k := k) i h w.tweak ∧ padAgrees _ i w.path = true ∧
    ∀ j, t ≤ j → j < w.tweak → padAgrees _ i (incoming (k := k) i h j) ≠ true := sorry

theorem scan_exhausted (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (n t : Nat) :
    evalWithAnswerFn h (scanM (k := k) i n t) = .exhausted ↔
      ∀ j, t ≤ j → j < t+n → padAgrees _ i (incoming (k := k) i h j) ≠ true := sorry

/-- At every cut, an earlier miss is separated from the first winner. This
includes the pad operand at cut zero; it is not a birthday bound. -/
theorem miss_ne_winner (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) {n t : Nat}
    {w : PadSpine k.1.val} (hw : evalWithAnswerFn h (scanM (k := k) i n 0) = .found w)
    (ht : t < w.tweak) (j : Fin (padJoins k.1.val+1)) :
    incoming (k := k) i h t j ≠ incoming (k := k) i h w.tweak j := sorry

abbrev miss_not_binding := miss_ne_winner

theorem scan_replayAt (k : TreeKey) (i : PadInputs k.1.val) (h : Hash)
    (n t : Nat) (old : List (AttemptK k)) :
    evalWithAnswerFn h (scanM (k := k) i n t) = result (k := k) (replayAt k i (columns k h) n t old) := sorry

/-- All five (respectively three) baseline labels agree with the zero path
from the independent *ordinary* words of the physical circuit. -/
theorem zeroPath_inputs (v : CircuitVals) (k : TreeKey) :
    nodeAt (zeroPath (k := k) (inputsOfVals v k) (initialTape v k)) = (inputsOfVals v k).basePath := sorry

def CompletesRecord {k : TreeKey} (r : PadRecord k) (h : Hash) : Prop :=
  ∀ a ∈ r.rows, h (a.key k) = a.raw

theorem completes_pack_iff (k : TreeKey) (i : PadInputs k.1.val) (a : History k) (h : Hash) :
    CompletesRecord (pack k i a) h ↔ PadTable.Completes (columns k h) a := sorry

private theorem winner_witness (k : TreeKey) (i : PadInputs k.1.val)
    (g : PadTable.Cols Node (Depth k)) {w : PadSpine k.1.val}
    (win : result (k := k) (runHistory k i g) = .found w) :
    ∃ t : Nat, let p := PadTable.path merkleNodeOf (sibs (k := k) i) g (start i t)
      (runHistory k i g).winner = some (t,p) ∧ (t,p) ∈ (runHistory k i g).rev ∧ nodeAt p = w.path := sorry

private theorem path_cells (k : TreeKey) (i : PadInputs k.1.val) (g : PadTable.Cols Node (Depth k))
    (t : Nat) (j : Col k) :
    let p := PadTable.path merkleNodeOf (sibs (k := k) i) g (start i t)
    (PadTable.coord (level j) p).1 = (i.sibling j,nodeAt p j.castSucc) ∧
      merkleNodeOf (PadTable.coord (level j) p).2 = nodeAt p j.succ := sorry

theorem ValidRecord.winner_row {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) {w : PadSpine k.1.val} (win : r.outcome = .found w) (j : Col k) :
    ∃ a ∈ r.rows, a.key k = joinZ k j (i.sibling j) (w.path j.castSucc) ∧
      merkleNodeOf a.raw = w.path j.succ := sorry

/-- The physical form needed before applying the disclosure rule. Equality
of the reduced raw at this join pins the complete ordered input, even for a
trial-zero key or after several repeated misses. -/
theorem ValidRecord.binding_row {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) {w : PadSpine k.1.val} (win : r.outcome = .found w)
    {a : TriedRow} (mem : a ∈ r.rows) (j : Col k) (height : a.childHeight = padBase k.1.val+j.val)
    (matchRaw : merkleNodeOf a.raw = w.path j.succ) :
    a.key k = joinZ k j (i.sibling j) (w.path j.castSucc) := sorry

theorem ValidRecord.determined {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) (h : Hash) (hc : CompletesRecord r h) :
    r = pack k i (runHistory k i (columns k h)) ∧
    PadTable.path merkleNodeOf (sibs (k := k) i) (columns k h) (start i 0) = zeroPath (k := k) i raw := sorry

theorem ValidRecord.inputs_eq {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) : r.inputs = i := sorry

theorem ValidRecord.replay {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) (h : Hash) (hc : CompletesRecord r h) :
    evalWithAnswerFn h (scanM (k := k) i PAD_TRIALS 0) = r.outcome := sorry

theorem ValidRecord.miss_not_binding {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) (h : Hash) (hc : CompletesRecord r h)
    {w : PadSpine k.1.val} (hw : r.outcome = .found w) {t : Nat} (ht : t < w.tweak)
    (j : Fin (Depth k+1)) : incoming (k := k) i h t j ≠ incoming (k := k) i h w.tweak j := sorry

theorem searchPadM_zero_branch (k : TreeKey) (i : PadInputs k.1.val) :
    searchPadM k.1.val k.2.val i =
      if padAgrees _ i i.basePath then pure (.found ⟨0,i.basePath⟩)
      else scanM (k := k) i (PAD_TRIALS-1) 1 := sorry

theorem ValidRecord.search {k : TreeKey} {v : CircuitVals} {r : PadRecord k}
    (hv : ValidRecord (inputsOfVals v k) (initialTape v k) r) (h : Hash) (hc : CompletesRecord r h) :
    evalWithAnswerFn h (searchPadM k.1.val k.2.val (inputsOfVals v k)) = r.outcome := sorry

private def trialKey (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) (j : Col k) : Query :=
  joinZ k j (i.sibling j) (incoming (k := k) i h t j.castSucc)

private theorem trialRow_key (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) (j : Col k) :
    let p := PadTable.path merkleNodeOf (sibs (k := k) i) (columns k h) (start i t)
    (row k (t,p) j).key k = trialKey k i h t j := sorry

private theorem mem_trace_prefix (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) (q : Query)
    (n : Nat) (hn : n ≤ Depth k) :
    q ∈ queryTrace h (padPrefixM k.1.val k.2.val i t n hn) ↔
      ∃ j : Col k, j.val < n ∧ q = trialKey k i h t j := sorry

private theorem trace_scan_zero (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (t : Nat) :
    queryTrace h (scanM (k := k) i 0 t) = [] := sorry

private theorem trace_scan_step (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (n t : Nat) :
    queryTrace h (scanM (k := k) i (n+1) t) =
      queryTrace h (padPrefixM k.1.val k.2.val i t (Depth k) le_rfl) ++
        (if padAgrees _ i (incoming (k := k) i h t) then [] else
          queryTrace h (scanM (k := k) i n (t+1))) := sorry

private def hasKey (k : TreeKey) (as : List (AttemptK k)) (q : Query) : Prop :=
  ∃ a ∈ as, ∃ j : Col k, q = (row k a j).key k

private theorem hasKey_cons (k : TreeKey) (a : AttemptK k) (as : List (AttemptK k)) (q : Query) :
    hasKey k (a::as) q ↔ (∃ j : Col k, q = (row k a j).key k) ∨ hasKey k as q := sorry

private theorem hasKey_replay (k : TreeKey) (i : PadInputs k.1.val) (h : Hash) (q : Query)
    (n t : Nat) (old : List (AttemptK k)) :
    hasKey k (replayAt k i (columns k h) n t old).rev q ↔
      q ∈ queryTrace h (scanM (k := k) i n t) ∨ hasKey k old q := sorry

/-- Membership in the record is exactly execution, for every completing H.
This two-way statement includes initial queries and cache hits. -/
theorem ValidRecord.trace_iff {k : TreeKey} {i : PadInputs k.1.val} {raw : Tape k} {r : PadRecord k}
    (hv : ValidRecord i raw r) (h : Hash) (hc : CompletesRecord r h) (q : Query) :
    q ∈ queryTrace h (scanM (k := k) i PAD_TRIALS 0) ↔ ∃ a ∈ r.rows, q = a.key k := sorry

/-- The real program does not re-query trial zero. Its complete trace is the
suffix after those ordinary keys, including repeats in the nonzero suffix. -/
theorem ValidRecord.trace_search {k : TreeKey} {v : CircuitVals} {r : PadRecord k}
    (hv : ValidRecord (inputsOfVals v k) (initialTape v k) r) (h : Hash) (hc : CompletesRecord r h) :
    let i := inputsOfVals v k
    queryTrace h (scanM (k := k) i PAD_TRIALS 0) =
      queryTrace h (padPrefixM k.1.val k.2.val i 0 (Depth k) le_rfl) ++
        queryTrace h (searchPadM k.1.val k.2.val i) := sorry

theorem replayRows_source {k : TreeKey} {rows : List TriedRow} {q : Query} {a : BitVec 256}
    (mem : replayRows k rows q = some a) : ∃ u ∈ rows, q = u.key k ∧ a = u.raw := sorry

theorem replayRows_of_complete {k : TreeKey} {rows : List TriedRow} {h : Hash}
    (ok : ∀ u ∈ rows, h (u.key k) = u.raw) {a : TriedRow} (ha : a ∈ rows) :
    replayRows k rows (a.key k) = some a.raw := sorry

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
    𝒮[PadRows.revealPad draw keys sd sd' visible >>= fillPad draw keys sd'] = 𝒮[fillPad draw keys sd visible] := sorry

end
end ShrincsGolfCandidate.M167_2832.SecCircuit
