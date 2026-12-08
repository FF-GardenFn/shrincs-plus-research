import ShrincsGolfCandidate.Tail7.Scheme
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjO2Main

/-!
# Tail7 security, package `Tail`, definitions (`TailDef`): the tail computation, `Omega`, the fixed-oracle reading

Frozen interface: other packages import these names. The three facts are in `Tail.lean`.

# The tail computation and its three facts

`tail7/SECURITY-ROUTE.md`, section 4. For a fixed number `c` of discarded candidates and fixed circuit values
`v`, `tailComp c v` re-runs candidates `1 … c` of the search on the shared lazy oracle, every input read from
`v` through `labelNode`. A query that is the canonical query of a circuit site under `v` (the `frame` branch
of `circuitOverlay`) is answered by the planted value `v.av s` without querying; every other query goes to
the oracle. `Omega c v cache` is the probability that the tail returns `true` (the parent's own tree matches
and the `c` candidates all fail) when the oracle's cache is `cache`.

* T1 `omega_tower`: sampling one uncached point earlier does not change `Omega`.
* T2 `omega_irrel`: a point that is none of the three tail shapes does not affect `Omega`.
* T3 `omega_kill_q2`, `omega_kill_q3`: a point of one of the two shared shapes whose answer matches the
  planted site can only lower `Omega`.

`canon_q1`, `canon_q2`, `canon_q3` state exactly which tail queries are answered from `v`.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Tail7
open scoped ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. The eight top-tree sites the tail reads -/

/-- `htH 3 0 4 14`, the handle's left child `kl`. -/
def sKl : Site := .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨14, by decide⟩
/-- `htH 3 0 4 15`, the handle's right child `kr`. -/
def sKr : Site := .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨15, by decide⟩
/-- `htH 3 0 5 6`, the handle's sibling `s6`. -/
def sS6 : Site := .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩
/-- `htH 3 0 5 7`, the handle. -/
def sHd : Site := .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩
/-- `htH 3 0 6 2`, the sibling `s7` of the handle's parent. -/
def sS7 : Site := .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨2, by decide⟩
/-- `htH 3 0 6 3`, the handle's parent. -/
def sP : Site := .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩
/-- `htH 3 0 7 0`, the left root child `xL`. -/
def sXL : Site := .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨0, by decide⟩
/-- `htH 3 0 7 1`, the right root child `xR`. -/
def sXR : Site := .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨1, by decide⟩

theorem parents_sHd : parents sHd = [.inr sKl, .inr sKr] := rfl
theorem parents_sP : parents sP = [.inr sS6, .inr sHd] := rfl
theorem parents_sXR : parents sXR = [.inr sS7, .inr sP] := rfl

theorem sP_ne_top : sP ≠ topRootSite := by decide
theorem sXR_ne_top : sXR ≠ topRootSite := by decide

/-- The spine read from `v`: `kl`, `kr`, `s6`, `s7`, `xL` (`Tail7.Scheme.Spine`). -/
def spineV (v : CircuitVals) : Spine :=
  ⟨labelNode v (.inr sKl), labelNode v (.inr sKr), labelNode v (.inr sS6), labelNode v (.inr sS7),
    labelNode v (.inr sXL)⟩

/-- The right root child read from `v`. -/
def xRV (v : CircuitVals) : Node := labelNode v (.inr sXR)

theorem labelNode_htH (v : CircuitVals) (l tree h idx) :
    labelNode v (.inr (.htH l tree h idx)) = merkleNodeOf (v.av (.htH l tree h idx)) := rfl

/-! ### 2. Answers from `v`, the tail, and `Omega` -/

/-- The planted answer of `r` under `v` when `r` is the canonical query of a circuit site: the `frame` branch
    of `circuitOverlay`. -/
def canon (v : CircuitVals) (r : Query) : Option (BitVec 256) :=
  match frame r with
  | some (s, xs) => if xs = (parents s).map (labelNode v) then some (v.av s) else none
  | none => none

/-- `circuitOverlay` agrees with `canon` wherever it is not a PRF frame. -/
theorem circuitOverlay_eq_canon (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) (r : Query)
    (hprf : prfFrame skSeed r = none) :
    circuitOverlay base skSeed v r = (canon v r).getD (base r) := by
  unfold circuitOverlay canon
  rw [hprf]
  dsimp only
  cases frame r with
  | none => rfl
  | some sx =>
    rcases sx with ⟨s, xs⟩
    dsimp only
    split_ifs <;> rfl

/-- Ask `r`: the planted answer if `r` is canonical under `v`, the oracle otherwise. -/
def ask (v : CircuitVals) (r : Query) : OracleComp World (BitVec 256) :=
  match canon v r with
  | some a => pure a
  | none => (liftM (World.query (.inr r)) : OracleComp World (BitVec 256))

/-- Candidate `j`: the handle with tree word `j`, its parent, the right root child; returns the last answer. -/
def trialV (v : CircuitVals) (j : Nat) : OracleComp World (BitVec 256) := do
  let a ← ask v (wireH 3 j 7 5 (spineV v).kl (spineV v).kr)
  let b ← ask v (wireH 3 0 3 6 (spineV v).s6 (merkleNodeOf a))
  ask v (wireH 3 0 1 7 (spineV v).s7 (merkleNodeOf b))

/-- `true` iff the `n` candidates `j, j + 1, …` all fail (stops at the first match). -/
def tailLoop (v : CircuitVals) : Nat → Nat → OracleComp World Bool
  | 0, _ => pure true
  | n + 1, j => do
      let y ← trialV v j
      if f7 (merkleNodeOf y) = f7 (spineV v).xL then pure false else tailLoop v n (j + 1)

/-- The tail: `false` if the planted tree does not match, else candidates `1 … c` must all fail. -/
def tailComp (c : Nat) (v : CircuitVals) : OracleComp World Bool :=
  if f7 (xRV v) = f7 (spineV v).xL then tailLoop v c 1 else pure false

/-- Probability that the tail succeeds from cache `cache`. -/
noncomputable def Omega (c : Nat) (v : CircuitVals) (cache : QueryCache HashSpec) : ℝ≥0∞ :=
  Pr[= true | (simulateQ shared (tailComp c v)).run' cache]

attribute [local irreducible] footprint tableDraw extend

/-! ### 3. The tail under a fixed oracle -/

/-- The answer `ask v r` gets under the fixed oracle `h`. -/
def tans (v : CircuitVals) (h : Hash) (r : Query) : BitVec 256 :=
  match canon v r with
  | some a => a
  | none => h r

def trialVal (v : CircuitVals) (h : Hash) (j : Nat) : BitVec 256 :=
  tans v h (wireH 3 0 1 7 (spineV v).s7 (merkleNodeOf
    (tans v h (wireH 3 0 3 6 (spineV v).s6 (merkleNodeOf
      (tans v h (wireH 3 j 7 5 (spineV v).kl (spineV v).kr)))))))

def loopVal (v : CircuitVals) (h : Hash) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, j =>
      if f7 (merkleNodeOf (trialVal v h j)) = f7 (spineV v).xL then false else loopVal v h n (j + 1)

def tailVal (c : Nat) (v : CircuitVals) (h : Hash) : Bool :=
  if f7 (xRV v) = f7 (spineV v).xL then loopVal v h c 1 else false

theorem simulateQ_fixed_ask (h : Hash) (v : CircuitVals) (r : Query) :
    simulateQ (fixed h) (ask v r) = pure (tans v h r) := by
  unfold ask tans
  cases canon v r with
  | some a => simp only [simulateQ_pure]
  | none =>
    rw [simulateQ_spec_query]
    rfl

theorem simulateQ_fixed_trialV (h : Hash) (v : CircuitVals) (j : Nat) :
    simulateQ (fixed h) (trialV v j) = pure (trialVal v h j) := by
  unfold trialV
  simp only [simulateQ_bind, simulateQ_fixed_ask, pure_bind]
  rfl

theorem simulateQ_fixed_tailLoop (h : Hash) (v : CircuitVals) (n : Nat) :
    ∀ j, simulateQ (fixed h) (tailLoop v n j) = pure (loopVal v h n j) := by
  induction n with
  | zero => intro j; simp only [tailLoop, loopVal, simulateQ_pure]
  | succ n ih =>
    intro j
    simp only [tailLoop, loopVal, simulateQ_bind, simulateQ_fixed_trialV, pure_bind]
    split_ifs
    · simp only [simulateQ_pure]
    · exact ih (j + 1)

theorem simulateQ_fixed_tailComp (h : Hash) (c : Nat) (v : CircuitVals) :
    simulateQ (fixed h) (tailComp c v) = pure (tailVal c v h) := by
  unfold tailComp tailVal
  split_ifs
  · exact simulateQ_fixed_tailLoop h v c 1
  · simp only [simulateQ_pure]

end ShrincsGolfCandidate.Tail7.Security
