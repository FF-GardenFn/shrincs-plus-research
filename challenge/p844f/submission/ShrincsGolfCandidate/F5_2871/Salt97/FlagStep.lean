import ShrincsGolfCandidate.F5_2871.Salt97Gate

/-!
# SALT97 P1: the flagged state and the flagged raw `H_MSG` step

The flag replaces a posterior flag coin, which is not law-equal to the real game.
There is no coin and no posterior sampling. The flag is deterministic.

* **First touch** of a message `m` (the first fresh tag-3 query on one of its cells, or its first signing) draws the
  hidden pair `walk m := (u, a)`:
  - `u : Row` is the eager row: the PRF reply `u.1` and the `2^25` walk answers `u.2`, i.e. the ideal world's PRF cell
    and walk cells, opened at once (`Laws.open_first_touch`);
  - `a` is a uniform accepted answer, the *pending honest value*: the answer of the honest (first accepted) walk cell
    `stop u` is an independent accepted draw (`Laws.draw_split`).
* **Raw tag-3 query** on a fresh cell `(m, x)`:
  - walk cell `c` of `u`, `m` unsigned and `c = stop u` (the honest cell): EARLY HIT. The answer is the next early-tape
    cell, or the pending value `a` once the early tape is exhausted; `flags m := (x, answer)`, `count + 1`;
  - walk cell `c < stop u` (every walk cell when `stop u = none`): `u.2 c` (rejected);
  - walk cell `c > stop u`, or off the walk: a fresh uniform answer.

With empty tapes every honest value is the pending value: that run is the *pending game* on which the ideal-world
transfer is pointwise (`Laws.DigestMemo97`). With presampled tapes it is the observed game (`Laws.presample97`).
-/

namespace ShrincsGolfCandidate.F5_2871.Salt97.FlagStep

open ShrincsGolf Requests BgsCode OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open scoped ENNReal
open Classical

/-- The flagged tape state.
* `base`: today's state (cache and installed rows);
* `walk m = some (u, a)`: `m` is touched; `u` is its eager row and `a` its pending honest value;
* `early`: the unread early cells;
* `flags m = some (x, e)`: the honest cell of `m` (salt `x`) was queried while `m` was unsigned, answered `e`;
* `count`: the number of early hits;
* `digest0`, `early0`: the presampled digest and early tapes (read only by the C3 event `Laws.coverF`). -/
structure State97 (G : Type) where
  base : SecAdvance.State
  walk : Message → Option (SecAdvance.Row × BitVec 256)
  early : List (BitVec 256)
  flags : Message → Option (G × BitVec 256)
  count : Nat
  digest0 : List (BitVec 256)
  early0 : List (BitVec 256)

/-- The `H_MSG` cell of salt `s` for message `m`. -/
def cell97 (m : Message) (s : Salt) : Query := reqHMsgFolded s m

/-- Decode an `H_MSG` cell query into its message and salt. -/
noncomputable def cellOf (q : Query) : Option (Message × Salt) :=
  @dite _ (∃ p : Message × Salt, cell97 p.1 p.2 = q) (Classical.propDecidable _)
    (fun h => some (Classical.choose h)) (fun _ => none)

/-- The index of salt `s` in the walk of the PRF reply `x` (`foldSalt (saltOf x) c = s`), if any. -/
noncomputable def walkIdx (x : BitVec 256) (s : Salt) : Option SecAdvance.Counter :=
  @dite _ (∃ c : SecAdvance.Counter, foldSalt (saltOf x) c.val = s) (Classical.propDecidable _)
    (fun h => some (Classical.choose h)) (fun _ => none)

/-- Uniform sample of a nonempty finite set (`dflt` if empty). -/
noncomputable def uniformOf {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (dflt : α) : ProbComp α :=
  @dite _ S.Nonempty (Classical.propDecidable _)
    (fun h => haveI : Nonempty S := h.to_subtype
              letI : SampleableType S := SampleableType.ofFintype _
              (fun z : S => z.1) <$> ($ᵗ S))
    (fun _ => pure dflt)

/-- One uniform accepted `H_MSG` answer under the keyed gate (an early, digest or pending cell). -/
noncomputable def drawAcc (tgt : Nat → Nat) : ProbComp (BitVec 256) :=
  uniformOf (Finset.univ.filter fun a : BitVec 256 => hmsgAcceptT tgt a = true) 0

/-- The walk block of a touched message as the ideal world sees it: the eager row with the honest cell set to `d`. -/
def blockRow (tgt : Nat → Nat) (u : SecAdvance.Row) (d : BitVec 256) : SecAdvance.Row :=
  match SecAdvance.stop tgt u with
  | some k => (u.1, Function.update u.2 (Fin.ofNat _ k) d)
  | none => u

/-- The row installed and returned for a touched message: `blockRow u d` up to the honest index, blank (`0`) beyond it.
The signer never reads past `stop` (`openSign` reads `stop r`, `r.2` at stop and `r.1`); the blank keeps unopened cells
out of the returned row (cells beyond `stop` are answered freshly, as in the ideal world). -/
def fillRow (tgt : Nat → Nat) (u : SecAdvance.Row) (d : BitVec 256) : SecAdvance.Row :=
  match SecAdvance.stop tgt u with
  | some k => (u.1, fun c => if c.val < k then u.2 c else if c.val = k then d else 0)
  | none => u

variable {G : Type}

/-- Cache a fresh answer. -/
def cacheIt (s : State97 G) (q : Query) (y : BitVec 256) : State97 G :=
  { s with base := { s.base with cache := s.base.cache.cacheQuery q y } }

/-- Record a first touch. -/
def touchIt (s : State97 G) (m : Message) (u : SecAdvance.Row) (a : BitVec 256) : State97 G :=
  { s with walk := Function.update s.walk m (some (u, a)) }

/-- Record an early hit: cache the answer `e`, drop the consumed early cells, set `flags m := (x, e)`, count it. -/
def flagIt (s : State97 G) (q : Query) (m : Message) (x : G) (e : BitVec 256) (rest : List (BitVec 256)) :
    State97 G where
  base := { s.base with cache := s.base.cache.cacheQuery q e }
  walk := s.walk
  early := rest
  flags := Function.update s.flags m (some (x, e))
  count := s.count + 1
  digest0 := s.digest0
  early0 := s.early0

/-- The hidden pair of `m`, drawn at its first touch. -/
noncomputable def touch (s : State97 G) (m : Message) (tgt : Nat → Nat) :
    ProbComp ((SecAdvance.Row × BitVec 256) × State97 G) :=
  match s.walk m with
  | some ua => pure (ua, s)
  | none => do
    let u ← SecAdvance.draw
    let a ← drawAcc tgt
    pure ((u, a), touchIt s m u a)

/-- The answer at the cell `(m, x)` of a touched message with hidden pair `ua`, from the state `s1` after the touch
(the body of `raw97` after `touch`; a separate definition keeps the case analysis small). -/
noncomputable def cellStep97 (tgt : Nat → Nat) (q : Query) (m : Message) (x : Salt)
    (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt) : ProbComp (BitVec 256 × State97 Salt) :=
  match walkIdx ua.1.1 x with
  | none => (fun y => (y, cacheIt s1 q y)) <$> ($ᵗ BitVec 256)
  | some c =>
    match SecAdvance.stop tgt ua.1 with
    | none => pure (ua.1.2 c, cacheIt s1 q (ua.1.2 c))
    | some k =>
      if c.val < k then pure (ua.1.2 c, cacheIt s1 q (ua.1.2 c))
      else if c.val = k then
        match s1.base.signed m with
        | none =>
          match s1.early with
          | e :: es => pure (e, flagIt s1 q m x e es)
          | [] => pure (ua.2, flagIt s1 q m x ua.2 [])
        | some _ => (fun y => (y, cacheIt s1 q y)) <$> ($ᵗ BitVec 256)
      else (fun y => (y, cacheIt s1 q y)) <$> ($ᵗ BitVec 256)

/-- **The flagged raw `H_MSG` step**. Walk cells up to the honest index (all of them when
`stop u = none`) are the ideal world's opened prefix: answered from the eager row `u` (so every such answer before the
honest index is REJECTED), the honest cell of an unsigned message is an early hit (the next early cell, else the
pending value). Cells beyond the honest index and off-walk cells are not opened: a fresh uniform answer, as in the
ideal world. So every pre-drawn answer is a rejected prefix cell, and every accepted non-early answer is fresh, which
is what the coverage charge `StepCharge97` needs. -/
noncomputable def raw97 (tgt : Nat → Nat) (q : Query) (s : State97 Salt) :
    ProbComp (BitVec 256 × State97 Salt) :=
  match s.base.cache q with
  | some y => pure (y, s)
  | none =>
    match cellOf q with
    | none => (fun y => (y, cacheIt s q y)) <$> ($ᵗ BitVec 256)
    | some mx => touch s mx.1 tgt >>= fun p => cellStep97 tgt q mx.1 mx.2 p.1 p.2

end ShrincsGolfCandidate.F5_2871.Salt97.FlagStep
