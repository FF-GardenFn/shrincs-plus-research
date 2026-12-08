import ShrincsGolfCandidate.F5_2871.Salt97.FlagStep

/-!
# SALT97 P1: the flagged signing step

`sign97 tgt s m t` is the first signing of `m`, with `t` the unread digest tape (i.i.d. uniform accepted cells).
* `m` already signed: return the installed row.
* Otherwise touch `m` (draw `walk m = (u, a)` if `m` is untouched) and install `fillRow u d`. The honest cell `stop u`
  carries the digest `d`:
  - `m` flagged at `(x, e)`: `d = e`, the early cell already cached at the early hit (no tape read);
  - `m` unflagged: `d` is the next digest-tape cell, or the pending value `a` once the tape is exhausted;
  - `stop u = none`: no accepted salt in the walk. The row `u` (all walk answers rejected) is installed and no digest
    is consumed; this is the signer's failure in the real game too.

Every Active cell of the installed row (`c ≤ stop`) agrees with the cache: cells before `stop u` were answered `u.2 c`,
and the honest cell is either uncached (unflagged) or cached with `e` (flagged). So the F5 `advance` event cannot
occur.
-/

namespace ShrincsGolfCandidate.F5_2871.Salt97.Sign97

open ShrincsGolf Requests BgsCode OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open ShrincsGolfCandidate.F5_2871.Salt97 Salt97.FlagStep
open scoped ENNReal
open Classical

/-- Install a row and keep the flag bookkeeping. -/
noncomputable def installIt (tgt : Nat → Nat) (s : State97 Salt) (m : Message) (r : SecAdvance.Row) : State97 Salt :=
  { s with base := SecAdvance.install tgt s.base m r }

/-- The first signing of a touched message with hidden pair `ua`, from the state `s1` after the touch (the body of
`sign97` after `touch`). -/
noncomputable def signStep97 (tgt : Nat → Nat) (m : Message) (t : List (BitVec 256))
    (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt) :
    ProbComp (SecAdvance.Row × State97 Salt × List (BitVec 256)) :=
  match SecAdvance.stop tgt ua.1 with
  | none => pure (ua.1, installIt tgt s1 m ua.1, t)
  | some _ =>
    match s1.flags m with
    | some xe => pure (fillRow tgt ua.1 xe.2, installIt tgt s1 m (fillRow tgt ua.1 xe.2), t)
    | none =>
      match t with
      | d :: ds => pure (fillRow tgt ua.1 d, installIt tgt s1 m (fillRow tgt ua.1 d), ds)
      | [] => pure (fillRow tgt ua.1 ua.2, installIt tgt s1 m (fillRow tgt ua.1 ua.2), [])

/-- **The flagged signing step**. -/
noncomputable def sign97 (tgt : Nat → Nat) (s : State97 Salt) (m : Message) (t : List (BitVec 256)) :
    ProbComp (SecAdvance.Row × State97 Salt × List (BitVec 256)) :=
  match s.base.signed m with
  | some r => pure (r, s, t)
  | none => touch s m tgt >>= fun p => signStep97 tgt m t p.1 p.2

end ShrincsGolfCandidate.F5_2871.Salt97.Sign97
