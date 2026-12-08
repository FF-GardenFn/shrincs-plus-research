import ShrincsGolfCandidate.F5_2871.Salt97.Sign97

/-!
# SALT97 P1: the flagged tape handler, the tapes, the start state

`programmed97 tgt` is the SALT97 counterpart of `SecAdvance.programmed tgt` on the same oracle interface
`SecAdvance.TapeSpec`:
* coins as today;
* raw `H_MSG` (tag-3) queries through `FlagStep.raw97` (early hits read the early tape kept in the state);
* every other hash query through today's `SecAdvance.raw`;
* row requests (signing) through `Sign97.sign97` with an empty digest tape (the pending value is the digest).

The tapes:
* `sampleEarly tgt n` draws `n` i.i.d. uniform accepted answers. It serves both as the digest tape (`LIFETIME` cells)
  and as the early tape (`EARLY_CAP` cells);
* `init97 d e` is the start state with digest tape `d` and early tape `e`;
* `init97 [] []` with an empty signing tape is the pending game (every honest value is the pending value).
-/

namespace ShrincsGolfCandidate.F5_2871.Salt97.Program97

open ShrincsGolf Requests BgsCode OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open ShrincsGolfCandidate.F5_2871.Salt97 Salt97.FlagStep Salt97.Sign97
open scoped ENNReal
open Classical

/-- **The flagged tape handler** (counterpart of `SecAdvance.programmed`). -/
noncomputable def programmed97 (tgt : Nat → Nat) :
    QueryImpl SecAdvance.TapeSpec (StateT (State97 Salt) ProbComp)
  | .inl (.inl n) => fun s => (fun x => (x, s)) <$> query (spec := unifSpec) n
  | .inl (.inr q) => fun s =>
      if tagOf q = 3 then raw97 tgt q s
      else (fun z => (z.1, { s with base := z.2 })) <$> SecAdvance.raw q s.base
  | .inr m => fun s => (fun z => (z.1, z.2.1)) <$> sign97 tgt s m []


/-- One tape cell: a uniform accepted `H_MSG` answer under the keyed gate. -/
noncomputable def drawEarly (tgt : Nat → Nat) : ProbComp (BitVec 256) := drawAcc tgt

/-- A tape of `n` i.i.d. cells (the digest tape and the early tape). -/
noncomputable def sampleEarly (tgt : Nat → Nat) : Nat → ProbComp (List (BitVec 256))
  | 0 => pure []
  | n + 1 => do
    let e ← drawEarly tgt
    let es ← sampleEarly tgt n
    return e :: es

theorem sampleEarly_length (tgt : Nat → Nat) {n : Nat} {es : List (BitVec 256)}
    (h : es ∈ support (sampleEarly tgt n)) : es.length = n := by
  induction n generalizing es with
  | zero => simp [sampleEarly] at h; simp [h]
  | succ n ih =>
    simp only [sampleEarly, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨e, _, es', hes', rfl⟩ := h
    simp [ih hes']

/-- The start state with digest tape `d` and early tape `e` (`init97 [] []`: the pending game). -/
def init97 (d e : List (BitVec 256)) : State97 Salt :=
  ⟨SecAdvance.initial, fun _ => none, e, fun _ => none, 0, d, e⟩

end ShrincsGolfCandidate.F5_2871.Salt97.Program97
