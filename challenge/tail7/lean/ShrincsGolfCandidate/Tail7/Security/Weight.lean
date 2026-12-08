import ShrincsGolfCandidate.Tail7.SchemeLemmas

/-!
# Tail7 security: the shared definitions (the lead's interface file)

Three packages build against these definitions and nobody else edits this file
(`tail7/SECURITY-ROUTE.md`, sections 2 and 4):

* `swapQ c`: the query swap. It exchanges tree words `c` and `0` in every query whose header is the
  handle's (`TAG_CIRCUIT`, `KIND_H_HT`, layer `3`, node index `7`, height field `5`), whatever its payload,
  high mask and block count, and fixes every other query.
* `swapHash c h`: the oracle `h` read through the swap.
* `winner h s`: the counter at which Tail7's search stops under the fixed oracle `h` (seed `s`).
* `Fpar c h s`: the event `winner = c` written in the parent's coordinates: under `h` the parent's own
  tree matches, and the candidates at tree words `1 … c` all fail.

The statements that tie them together (`winner h s = some c ↔ c < SEARCH_CAP ∧ Fpar c (swapHash c h) s`,
`swapQ` an involution for `c < 2 ^ 64`) belong to the `Static` package.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Tail7

/-- Header word 0 of `q` is the handle's: tag `0`, kind `KIND_H_HT`, layer `3`, node index `7`, height
    field `5`. The step field and the high mask are not constrained. -/
def HandleHdr (q : Query) : Prop :=
  let w0 := (unpackWord q.2 0).toNat
  w0 % 256 = TAG_CIRCUIT ∧ (w0 / 2 ^ 8) % 16 = KIND_H_HT ∧ (w0 / 2 ^ 12) % 16 = 3 ∧
    (w0 / 2 ^ 16) % 4096 = 7 ∧ (w0 / 2 ^ 28) % 32 = 5

instance (q : Query) : Decidable (HandleHdr q) := by
  unfold HandleHdr; exact inferInstance

/-- Word 1 of `q` (the tree word of a circuit frame). -/
def word1 (q : Query) : BitVec 64 := unpackWord q.2 1

/-- `q` with word 1 replaced by `w`; every other bit is kept. -/
def setWord1 (q : Query) (w : BitVec 64) : Query :=
  ⟨q.1, (q.2 &&& ~~~((BitVec.ofNat _ (2 ^ 64 - 1)) <<< 64)) ||| ((w.setWidth _) <<< 64)⟩

/-- The query swap: on handle-header queries exchange tree words `c` and `0`; identity elsewhere. -/
def swapQ (c : Nat) (q : Query) : Query :=
  if HandleHdr q then
    if word1 q = 0 then setWord1 q (BitVec.ofNat 64 c)
    else if word1 q = BitVec.ofNat 64 c then setWord1 q 0
    else q
  else q

/-- The oracle `h` read through the swap. -/
def swapHash (c : Nat) (h : Hash) : Hash := fun q => h (swapQ c q)

/-- The counter at which Tail7's search stops under `h` for seed `s` (`none` at the cap). -/
def winner (h : Hash) (s : BitVec 128) : Option Nat :=
  let sp := canonSpine h s
  firstMatch h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0

/-- The weight in the parent's coordinates: the parent's own tree matches under `h`, and the candidates
    at tree words `1 … c` all fail. -/
def Fpar (c : Nat) (h : Hash) (s : BitVec 128) : Prop :=
  let sp := canonSpine h s
  trialHit h sp.kl sp.kr sp.s6 sp.s7 sp.xL 0 ∧
    ∀ j, 1 ≤ j → j ≤ c → ¬ trialHit h sp.kl sp.kr sp.s6 sp.s7 sp.xL j

instance (c : Nat) (h : Hash) (s : BitVec 128) : Decidable (Fpar c h s) := by
  unfold Fpar; exact inferInstance

/-! ### The weight as an honest computation -/

/-- The three queries of the candidate at tree word `j`, in the search's order. -/
def trialM (sp : Spine) (j : Nat) : OracleComp HashSpec (BitVec 256 × BitVec 256 × BitVec 256) := do
  let a ← hQuery (wireH 3 j 7 5 sp.kl sp.kr)
  let b ← hQuery (wireH 3 0 3 6 sp.s6 (merkleNodeOf a))
  let y ← hQuery (wireH 3 0 1 7 sp.s7 (merkleNodeOf b))
  pure (a, b, y)

/-- `true` iff the `n` candidates at tree words `j, j + 1, …` all fail. -/
def failLoop (sp : Spine) : Nat → Nat → OracleComp HashSpec Bool
  | 0, _ => pure true
  | n + 1, j => do
      let r ← trialM sp j
      if f7 (merkleNodeOf r.2.2) = f7 sp.xL then pure false else failLoop sp n (j + 1)

/-- Honest recomputation of `Fpar c · s`: rebuild the parent's top tree, test tree word `0` (must hit), then
    tree words `1 … c` (must all fail). Intended: `evalWithAnswerFn h (fparM c s) = decide (Fpar c h s)`. -/
def fparM (c : Nat) (s : BitVec 128) : OracleComp HashSpec Bool := do
  let t ← buildL3CacheM s
  match spineOf t with
  | none => pure false
  | some sp => do
      let r ← trialM sp 0
      if f7 (merkleNodeOf r.2.2) = f7 sp.xL then failLoop sp c 1 else pure false

end ShrincsGolfCandidate.Tail7.Security
