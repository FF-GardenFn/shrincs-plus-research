import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
import ShrincsGolfCandidate.Enum15.Full.Match15.Stopped
namespace ShrincsGolfCandidate.Enum15.Full.Match15
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.Bgs4.Security

def asHash {X : Type} : RawRun X → OracleComp HashSpec X
  | .done x => pure x
  | .ask q see next => OracleComp.queryBind q (fun a=>asHash (next (see a)))

def asWorld {X : Type} : RawRun X → OracleComp World X
  | .done x => pure x
  | .ask q see next => OracleComp.queryBind (.inr q) (fun a=>asWorld (next (see a)))

def restrictHash (h : QueryImpl World Id) : Hash := fun q=>h (.inr q)

theorem hash_result (p : RawRun X) (h : Hash) :
    evalWithAnswerFn h (asHash p)=p.result h := by
  induction p with
  | done => rfl
  | ask q see next ih => exact ih (see (h q))

theorem world_result (p : RawRun X) (h : QueryImpl World Id) :
    evalWithAnswerFn h (asWorld p)=p.result (restrictHash h) := by
  induction p with
  | done => rfl
  | ask q see next ih => exact ih (see (h (.inr q)))

theorem hash_bill (p : RawRun X) (h : Hash) : FiniteTable.calls h (asHash p)=(p.queries h).length := by
  induction p with
  | done => rfl
  | ask q see next ih =>
    change 1+FiniteTable.calls h (asHash (next (see (h q))))=(q::(next (see (h q))).queries h).length
    rw [ih,List.length_cons,Nat.add_comm]

/-- Parent's own explicit counter on the real World query tree, for every
possible oracle, including repeated queries and failures. No private coins. -/
theorem counted_result (p : RawRun X) (h : QueryImpl World Id) (used : Nat) :
    evalWithAnswerFn h (FiniteTable.count (asWorld p) used)=
      (p.result (restrictHash h),used+(p.queries (restrictHash h)).length) := by
  induction p generalizing used with
  | done => rfl
  | ask q see next ih =>
    let t:=next (see (h (.inr q)))
    change evalWithAnswerFn h (FiniteTable.count (asWorld t) (used+1))=
      (t.result (restrictHash h),used+(_::_).length)
    rw [ih,List.length_cons];apply Prod.ext
    · rfl
    · change used+1+(t.queries (restrictHash h)).length=used+((t.queries (restrictHash h)).length+1)
      omega

-- The parent's eager-table program runs in ProbComp: coins may remain
-- arbitrary, while every hash row is answered purely by the sampled table.
theorem counted_pure_hash {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (fixed : Hash)
    (onHash : ∀q : Q, impl (.inr q)=pure (fixed q)) (p : RawRun X) (used : Nat) :
    simulateQ impl (FiniteTable.count (asWorld p) used)=
      pure (p.result fixed,used+(p.queries fixed).length) := by
  induction p generalizing used with
  | done => rfl
  | ask q see next ih =>
    change (impl (.inr q) >>= fun a=>simulateQ impl
      (FiniteTable.count (asWorld (next (see a))) (used+1)))=
      pure ((next (see (fixed q))).result fixed,
        used+((next (see (fixed q))).queries fixed).length.succ)
    rw [onHash,pure_bind,ih]
    have eq (n : Nat) : used+1+n=used+n.succ := by omega
    rw [eq]

theorem stopKey_counted (f : FixedHalves) (h : QueryImpl World Id) :
    evalWithAnswerFn h (FiniteTable.count (asWorld (stopKey f)) 0)=
      ((stopKey f).result (restrictHash h),((stopKey f).queries (restrictHash h)).length) := by
  simpa only [Nat.zero_add] using counted_result (stopKey f) h 0

theorem both_trial_bills (f : FixedHalves) (h : Hash) (j : Nat) :
    FiniteTable.calls h (asHash (leftTrial f j))=4 ∧ FiniteTable.calls h (asHash (rightTrial f j))=3 := by
  rw [hash_bill,hash_bill];exact trial_bills f j h

end ShrincsGolfCandidate.Enum15.Full.Match15
