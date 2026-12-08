import ShrincsGolf.Statements
import ShrincsGolfCandidate.Wct5.Scheme

namespace ShrincsGolfCandidate.CounterRank
open ShrincsGolf OracleComp ShrincsGolfCandidate.Wct5.Scheme

def stageCharge42 (p : Program) (out : Option PublicKey) (k s : Nat) : Nat :=
  if p=.keygen then k else if out.isSome then s else 0

/-- Even a *late rejected* signature retains its full sign charge. Only a failed
key generation prevents stage two from running. Subsequent verification cannot
change either of these two coordinates at a fixed random function. -/
theorem before_verify42 (sub : Submission) (h : Hash) (sk : SecretKey) (m : Message)
    (p : Program) (hp : p≠.verify) :
    (evalWithAnswerFn h (sub.honest sk m)).compressions p =
      stageCharge42 p (evalWithAnswerFn h (sub.run .keygen sk)).output
        (evalWithAnswerFn h (sub.run .keygen sk)).compressions
        (evalWithAnswerFn h (sub.run .sign (sk,m))).compressions := by
  unfold stageCharge42
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hk : evalWithAnswerFn h (sub.run .keygen sk)=k
  rcases k with ⟨(_ | pk),kc,kb⟩
  · cases p <;> simp_all [evalWithAnswerFn_pure,Function.update,Option.isSome]
  · dsimp only
    rw [evalWithAnswerFn_bind]
    generalize hs : evalWithAnswerFn h (sub.run .sign (sk,m))=s
    rcases s with ⟨(_ | sig),sc,sb⟩
    · cases p <;> simp_all [evalWithAnswerFn_pure,Function.update,Option.isSome]
    · dsimp only
      rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure]
      cases p <;> simp_all [Function.update,Option.isSome]

theorem budget_coordinates42 (small big : Submission) (h : Hash) (sk : SecretKey) (m : Message)
    (kg : (evalWithAnswerFn h (small.run .keygen sk)).output =
          (evalWithAnswerFn h (big.run .keygen sk)).output)
    (kc : (evalWithAnswerFn h (small.run .keygen sk)).compressions =
          (evalWithAnswerFn h (big.run .keygen sk)).compressions)
    (sc : (evalWithAnswerFn h (small.run .sign (sk,m))).compressions =
          (evalWithAnswerFn h (big.run .sign (sk,m))).compressions)
    (p : Program) (hp : p≠.verify) :
    (evalWithAnswerFn h (small.honest sk m)).compressions p =
    (evalWithAnswerFn h (big.honest sk m)).compressions p := by
  rw [before_verify42 small h sk m p hp,before_verify42 big h sk m p hp,kg,kc,sc]

theorem honest_success42 (sub : Submission) (h : Hash) (sk : SecretKey) (m : Message)
    (pk : PublicKey) (sig : Bytes sub.sizes.signature)
    (kg : (evalWithAnswerFn h (sub.run .keygen sk)).output=some pk)
    (sg : (evalWithAnswerFn h (sub.run .sign (sk,m))).output=some sig)
    (vr : (evalWithAnswerFn h (sub.run .verify (m,pk,sig))).output=some ()) :
    (evalWithAnswerFn h (sub.honest sk m)).success=true := by
  simp only [Submission.honest,evalWithAnswerFn_bind,kg,sg,evalWithAnswerFn_pure]
  exact congrArg Option.isSome vr

def all42 (ms : List Message) (run : Message → OracleComp HashSpec HonestResult) :
    OracleComp HashSpec Bool := do
  let mut ok := true
  for m in ms do
    let r ← run m
    ok := ok && r.success
  return ok

theorem all_fixed42 (ms : List Message) (run : Message → OracleComp HashSpec HonestResult) (h : Hash)
    (good : ∀ m, (evalWithAnswerFn h (run m)).success=true) :
    evalWithAnswerFn h (all42 ms run)=true := by
  have go : ∀ xs : List Message, evalWithAnswerFn h
      (forIn xs true fun m b => do let r ← run m; pure (.yield (b && r.success))) = true := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure,good]
      exact ih
  unfold all42
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  exact go ms

end ShrincsGolfCandidate.CounterRank
