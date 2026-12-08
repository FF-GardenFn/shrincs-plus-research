import ShrincsGolf.Statements
import ShrincsGolfCandidate.WctCompact.Leaves

namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf OracleSpec OracleComp

abbrev Meter (α : Type) := Option α × Nat
def observed {α : Type} (r : RunResult α) : Meter α := (r.output,r.compressions)
def packedMeter (r : Meter (Bytes 3599)) : Meter (Bytes 3598) := (r.1.map pack,r.2)

/-- Same three charge updates and early returns as Submission.honest. Ordinary cycles never
enter HonestResult: they have their own separate worst-case certificate fields. -/
def honestMeters {n : Nat} (kg : OracleComp HashSpec (Meter PublicKey))
    (sg : OracleComp HashSpec (Meter (Bytes n)))
    (vr : PublicKey → Bytes n → OracleComp HashSpec (Meter Unit)) : OracleComp HashSpec HonestResult := do
  let mut charges : Program → Nat := fun _ => 0
  let k ← kg
  charges := Function.update charges .keygen k.2
  let some pk := k.1 | return {success:=false,compressions:=charges}
  let s ← sg
  charges := Function.update charges .sign s.2
  let some y := s.1 | return {success:=false,compressions:=charges}
  let v ← vr pk y
  charges := Function.update charges .verify v.2
  return {success:=v.1.isSome,compressions:=charges}

def honestRows {n : Nat} (kg : OracleComp HashSpec (RunResult PublicKey))
    (sg : OracleComp HashSpec (RunResult (Bytes n)))
    (vr : PublicKey → Bytes n → OracleComp HashSpec (RunResult Unit)) : OracleComp HashSpec HonestResult := do
  let mut charges : Program → Nat := fun _ => 0
  let k ← kg
  charges := Function.update charges .keygen k.compressions
  let some pk := k.output | return {success:=false,compressions:=charges}
  let s ← sg
  charges := Function.update charges .sign s.compressions
  let some y := s.output | return {success:=false,compressions:=charges}
  let v ← vr pk y
  charges := Function.update charges .verify v.compressions
  return {success:=v.output.isSome,compressions:=charges}

theorem rows_meters {n : Nat} (kg : OracleComp HashSpec (RunResult PublicKey))
    (sg : OracleComp HashSpec (RunResult (Bytes n)))
    (vr : PublicKey → Bytes n → OracleComp HashSpec (RunResult Unit)) :
    honestRows kg sg vr=honestMeters (observed <$> kg) (observed <$> sg)
      (fun pk x => observed <$> vr pk x) := by
  unfold honestRows honestMeters
  simp only [bind_map_left,observed]

theorem honest_observed (sub : Submission) (sk : SecretKey) (msg : Message) :
    sub.honest sk msg = honestMeters (observed <$> sub.run .keygen sk)
      (observed <$> sub.run .sign (sk,msg)) (fun pk x => observed <$> sub.run .verify (msg,pk,x)) :=
  by
    calc
      _ = honestRows (sub.run .keygen sk) (sub.run .sign (sk,msg))
          (fun pk x => sub.run .verify (msg,pk,x)) := by
        unfold Submission.honest honestRows
        apply congrArg (fun k => sub.run .keygen sk >>= k)
        funext k
        cases k.output with
        | none => dsimp only
        | some pk =>
          dsimp only
          apply congrArg (fun k => sub.run .sign (sk,msg) >>= k)
          funext s
          cases s.output <;> rfl
      _ = _ := rows_meters _ _ _

/-- Exact equality of the whole honest experiment, even when keygen or signing fails.
The signer can record any number of compressions and the verifier any data-dependent charge. -/
theorem honest_meter_transfer (kg : OracleComp HashSpec (Meter PublicKey))
    (sg : OracleComp HashSpec (Meter (Bytes 3599)))
    (vr : PublicKey → Bytes 3599 → OracleComp HashSpec (Meter Unit))
    (canonical : leaves sg (fun r => inWire r.1)) :
    honestMeters kg (packedMeter <$> sg) (fun pk x => vr pk (expand x)) = honestMeters kg sg vr := by
  unfold honestMeters
  apply congrArg (fun k => kg >>= k)
  funext r
  rcases r with ⟨(_ | pk),charges⟩
  · rfl
  · dsimp only
    rw [bind_map_left]
    apply bind_with_leaves
    apply leaves_mono _ canonical
    rintro ⟨(_ | y),signCharge⟩ good
    · rfl
    · dsimp [packedMeter]
      rw [expand_pack y good]

/-- A finite list of messages is one shared oracle computation, including if it repeats
messages. The organizer uses this same fold on the full 2^256-message list. -/
def allHonest (messages : List Message) (f : Message → OracleComp HashSpec HonestResult) :
    OracleComp HashSpec Bool := do
  let mut ok := true
  for m in messages do
    let r ← f m
    ok := ok && r.success
  return ok

theorem all_honest_congr (messages : List Message) (f g : Message → OracleComp HashSpec HonestResult)
    (eq : ∀ m, f m=g m) : allHonest messages f=allHonest messages g :=
  congrArg (allHonest messages) (funext eq)

/-- Actual challenge completeness and concentration, using the original shared random oracle. -/
theorem every_message_from_honest (little big : Submission) (sk : SecretKey)
    (h : ∀ m, little.honest sk m=big.honest sk m) :
    little.everyMessageSucceeds sk=big.everyMessageSucceeds sk :=
  all_honest_congr (Finset.univ : Finset Message).toList _ _ h

theorem completeness_from_honest (little big : Submission)
    (h : ∀ sk m, little.honest sk m=big.honest sk m) (ok : big.Completeness) : little.Completeness := by
  intro sk
  rw [every_message_from_honest little big sk (h sk)]
  exact ok sk

theorem budgets_from_honest (little big : Submission)
    (h : ∀ sk m, little.honest sk m=big.honest sk m) (ok : big.CompressionBudgets) :
    little.CompressionBudgets := by
  have hh : little.honest=big.honest := funext fun sk => funext (h sk)
  unfold Submission.CompressionBudgets
  rw [hh]
  exact ok

end ShrincsGolfCandidate.WctCompact
