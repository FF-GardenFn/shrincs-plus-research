import ShrincsGolfCandidate.Sparse.Wire
import ShrincsGolfCandidate.W2.Spec.Scheme
import ShrincsGolfCandidate.W2.Sec.Game

/- Concrete organizer-type specification; this file does not export a Certificate. -/
namespace ShrincsGolfCandidate.Sparse
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.W2.Spec
abbrev SIZES : Sizes := ⟨4226⟩

def scan (m : Message) (r : Bytes 17) : Nat → Nat → OracleComp HashSpec (Option Nat)
  | 0, _ => pure none
  | fuel+1,c => do
      let d ← hashHmsg (BitVec.ofNat 32 c) m r
      if powGood d then return some c else scan m r fuel (c+1)

def decode (m : Message) (x : Bytes 4226) : OracleComp HashSpec (Option (Bytes 4228)) := do
  let r := x.extractLsb' 0 136
  let b := ((fill x 0#5).extractLsb' 136 32).toNat
  let c ← scan m r 32 b
  return c.map (fun n => fill x (BitVec.ofNat 5 n))

def scheme : ShrincsGolfCandidate.W2.Sec.Game.SpecScheme SIZES where
  keygen := fun sk => TraceResult.output <$> keygenTrace sk
  sign := fun sk m => (fun t => t.output.map pack) <$> signTrace sk m
  verify := fun m pk x => do
    let some y ← decode m x | return none
    TraceResult.output <$> verifyTrace m pk y

/-- An old-game adversary can perform the *same* final decoder through paid World queries. -/
def signingForward : QueryImpl (SigningSpec SIZES) (OracleComp (World + SigningSpec W2_SIZES)) :=
  fun m => do
    let y : Option (Bytes 4228) ← query (.inr m)
    return y.map pack
def reducedAdversary (a : Adversary SIZES) : Adversary W2_SIZES := fun pk => do
  let proposed ← simulateQ
    (QueryImpl.ofLift World (OracleComp (World + SigningSpec W2_SIZES)) + signingForward) (a pk)
  let some f := proposed | return none
  let y ← liftM (liftM (decode f.message f.signature) : OracleComp World _)
  return y.map fun s => ⟨f.message, s⟩

end ShrincsGolfCandidate.Sparse
