prelude
import ShrincsGolfCandidate.Sparse.Fields
import PackedFirst

/- Narrow, local fixed-answer interpretation, for checking the same bridge source on a
   small installation. No distribution, room guarantee, or certificate is postulated.
   The full build uses VCVio and never imports this projection. -/
namespace ShrincsGolf
abbrev Bytes (n : Nat) := BitVec (8*n)
abbrev Message := Bytes 32
inductive Frame where
  | hmsg (c : Bytes 4) (m : Message) (r : Bytes 17)
  | wots (l : Fin 5) (t leaf : Nat) (root : Bytes 16) (c : Bytes 3)
abbrev Hash := Frame → BitVec 256
def HashSpec : Unit := ()
end ShrincsGolf
structure OracleComp (s : Unit) (α : Type) where
  run : ShrincsGolf.Hash → α
instance (s : Unit) : Monad (OracleComp s) where
  pure x := ⟨fun _ => x⟩
  bind p f := ⟨fun H => (f (p.run H)).run H⟩
namespace OracleComp
def evalWithAnswerFn (H : ShrincsGolf.Hash) (p : OracleComp ShrincsGolf.HashSpec α) : α := p.run H
theorem evalWithAnswerFn_bind (H : ShrincsGolf.Hash) (p : OracleComp ShrincsGolf.HashSpec α)
    (f : α → OracleComp ShrincsGolf.HashSpec β) :
    evalWithAnswerFn H (p >>= f) = evalWithAnswerFn H (f (evalWithAnswerFn H p)) := rfl
theorem evalWithAnswerFn_pure (H : ShrincsGolf.Hash) (x : α) :
    evalWithAnswerFn H (pure x) = x := rfl
end OracleComp
namespace ShrincsGolfCandidate.W2.Spec
open ShrincsGolf OracleComp
def hashHmsg (c : Bytes 4) (m : Message) (r : Bytes 17) : OracleComp HashSpec (BitVec 256) :=
  ⟨fun H => H (.hmsg c m r)⟩
def hashDigestC (l : Fin 5) (t leaf : Nat) (root : Bytes 16) (c : Bytes 3) : OracleComp HashSpec (BitVec 256) :=
  ⟨fun H => H (.wots l t leaf root c)⟩
def powGood (d : BitVec 256) : Bool := decide (d.toNat % 2^24 < 150)
def digitSum (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => digitSum w n + w / 2^(if n<10 then 6*n else 64+6*(n-10)) % 64
def wotsDigestGood (d : BitVec 256) : Bool :=
  decide (d.toNat / 2^60 %16 =0 ∧ d.toNat / 2^124 %16 =0 ∧ digitSum d.toNat 20=660)
