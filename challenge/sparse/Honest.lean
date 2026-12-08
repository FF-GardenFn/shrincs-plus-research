prelude
import SparseWire
import PackedFirst
import PackedTransfer

namespace SparseRecovery
open SparseWire
def counterBit (n k : Nat) : Bool := decide (n / 2^k % 2=1)
abbrev Original := Word (8*4228)
abbrev Compact := Word (8*4226)

/-- Public reconstruction given the transmitted 21-bit high counter and the original PoW predicate.
    Both may depend on the message and public signature. The winning reply is charged, including
    when the original verifier checks the same digest again. -/
def recoverWire (good : Nat → Bool) (high : Nat) (x : Compact) : Option Original :=
  (PackedFirst.scan good 32 (32*high)).map fun c => D x (fun k => counterBit c k)

/-- For every fixed oracle and every message, a genuine first hit in the signer's scan is
    recovered. The hypotheses identify the signer's concrete bounded wire and counter fields;
    there is no assumption that a bucket contains only one successful counter. -/
theorem original_returned (good : Nat → Bool) (high low : Nat) (y : Original)
    (first : PackedFirst.scan good 40400000 0=some (32*high+low)) (n : low<32)
    (smallY : small (atBit y))
    (field : ∀ k, k<5 → counterBit (32*high+low) k=lowBits (atBit y) k) :
    recoverWire good high (E y)=some y := by
  have found := PackedFirst.recover_parts good 40400000 high low 32 first n
  unfold recoverWire;rw [found]
  exact congrArg some (D_E y _ smallY field)

/-- On every compact input, including out-of-cutoff high buckets, successful recovery
    re-encodes to the submitted bits. No honest-signing assumption is used. -/
theorem reencode (good : Nat → Bool) (b : Nat) (x : Compact) (y : Original)
    (ok : recoverWire good b x=some y) : E y=x := by
  unfold recoverWire at ok
  cases s : PackedFirst.scan good 32 (32*b) with
  | none => rw [s] at ok;cases ok
  | some c =>
    rw [s] at ok
    have eq : D x (fun k => counterBit c k)=y := Option.some.inj ok
    exact eq ▸ E_D x (fun k => counterBit c k)

/-- Lift strong freshness in the concrete sparse representation; a message may already occur. -/
theorem concrete_fresh {M : Type} (good : Nat → Bool) (b : Nat) (m : M) (x : Compact)
    (y : Original) (log : PackedTransfer.Log M Original) (ok : recoverWire good b x=some y)
    (f : ¬ PackedTransfer.Was m x (PackedTransfer.entries E log)) : ¬PackedTransfer.Was m y log :=
  PackedTransfer.strong_fresh E m y x log (reencode good b x y ok) f
end SparseRecovery
#print axioms SparseRecovery.original_returned
#print axioms SparseRecovery.reencode
#print axioms SparseRecovery.concrete_fresh
