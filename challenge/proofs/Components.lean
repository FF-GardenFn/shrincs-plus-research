prelude
import TableCodec
import Paths

/- Correctness of one complete WOTS, one addressed XMSS subtree and one FORS
   opening for arbitrary hash functions. An auth path is represented top-down
   here; the wire implementation stores it bottom-up and computes the labels
   from integer indices. That serialization and machine refinement are separate. -/
namespace FixedSumComponents
open FixedSum29 FixedSumPaths
attribute [local irreducible] FixedSum29.imageDecode
set_option maxRecDepth 2048

structure Wots (K X : Type) where
  start : K → Nat → X
  hash : K → Nat → Nat → X → X
  commit : K → List X → X

def ends {K X : Type} (w : Wots K X) (k : K) : Nat → Nat → List X
  | 0, _ => .nil
  | n+1, i => .cons (walk (w.hash k i) 0 (w.start k i) 24) (ends w k n (i+1))

def disclose {K X : Type} (w : Wots K X) (k : K) : Nat → List Nat → List X
  | _, .nil => .nil
  | i, .cons d ds => .cons (walk (w.hash k i) 0 (w.start k i) (24-d)) (disclose w k (i+1) ds)

def finish {K X : Type} (w : Wots K X) (k : K) : Nat → List Nat → List X → Option (List X)
  | _, .nil, .nil => some .nil
  | i, .cons d ds, .cons x xs =>
    match finish w k (i+1) ds xs with
    | none => none
    | some tail => some (.cons (walk (w.hash k i) (24-d) x d) tail)
  | _, _, _ => none

theorem whole_wots {K X : Type} (w : Wots K X) (k : K) (i : Nat)
    {n t : Nat} {ds : List Nat} (ok : Fits 25 n t ds) :
    finish w k i ds (disclose w k i ds) = some (ends w k n i) := by
  induction ok generalizing i with
  | nil => rfl
  | @cons n t d ds small _ ih =>
    simp only [disclose,finish,ends,ih,honest_chain (w.hash k i) (w.start k i) d (Nat.le_of_lt_succ small)]

def build {K X : Type} (child : K → Bool → K) (leaf : K → X) : Nat → K → Tree K X
  | 0, k => .leaf (leaf k)
  | n+1, k => .fork k (build child leaf n (child k false)) (build child leaf n (child k true))

def follow {K : Type} (child : K → Bool → K) : K → List Bool → K
  | k, .nil => k
  | k, .cons b bs => follow child (child k b) bs

def siblings {K X : Type} (H : K → X → X → X) (child : K → Bool → K)
    (leaf : K → X) : K → List Bool → List X
  | _, .nil => .nil
  | k, .cons b bs => .cons (root H (build child leaf bs.length (child k (!b)))) (siblings H child leaf (child k b) bs)

def authenticate {K X : Type} (H : K → X → X → X) (child : K → Bool → K) :
    K → List Bool → List X → X → Option X
  | _, .nil, .nil, x => some x
  | k, .cons b bs, .cons sib ss, x =>
    match authenticate H child (child k b) bs ss x with
    | none => none
    | some y => if b then some (H k sib y) else some (H k y sib)
  | _, _, _, _ => none

/-- Verifier receives siblings only. The selected address and the order of the
    two children at each node are derived from public path bits. -/
theorem address_path_correct {K X : Type} (H : K → X → X → X) (child : K → Bool → K)
    (leaf : K → X) (k : K) (bits : List Bool) :
    authenticate H child k bits (siblings H child leaf k bits) (leaf (follow child k bits)) =
      some (root H (build child leaf bits.length k)) := by
  induction bits generalizing k with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [authenticate,siblings,follow,ih] <;> rfl
    | true =>
      simp only [authenticate,siblings,follow,ih] <;> rfl

def publicLeaf {K X : Type} (w : Wots K X) (k : K) : X := w.commit k (ends w k 29 0)

structure XMSSOpening (X : Type) where
  chains : List X
  auth : List X

def signXmss {K X : Type} (w : Wots K X) (H : K → X → X → X) (child : K → Bool → K)
    (k : K) (bits : List Bool) (r : Nat) : Option (XMSSOpening X) :=
  match imageDecode 29 337 r with
  | none => none
  | some ds => some ⟨disclose w (follow child k bits) 0 ds, siblings H child (publicLeaf w) k bits⟩

def verifyXmss {K X : Type} (w : Wots K X) (H : K → X → X → X) (child : K → Bool → K)
    (k : K) (bits : List Bool) (r : Nat) (s : XMSSOpening X) : Option X :=
  match imageDecode 29 337 r with
  | none => none
  | some ds =>
    let address := follow child k bits
    match finish w address 0 ds s.chains with
    | none => none
    | some endpoints => authenticate H child k bits s.auth (w.commit address endpoints)

/-- In particular this holds at the scheme's exact height nine, for all possible
    child roots, without a hash restriction, rejection loop, or signer state. -/
theorem xmss_complete {K X : Type} (w : Wots K X) (H : K → X → X → X) (child : K → Bool → K)
    (k : K) (bits : List Bool) (r : Nat) (hr : r<2^128) :
    Exists (fun s => signXmss w H child k bits r = some s ∧ verifyXmss w H child k bits r s =
      some (root H (build child (publicLeaf w) bits.length k))) := by
  cases physical_codec r hr with
  | intro ds he =>
    have dsok := he.2.1
    have hs := he.1
    let addr := follow child k bits
    let sig : XMSSOpening X := ⟨disclose w addr 0 ds,siblings H child (publicLeaf w) k bits⟩
    have signed : signXmss w H child k bits r = some sig := by
      simp only [signXmss,hs,sig,addr]
    have verified : verifyXmss w H child k bits r sig =
        some (root H (build child (publicLeaf w) bits.length k)) := by
      simp only [verifyXmss,hs,sig]
      rw [whole_wots w addr 0 dsok]
      exact address_path_correct H child (publicLeaf w) k bits
    exact ⟨sig,signed,verified⟩

structure FORSOpening (X : Type) where
  secret : X
  auth : List X

def signFors {K X : Type} (H : K → X → X → X) (child : K → Bool → K)
    (secret : K → X) (leafHash : K → X → X) (k : K) (bits : List Bool) : FORSOpening X :=
  ⟨secret (follow child k bits), siblings H child (fun u => leafHash u (secret u)) k bits⟩

def verifyFors {K X : Type} (H : K → X → X → X) (child : K → Bool → K)
    (leafHash : K → X → X) (k : K) (bits : List Bool) (s : FORSOpening X) : Option X :=
  authenticate H child k bits s.auth (leafHash (follow child k bits) s.secret)

theorem fors_complete {K X : Type} (H : K → X → X → X) (child : K → Bool → K)
    (secret : K → X) (leafHash : K → X → X) (k : K) (bits : List Bool) :
    verifyFors H child leafHash k bits (signFors H child secret leafHash k bits) =
      some (root H (build child (fun u => leafHash u (secret u)) bits.length k)) :=
  address_path_correct H child _ k bits

end FixedSumComponents
#print axioms FixedSumComponents.whole_wots
#print axioms FixedSumComponents.address_path_correct
#print axioms FixedSumComponents.xmss_complete
#print axioms FixedSumComponents.fors_complete
