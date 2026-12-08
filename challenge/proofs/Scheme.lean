prelude
import Components

/- High-level stateless scheme. The address type and the four path/digest
   functions are parameters. Verification takes only Public, pk, message and
   signature. Its theorem is algebraic correctness; no oracle simulation,
   instruction refinement, or unforgeability assumption is hidden in it. -/
namespace FixedSumScheme
open FixedSumComponents FixedSumPaths FixedSum29
attribute [local irreducible] FixedSum29.imageDecode
set_option maxRecDepth 2048

abbrev Node := Fin (2^128)
structure Path (n : Nat) where
  bits : List Bool
  size : bits.length = n
structure Location (K : Type) (n : Nat) where
  base : K
  route : Path n
structure Routes (K : Type) where
  forest : List (Location K 16)
  eight : forest.length = 8
  forestJoin : K
  lower : List (Location K 9)
  four : lower.length = 4
  top : Path 9

structure Public (K M : Type) where
  xchild : K → Bool → K
  xparent : K → Node → Node → Node
  step : K → Nat → Nat → Node → Node
  wpub : K → List Node → Node
  fchild : K → Bool → K
  fparent : K → Node → Node → Node
  fleaf : K → Node → Node
  fjoin : K → List Node → Node
  topAddress : K
  coordinates : Node → Node → M → Routes K

structure Secret (K M : Type) where
  wots : K → Nat → Node
  fors : K → Node
  nonce : M → Node

def signedW {K M : Type} (p : Public K M) (s : Secret K M) : Wots K Node :=
  ⟨s.wots,p.step,p.wpub⟩
def publicW {K M : Type} (p : Public K M) : Wots K Node :=
  ⟨fun _ _ => ⟨0,by decide⟩,p.step,p.wpub⟩

theorem finish_public {K M : Type} (p : Public K M) (s : Secret K M)
    (k : K) (i : Nat) (ds : List Nat) (xs : List Node) :
    finish (publicW p) k i ds xs=finish (signedW p s) k i ds xs := by
  induction ds generalizing i xs with
  | nil => cases xs <;> rfl
  | cons d ds ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [finish,ih]
      rfl

theorem xmss_public {K M : Type} (p : Public K M) (s : Secret K M)
    (a : Location K 9) (v : Node) (sig : XMSSOpening Node) :
    verifyXmss (publicW p) p.xparent p.xchild a.base a.route.bits v.val sig =
    verifyXmss (signedW p s) p.xparent p.xchild a.base a.route.bits v.val sig := by
  unfold verifyXmss
  cases imageDecode 29 337 v.val with
  | none => rfl
  | some ds => simp only [finish_public p s] <;> rfl

def subtree {K M : Type} (p : Public K M) (s : Secret K M) (a : K) : Node :=
  root p.xparent (build p.xchild (publicLeaf (signedW p s)) 9 a)
def keygen {K M : Type} (p : Public K M) (s : Secret K M) : Node := subtree p s p.topAddress

def signs {K M : Type} (p : Public K M) (s : Secret K M) :
    List (Location K 9) → Node → Option (List (XMSSOpening Node))
  | .nil, _ => some .nil
  | .cons a as, v =>
    match signXmss (signedW p s) p.xparent p.xchild a.base a.route.bits v.val with
    | none => none
    | some sig =>
      match signs p s as (subtree p s a.base) with
      | none => none
      | some ss => some (.cons sig ss)

def verifies {K M : Type} (p : Public K M) :
    List (Location K 9) → Node → List (XMSSOpening Node) → Option Node
  | .nil, v, .nil => some v
  | .cons a as, v, .cons sig ss =>
    match verifyXmss (publicW p) p.xparent p.xchild a.base a.route.bits v.val sig with
    | none => none
    | some x => verifies p as x ss
  | _, _, _ => none

def finalRoot {K M : Type} (p : Public K M) (s : Secret K M) :
    List (Location K 9) → Node → Node
  | .nil, v => v
  | .cons a as, _ => finalRoot p s as (subtree p s a.base)

theorem layers_complete {K M : Type} (p : Public K M) (s : Secret K M)
    (as : List (Location K 9)) (v : Node) :
    Exists (fun ss => signs p s as v=some ss ∧ verifies p as v ss=some (finalRoot p s as v)) := by
  induction as generalizing v with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | cons a as ih =>
    cases xmss_complete (signedW p s) p.xparent p.xchild a.base a.route.bits v.val v.isLt with
    | intro sig localOK =>
      have h := localOK.2
      rw [a.route.size] at h
      have vh := (xmss_public p s a v sig).trans h
      cases ih (subtree p s a.base) with
      | intro ss tail =>
        have make : signs p s (.cons a as) v=some (.cons sig ss) := by
          simp only [signs,localOK.1,tail.1]
        have check : verifies p (.cons a as) v (.cons sig ss)=some (finalRoot p s (.cons a as) v) := by
          simp only [verifies,vh,finalRoot]
          exact tail.2
        exact ⟨.cons sig ss,make,check⟩

def withTop {K : Type} : List (Location K 9) → Location K 9 → List (Location K 9)
  | .nil, top => .cons top .nil
  | .cons a as, top => .cons a (withTop as top)

theorem ends_at_top {K M : Type} (p : Public K M) (s : Secret K M) (as : List (Location K 9))
    (top : Path 9) (v : Node) :
    finalRoot p s (withTop as (.mk p.topAddress top)) v = keygen p s := by
  induction as generalizing v with
  | nil => rfl
  | cons a as ih => exact ih (subtree p s a.base)

def forestSigns {K M : Type} (p : Public K M) (s : Secret K M)
    (as : List (Location K 16)) : List (FORSOpening Node) :=
  as.map (fun a => signFors p.fparent p.fchild s.fors p.fleaf a.base a.route.bits)
def forestRoots {K M : Type} (p : Public K M) (s : Secret K M)
    (as : List (Location K 16)) : List Node :=
  as.map (fun a => root p.fparent (build p.fchild (fun u => p.fleaf u (s.fors u)) 16 a.base))

def forestVerifies {K M : Type} (p : Public K M) :
    List (Location K 16) → List (FORSOpening Node) → Option (List Node)
  | .nil, .nil => some .nil
  | .cons a as, .cons sig ss =>
    match verifyFors p.fparent p.fchild p.fleaf a.base a.route.bits sig, forestVerifies p as ss with
    | some v, some vs => some (List.cons v vs)
    | _, _ => none
  | _, _ => none

theorem forest_complete {K M : Type} (p : Public K M) (s : Secret K M) (as : List (Location K 16)) :
    forestVerifies p as (forestSigns p s as)=some (forestRoots p s as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change (match verifyFors p.fparent p.fchild p.fleaf a.base a.route.bits
       (signFors p.fparent p.fchild s.fors p.fleaf a.base a.route.bits),forestVerifies p as (forestSigns p s as) with
       | some v, some vs => some (List.cons v vs) | _, _ => none) = _
    rw [fors_complete,ih,a.route.size]
    rfl

structure Signature where
  nonce : Node
  forest : List (FORSOpening Node)
  layers : List (XMSSOpening Node)

def sign {K M : Type} (p : Public K M) (s : Secret K M) (m : M) : Option Signature :=
  let pk := keygen p s
  let R := s.nonce m
  let c := p.coordinates pk R m
  let v := p.fjoin c.forestJoin (forestRoots p s c.forest)
  match signs p s (withTop c.lower (.mk p.topAddress c.top)) v with
  | none => none
  | some xs => some ⟨R,forestSigns p s c.forest,xs⟩

def verifyRoot {K M : Type} (p : Public K M) (pk : Node) (m : M) (sig : Signature) : Option Node :=
  let c := p.coordinates pk sig.nonce m
  match forestVerifies p c.forest sig.forest with
  | none => none
  | some rs => verifies p (withTop c.lower (.mk p.topAddress c.top)) (p.fjoin c.forestJoin rs) sig.layers

/-- All messages for the same functions and secret. No property of the hash is
    required for algebraic correctness. Addresses/digest, path serialization
    and the RV machine still have to refine these mathematical functions. -/
theorem all_messages {K M : Type} (p : Public K M) (s : Secret K M) (m : M) :
    Exists (fun sig => sign p s m=some sig ∧ verifyRoot p (keygen p s) m sig=some (keygen p s)) := by
  let R := s.nonce m
  let c := p.coordinates (keygen p s) R m
  let v := p.fjoin c.forestJoin (forestRoots p s c.forest)
  cases layers_complete p s (withTop c.lower (.mk p.topAddress c.top)) v with
  | intro xs layerProof =>
    let sig : Signature := ⟨R,forestSigns p s c.forest,xs⟩
    have made : sign p s m = some sig := by
      change (match signs p s (withTop c.lower (.mk p.topAddress c.top)) v with
        | none => none | some ys => some (Signature.mk R (forestSigns p s c.forest) ys)) = _
      rw [layerProof.1]
    have read : verifyRoot p (keygen p s) m sig=some (keygen p s) := by
      change (match forestVerifies p c.forest (forestSigns p s c.forest) with
        | none => none | some rs => verifies p (withTop c.lower (.mk p.topAddress c.top)) (p.fjoin c.forestJoin rs) xs) = _
      rw [forest_complete]
      exact layerProof.2.trans (congrArg some (ends_at_top p s c.lower c.top v))
    exact ⟨sig,made,read⟩

end FixedSumScheme
#print axioms FixedSumScheme.xmss_public
#print axioms FixedSumScheme.layers_complete
#print axioms FixedSumScheme.forest_complete
#print axioms FixedSumScheme.all_messages
