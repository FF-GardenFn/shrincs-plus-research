prelude
import Scheme

namespace FixedSumScheme
open FixedSumComponents FixedSum29
attribute [local irreducible] FixedSum29.imageDecode
set_option maxRecDepth 2048

theorem siblings_count {K X : Type} (h : K → X → X → X) (child : K → Bool → K) (leaf : K → X)
    (a : K) (bits : List Bool) : (siblings h child leaf a bits).length=bits.length := by
  induction bits generalizing a with
  | nil => rfl
  | cons b bs ih => exact congrArg Nat.succ (ih (child a b))

theorem disclosed_count {K X : Type} (h : Wots K X) (a : K) (i : Nat) (ds : List Nat) :
    (disclose h a i ds).length=ds.length := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih => exact congrArg Nat.succ (ih (i+1))

theorem fit_count {w j t : Nat} {ds : List Nat} (h : Fits w j t ds) : ds.length=j := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def fNodes : List (FORSOpening Node) → Nat
  | .nil => 0
  | .cons s ss => 1+s.auth.length+fNodes ss
def xNodes : List (XMSSOpening Node) → Nat
  | .nil => 0
  | .cons s ss => s.chains.length+s.auth.length+xNodes ss
def signatureBytes (s : Signature) : Nat := 16*(1+fNodes s.forest+xNodes s.layers)

theorem forest_size {K M : Type} (p : Public K M) (s : Secret K M) (as : List (Location K 16)) :
    fNodes (forestSigns p s as)=17*as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change 1+(siblings p.fparent p.fchild (fun u => p.fleaf u (s.fors u)) a.base a.route.bits).length +
      fNodes (forestSigns p s as)=17*(as.length+1)
    rw [siblings_count,a.route.size,ih,Nat.mul_succ,Nat.add_comm 17]

theorem xmss_size {K M : Type} (p : Public K M) (s : Secret K M)
    (a : Location K 9) (v : Node) (sig : XMSSOpening Node)
    (hs : signXmss (signedW p s) p.xparent p.xchild a.base a.route.bits v.val=some sig) :
    sig.chains.length=29 ∧ sig.auth.length=9 := by
  cases physical_codec v.val v.isLt with
  | intro ds e =>
    simp only [signXmss,e.1] at hs
    have eq := Option.some.inj hs
    cases eq
    exact ⟨(disclosed_count _ _ _ _).trans (fit_count e.2.1),(siblings_count _ _ _ _ _).trans a.route.size⟩

theorem layers_size {K M : Type} (p : Public K M) (s : Secret K M) (as : List (Location K 9))
    (v : Node) (ss : List (XMSSOpening Node)) (hs : signs p s as v=some ss) :
    xNodes ss=38*as.length := by
  induction as generalizing v ss with
  | nil =>
    have eq := Option.some.inj hs
    cases eq; rfl
  | cons a as ih =>
    cases h : signXmss (signedW p s) p.xparent p.xchild a.base a.route.bits v.val with
    | none => simp only [signs,h] at hs; cases hs
    | some sg =>
      cases tail : signs p s as (subtree p s a.base) with
      | none => simp only [signs,h,tail] at hs; cases hs
      | some rest =>
        simp only [signs,h,tail] at hs
        have eq := Option.some.inj hs
        cases eq
        have loc := xmss_size p s a v sg h
        change sg.chains.length+sg.auth.length+xNodes rest=38*(as.length+1)
        rw [loc.1,loc.2,ih _ _ tail,Nat.mul_succ,Nat.add_comm 38]

theorem withTop_length {K : Type} (ls : List (Location K 9)) (a : Location K 9) :
    (withTop ls a).length=ls.length+1 := by
  induction ls with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

/-- All successful outputs have exactly the advertised number of 16-byte nodes.
    No probabilistic argument or shape assumption on a produced signature. -/
theorem exact_signed_bytes {K M : Type} (p : Public K M) (s : Secret K M) (m : M)
    (sig : Signature) (made : sign p s m=some sig) : signatureBytes sig=5232 := by
  let R := s.nonce m
  let c := p.coordinates (keygen p s) R m
  let v := p.fjoin c.forestJoin (forestRoots p s c.forest)
  let as := withTop c.lower (.mk p.topAddress c.top)
  change (match signs p s as v with
    | none => none | some ys => some (Signature.mk R (forestSigns p s c.forest) ys))=some sig at made
  cases h : signs p s as v with
  | none => rw [h] at made; cases made
  | some ys =>
    rw [h] at made
    have eq := Option.some.inj made
    cases eq
    change 16*(1+fNodes (forestSigns p s c.forest)+xNodes ys)=5232
    have n : as.length=5 := (withTop_length _ _).trans (congrArg Nat.succ c.four)
    rw [forest_size,c.eight,layers_size p s as v ys h,n]

end FixedSumScheme
#print axioms FixedSumScheme.xmss_size
#print axioms FixedSumScheme.layers_size
#print axioms FixedSumScheme.exact_signed_bytes
