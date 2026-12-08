import ShrincsGolfCandidate.WctCompact.Fields
import ShrincsGolfCandidate.Wct5.Scheme

namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf OracleSpec OracleComp ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Codebook ShrincsGolfCandidate.Wct5.Wire

/-- Predicate holds on every possible terminal answer, even on histories that are inconsistent
with a fixed random oracle. Non-selected query branches are not evaluated by a real signer. -/
def leaves {I α : Type} {W : OracleSpec.{0,0} I} : OracleComp W α → (α → Prop) → Prop
  | .pure a, P => P a
  | .liftBind _ k, P => ∀ u, leaves (k u) P

theorem leaves_bind {I α β : Type} {W : OracleSpec.{0,0} I} (p : OracleComp W α)
    (k : α → OracleComp W β) (P : β → Prop) :
    leaves (p >>= k) P ↔ leaves p (fun x => leaves (k x) P) := by
  induction p using PFunctor.FreeM.induction with
  | pure a => rfl
  | lift_bind q r ih => exact forall_congr' ih

theorem leaves_mono {I α : Type} {W : OracleSpec.{0,0} I} (p : OracleComp W α)
    {P Q : α → Prop} (h : leaves p P) (f : ∀ x, P x → Q x) : leaves p Q := by
  induction p using PFunctor.FreeM.induction with
  | pure a => exact f a h
  | lift_bind q r ih => exact fun a => ih a (h a)

theorem leaves_all {I α : Type} {W : OracleSpec.{0,0} I} (p : OracleComp W α) (P : α → Prop)
    (h : ∀ x, P x) : leaves p P := by
  induction p using PFunctor.FreeM.induction with
  | pure a => exact h a
  | lift_bind q r ih => exact ih

theorem bind_with_leaves {I α β : Type} {W : OracleSpec.{0,0} I} (p : OracleComp W α)
    (f g : α → OracleComp W β) (h : leaves p (fun a => f a=g a)) : (p >>= f)=(p >>= g) := by
  induction p using PFunctor.FreeM.induction with
  | pure a => exact h
  | lift_bind q next ih => exact congrArg (PFunctor.FreeM.liftBind q) (funext (fun u => ih u (h u)))

def counterOK {β : Type} (start fuel : Nat) : Option (Nat × β) → Prop
  | none => True
  | some (n,_) => start≤n ∧ n<start+fuel

theorem search_leaves {β : Type} (qs : Nat → Query) (dec : BitVec 256 → Option β) (fuel start : Nat) :
    leaves (searchLoop qs dec fuel start) (counterOK start fuel) := by
  induction fuel generalizing start with
  | zero => trivial
  | succ n ih =>
    rw [searchLoop,leaves_bind]
    apply leaves_all
    intro ans
    cases hd : dec ans with
    | some x => change start≤start ∧ start<start+(n+1); omega
    | none =>
      apply leaves_mono _ (ih (start+1))
      rintro (_ | ⟨ctr,v⟩) good
      · trivial
      · change start+1≤ctr ∧ ctr<start+1+n at good
        change start≤ctr ∧ ctr<start+(n+1)
        omega

def inWire : Option (Bytes S_BYTES) → Prop
  | none => True
  | some y => Domain y

attribute [local irreducible] searchLoop signWctLoop signHtLoop encodeSig

theorem signed_leaves (sk : SecretKey) (msg : Message) : leaves (signIdeal (sk,msg)) inWire := by
  unfold signIdeal
  apply (leaves_bind _ _ _).mpr
  apply leaves_all
  intro ra
  apply (leaves_bind _ _ _).mpr
  apply leaves_mono _ (search_leaves _ _ M_FTS 0)
  rintro (_ | ⟨ctr,pos,coords⟩) good
  · trivial
  · change 0≤ctr ∧ ctr<0+M_FTS at good
    apply (leaves_bind _ _ _).mpr
    apply leaves_all
    rintro ⟨roots,nodes⟩
    apply (leaves_bind _ _ _).mpr
    apply leaves_all
    intro fa
    apply (leaves_bind _ _ _).mpr
    apply leaves_all
    rintro (_ | ⟨outNodes,outCtrs⟩)
    · trivial
    · apply honest_fields _ ctr (by simpa only [Nat.zero_add] using good.2) rfl

/-- Exact equality of hash-query trees, for arbitrary continuations, including failure.
In particular, honest verification of the expanded compact signature has the same effects,
same queries in order and same terminal answer as honest verification of the original. -/
theorem sign_then_expand {α : Type} (sk : SecretKey) (msg : Message)
    (k : Option (Bytes S_BYTES) → OracleComp HashSpec α) :
    (signIdeal (sk,msg) >>= fun y => k ((y.map pack).map expand)) =
      (signIdeal (sk,msg) >>= k) := by
  apply bind_with_leaves
  apply leaves_mono _ (signed_leaves sk msg)
  rintro (_ | y) hy
  · rfl
  · change k (some (expand (pack y)))=k (some y)
    rw [expand_pack y hy]

end ShrincsGolfCandidate.WctCompact
