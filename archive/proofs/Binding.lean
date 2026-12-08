prelude
import Instance
import Paths

namespace FixedSum29

/-- A strict inequality at the same coordinate of the two lists. -/
inductive LessAt : List Nat → List Nat → Prop where
  | first {a b : Nat} {xs ys : List Nat} : a < b → LessAt (.cons a xs) (.cons b ys)
  | later {a b : Nat} {xs ys : List Nat} : LessAt xs ys → LessAt (.cons a xs) (.cons b ys)

theorem fits_length {w j t : Nat} {ds : List Nat} (h : Fits w j t ds) :
    ds.length = j := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem comparable_or_earlier (xs ys : List Nat) (h : xs.length = ys.length) :
    Advances xs ys ∨ LessAt ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inl Advances.nil
    | cons a ys => exact False.elim (Nat.noConfusion h)
  | cons a xs ih =>
    cases ys with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons b ys =>
      cases Nat.decLe a b with
      | isFalse hn => exact Or.inr (LessAt.first (Nat.lt_of_not_ge hn))
      | isTrue hab =>
        cases ih ys (Nat.succ.inj h) with
        | inl ht => exact Or.inl (Advances.cons hab ht)
        | inr em => exact Or.inr (LessAt.later em)

/-- Two distinct authenticated roots force a strictly longer remaining suffix
    on one coordinate. Equivalently that purported opening starts before the
    earlier disclosed prefix position. -/
theorem earlier_coordinate {r s : Nat} (hr : r<2^128) (hs : s<2^128) (n : r≠s)
    {xs ys : List Nat} (hx : decode 25 29 337 r=some xs) (hy : decode 25 29 337 s=some ys) :
    LessAt xs ys := by
  cases full_codec r hr with
  | intro xr fx =>
    cases full_codec s hs with
    | intro yr fy =>
      have ex := Option.some.inj (hx.symm.trans fx.1)
      have ey := Option.some.inj (hy.symm.trans fy.1)
      cases ex; cases ey
      have hl := (fits_length fy.2.1).trans (fits_length fx.2.1).symm
      cases comparable_or_earlier ys xs hl with
      | inl hf => exact False.elim (root_antichain hs hr (fun h => n h.symm) hy hx hf)
      | inr found => exact found

end FixedSum29
namespace FixedSumPaths

/-- Once two different nodes agree after the same addressed chain suffix, at
    some step that address had two different inputs with the same output. -/
theorem chain_binding {X : Type} [DecidableEq X] (H : Nat → X → X)
    (offset n : Nat) (x y : X) (ne : x≠y) (hit : walk H offset x n = walk H offset y n) :
    Exists (fun i => i<n ∧ walk H offset x i ≠ walk H offset y i ∧
      H (offset+i) (walk H offset x i) = H (offset+i) (walk H offset y i)) := by
  induction n with
  | zero => exact False.elim (ne hit)
  | succ n ih =>
    cases decEq (walk H offset x n) (walk H offset y n) with
    | isFalse h => exact ⟨n,Nat.lt_succ_self n,h,hit⟩
    | isTrue h =>
      cases ih h with
      | intro i eq => exact ⟨i,Nat.lt_trans eq.1 (Nat.lt_succ_self n),eq.2⟩

/-- Frames in two openings have the same public addresses and turns. -/
inductive SameRoute {K X : Type} : List (Frame K X) → List (Frame K X) → Prop where
  | nil : SameRoute .nil .nil
  | cons {xs ys : List (Frame K X)} (k : K) (b : Bool) (s t : X) : SameRoute xs ys →
      SameRoute (.cons ⟨k,b,s⟩ xs) (.cons ⟨k,b,t⟩ ys)

inductive OnRoute {K X : Type} (k : K) : List (Frame K X) → Prop where
  | head (b : Bool) (s : X) (xs : List (Frame K X)) : OnRoute k (.cons ⟨k,b,s⟩ xs)
  | tail (f : Frame K X) {xs : List (Frame K X)} : OnRoute k xs → OnRoute k (.cons f xs)

def CollisionOn {K X : Type} (H : K → X → X → X) (fs : List (Frame K X)) :=
  Exists (fun k => OnRoute k fs ∧ Exists (fun a => Exists (fun b => Exists (fun c => Exists (fun d =>
    (a≠c ∨ b≠d) ∧ H k a b = H k c d)))))

theorem carry_collision {K X : Type} {H : K → X → X → X} {xs : List (Frame K X)}
    (f : Frame K X) (h : CollisionOn H xs) : CollisionOn H (.cons f xs) := by
  cases h with
  | intro k e => exact ⟨k,OnRoute.tail f e.1,e.2⟩

/-- Deterministic binding alternative on a fixed path. This produces the
    addressed collision witness from the trace; it does not bound its probability. -/
theorem path_binding {K X : Type} [DecidableEq X] (H : K → X → X → X)
    (x y : X) {fs gs : List (Frame K X)} (route : SameRoute fs gs)
    (hit : recover H x fs = recover H y gs) : (x=y ∧ fs=gs) ∨ CollisionOn H fs := by
  induction route with
  | nil => exact Or.inl ⟨hit,rfl⟩
  | @cons xs ys k b s t same ih =>
    cases decEq (recover H x xs) (recover H y ys) with
    | isFalse hn =>
      cases b with
      | false => exact Or.inr ⟨k,OnRoute.head _ _ _,_,_,_,_,Or.inl hn,hit⟩
      | true => exact Or.inr ⟨k,OnRoute.head _ _ _,_,_,_,_,Or.inr hn,hit⟩
    | isTrue he =>
      cases decEq s t with
      | isFalse hn =>
        cases b with
        | false => exact Or.inr ⟨k,OnRoute.head _ _ _,_,_,_,_,Or.inr hn,hit⟩
        | true => exact Or.inr ⟨k,OnRoute.head _ _ _,_,_,_,_,Or.inl hn,hit⟩
      | isTrue st =>
        cases ih he with
        | inr collision => exact Or.inr (carry_collision _ collision)
        | inl both =>
          cases st
          exact Or.inl ⟨both.1,congrArg (List.cons ⟨k,b,s⟩) both.2⟩

/-- At one fixed forest address, changing the selected leaf in any participating
    FORS tree never changes the ordered root list committed by the WOTS leaf. -/
def openRoots {K X : Type} (H : K → X → X → X) :
    List (Tree K X) → List (List Bool) → List X
  | .nil, _ => .nil
  | .cons t ts, .nil => .cons (root H t) (openRoots H ts .nil)
  | .cons t ts, .cons p ps =>
      .cons (recover H (openPath H t p).1 (openPath H t p).2) (openRoots H ts ps)

theorem honest_forest {K X : Type} (H : K → X → X → X)
    (trees : List (Tree K X)) (choices : List (List Bool)) :
    openRoots H trees choices=trees.map (root H) := by
  induction trees generalizing choices with
  | nil => rfl
  | cons t ts ih =>
    cases choices with
    | nil => exact congrArg (List.cons (root H t)) (ih .nil)
    | cons p ps =>
      change List.cons (recover H (openPath H t p).1 (openPath H t p).2) (openRoots H ts ps) = _
      rw [honest_path,ih]
      rfl

end FixedSumPaths
#print axioms FixedSum29.earlier_coordinate
#print axioms FixedSumPaths.chain_binding
#print axioms FixedSumPaths.path_binding
#print axioms FixedSumPaths.honest_forest
