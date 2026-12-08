prelude
import Init.Data.Nat.Basic

/- A finite product of arbitrary oracle slices and independent spare answers.
   Swapping the honest coordinate within each slice is an explicit bijection,
   even when its payload depends on all earlier honest answers. Instantiating
   this bijection with FixedSum29's full addressed graph and VCV-io is separate. -/
namespace FixedSumPlanted

structure Row (K A V : Type) where
  header : K
  table : A → V
  extra : V

def overwrite {A V : Type} [DecidableEq A] (f : A → V) (a : A) (v : V) (x : A) : V :=
  if x=a then v else f x

def swap {K A V : Type} [DecidableEq A] (a : A) (r : Row K A V) : Row K A V :=
  ⟨r.header,overwrite r.table a r.extra,r.table a⟩

theorem swap_twice {K A V : Type} [DecidableEq A] (a : A) (r : Row K A V) :
    swap a (swap a r)=r := by
  cases r with
  | mk h t e =>
    have cell : overwrite (overwrite t a e) a (t a) = t := by
      apply funext
      intro x
      cases decEq x a with
      | isTrue hx => simp [overwrite,hx]
      | isFalse hx => simp [overwrite,hx]
    change Row.mk h (overwrite (overwrite t a e) a (t a)) (overwrite t a e a) = Row.mk h t e
    rw [cell]
    simp [overwrite]

theorem planted_at {K A V : Type} [DecidableEq A] (a : A) (r : Row K A V) :
    (swap a r).table a=r.extra := by simp [swap,overwrite]
theorem residual_elsewhere {K A V : Type} [DecidableEq A] (a x : A) (r : Row K A V) (h : x≠a) :
    (swap a r).table x=r.table x := by simp [swap,overwrite,h]

abbrev History (K V : Type) := List (K × V)

def extract {K A V : Type} [DecidableEq A] (coordinate : K → History K V → A) :
    History K V → List (Row K A V) → List (Row K A V)
  | _, .nil => .nil
  | hist, .cons row rest =>
    let a := coordinate row.header hist
    .cons (swap a row) (extract coordinate (.cons (row.header,row.table a) hist) rest)

def plant {K A V : Type} [DecidableEq A] (coordinate : K → History K V → A) :
    History K V → List (Row K A V) → List (Row K A V)
  | _, .nil => .nil
  | hist, .cons row rest =>
    let a := coordinate row.header hist
    .cons (swap a row) (plant coordinate (.cons (row.header,row.extra) hist) rest)

theorem plant_extract {K A V : Type} [DecidableEq A] (coordinate : K → History K V → A)
    (hist : History K V) (rows : List (Row K A V)) : plant coordinate hist (extract coordinate hist rows)=rows := by
  induction rows generalizing hist with
  | nil => rfl
  | cons row rows ih =>
    change List.cons (swap (coordinate row.header hist) (swap (coordinate row.header hist) row))
      (plant coordinate (.cons (row.header,row.table (coordinate row.header hist)) hist)
        (extract coordinate (.cons (row.header,row.table (coordinate row.header hist)) hist) rows)) = _
    rw [swap_twice,ih]

theorem extract_plant {K A V : Type} [DecidableEq A] (coordinate : K → History K V → A)
    (hist : History K V) (rows : List (Row K A V)) : extract coordinate hist (plant coordinate hist rows)=rows := by
  induction rows generalizing hist with
  | nil => rfl
  | cons row rows ih =>
    change List.cons (swap (coordinate row.header hist) (swap (coordinate row.header hist) row))
      (extract coordinate (.cons (row.header,(swap (coordinate row.header hist) row).table (coordinate row.header hist)) hist)
        (plant coordinate (.cons (row.header,row.extra) hist) rows)) = _
    rw [swap_twice,planted_at,ih]

/-- The sequence of honest observations in a real table equals the presampled
    labels of the planted representation; this holds for all choices of rows. -/
def evaluate {K A V : Type} (coordinate : K → History K V → A) :
    History K V → List (Row K A V) → List V
  | _, .nil => .nil
  | hist, .cons row rest =>
    let value := row.table (coordinate row.header hist)
    .cons value (evaluate coordinate (.cons (row.header,value) hist) rest)

theorem planted_answers {K A V : Type} [DecidableEq A] (coordinate : K → History K V → A)
    (hist : History K V) (rows : List (Row K A V)) :
    evaluate coordinate hist (plant coordinate hist rows)=rows.map Row.extra := by
  induction rows generalizing hist with
  | nil => rfl
  | cons row rows ih =>
    change List.cons ((swap (coordinate row.header hist) row).table (coordinate row.header hist))
      (evaluate coordinate (.cons (row.header,(swap (coordinate row.header hist) row).table (coordinate row.header hist)) hist)
        (plant coordinate (.cons (row.header,row.extra) hist) rows)) = _
    rw [planted_at,ih]
    rfl

/-- A deterministic adaptive strategy. Fixing the adversary's random coins
    first suffices for the pointwise statement below. -/
inductive Strategy (Q V Z : Type) where
  | finish (result : Z)
  | request (q : Q) (cont : V → Strategy Q V Z)

def transcript {Q V Z S : Type} (step : S → Q → V × S) :
    Strategy Q V Z → S → Z × List (Q × V)
  | .finish z, _ => (z,.nil)
  | .request q cont, s =>
    let a := step s q
    let tail := transcript step (cont a.1) a.2
    (tail.1,.cons (q,a.1) tail.2)

inductive SafeRun {Q V Z S : Type} (step : S → Q → V × S) (safe : S → Q → Prop) :
    Strategy Q V Z → S → Prop where
  | finish (z : Z) (s : S) : SafeRun step safe (.finish z) s
  | next (q : Q) (cont : V → Strategy Q V Z) (s : S) : safe s q →
      SafeRun step safe (cont (step s q).1) (step s q).2 → SafeRun step safe (.request q cont) s

/-- Cached replies, repeated raw requests and the last verification can be
    included verbatim. Until a specified event, both observed values AND the
    full counted query lists are identical, even for adaptive continuations. -/
theorem identical_until {Q V Z S T : Type} (ref : S → Q → V × S) (sim : T → Q → V × T)
    (safe : T → Q → Prop) (rel : S → T → Prop)
    (same : ∀ s t q, rel s t → safe t q →
      (ref s q).1=(sim t q).1 ∧ rel (ref s q).2 (sim t q).2)
    (p : Strategy Q V Z) (t : T) (h : SafeRun sim safe p t) (s : S) (st : rel s t) :
    transcript ref p s=transcript sim p t := by
  induction h generalizing s with
  | finish => rfl
  | next q cont t sq rest ih =>
    have hq := same s t q st sq
    simp only [transcript,hq.1,ih _ hq.2]

end FixedSumPlanted
#print axioms FixedSumPlanted.plant_extract
#print axioms FixedSumPlanted.extract_plant
#print axioms FixedSumPlanted.planted_answers
#print axioms FixedSumPlanted.identical_until
