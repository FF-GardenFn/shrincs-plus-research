prelude
import Encoding

namespace FixedSum29

/-- A row of n consecutive bucket widths, starting at f 0. -/
def tabulate : (n : Nat) → (Nat → Nat) → List Nat
  | 0, _ => .nil
  | n+1, f => List.cons (f 0) (tabulate n (fun i => f (i+1)))

theorem tabAccess (n : Nat) (f : Nat → Nat) (i k : Nat)
    (h : k < width (tabulate n f) i) : i < n ∧ width (tabulate n f) i = f i := by
  induction n generalizing f i with
  | zero => exact False.elim (Nat.not_lt_zero k h)
  | succ n ih =>
    cases i with
    | zero => exact ⟨Nat.zero_lt_succ n,rfl⟩
    | succ i =>
      have q := ih (fun u => f (u+1)) i h
      exact ⟨Nat.succ_lt_succ q.1,q.2⟩

def cap (a b : Nat) : Nat := if a ≤ b then a else b

theorem cap_bounds (a b : Nat) : cap a b ≤ a ∧ cap a b ≤ b := by
  cases Nat.decLe a b with
  | isTrue h => simp [cap,h]
  | isFalse h => simp [cap,h,Nat.le_of_lt (Nat.lt_of_not_ge h)]

/-- Specification: count all sequences with j entries below w, totaling t. -/
def ways (w : Nat) : Nat → Nat → Nat
  | 0, t => if t=0 then 1 else 0
  | j+1, t => weight (tabulate (cap (t+1) w) (fun d => ways w j (t-d)))

def buckets (w j t : Nat) : List Nat :=
  tabulate (cap (t+1) w) (fun d => ways w j (t-d))

def decode (w : Nat) : Nat → Nat → Nat → Option (List Nat)
  | 0, t, r => if t=0 ∧ r=0 then some .nil else none
  | j+1, t, r =>
    match locate (buckets w j t) r with
    | none => none
    | some (d,k) =>
      match decode w j (t-d) k with
      | none => none
      | some ds => some (List.cons d ds)

def rerank (w : Nat) : Nat → Nat → List Nat → Nat
  | 0, _, _ => 0
  | _+1, _, .nil => 0
  | j+1, t, .cons d ds => preceding (buckets w j t) d + rerank w j (t-d) ds

/-- Exactly j coordinates, all below w, with sum t. -/
inductive Fits (w : Nat) : Nat → Nat → List Nat → Prop
  | nil : Fits w 0 0 .nil
  | cons {j t d : Nat} {ds : List Nat} : d < w → Fits w j t ds →
      Fits w (j+1) (d+t) (.cons d ds)

theorem fits_weight {w j t : Nat} {ds : List Nat} (h : Fits w j t ds) :
    weight ds = t := by
  induction h with
  | nil => rfl
  | @cons j t d ds _ _ ih => exact congrArg (Nat.add d) ih

/-- End-to-end totality and left-inverse for a bounded-composition rank, with no
    random oracle, search cutoff or external combinatorics axiom. -/
theorem decode_total (w j t r : Nat) (hr : r < ways w j t) :
    Exists (fun ds => decode w j t r = some ds ∧ Fits w j t ds ∧ rerank w j t ds = r) := by
  induction j generalizing t r with
  | zero =>
    cases Nat.decEq t 0 with
    | isFalse h => simp [ways,h] at hr
    | isTrue h =>
      cases h
      have lt : r < 1 := by simpa [ways] using hr
      have hz : r=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
      cases hz
      exact ⟨.nil, by simp [decode], Fits.nil, rfl⟩
  | succ j ih =>
    have hpart := partition (buckets w j t) r hr
    cases hpart with
    | intro d hk =>
      cases hk with
      | intro k facts =>
        have hp := facts.1
        have hw := facts.2.1
        have inv := facts.2.2
        have ok := tabAccess (cap (t+1) w) (fun u => ways w j (t-u)) d k hw
        have dw := Nat.lt_of_lt_of_le ok.1 (cap_bounds (t+1) w).2
        have dt := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ok.1 (cap_bounds (t+1) w).1)
        have step : d + (t-d) = t := (Nat.add_comm _ _).trans (Nat.sub_add_cancel dt)
        have nextCode := ih (t-d) k (ok.2 ▸ hw)
        cases nextCode with
        | intro ds next =>
          have dec := next.1
          have fits := Fits.cons dw next.2.1
          have fix : Fits w (j+1) t (List.cons d ds) := step ▸ fits
          exact ⟨List.cons d ds, by simp [decode,hp,dec], fix,
                 (congrArg (Nat.add (preceding (buckets w j t) d)) next.2.2).trans inv⟩

theorem decode_injective (w j t r s : Nat) (hr : r < ways w j t) (hs : s < ways w j t)
    (eq : decode w j t r = decode w j t s) : r = s := by
  cases decode_total w j t r hr with
  | intro xs hx =>
    cases decode_total w j t s hs with
    | intro ys hy =>
      have same : some xs = some ys := (hx.1.symm.trans eq).trans hy.1
      have same' := Option.some.inj same
      cases same'
      exact hx.2.2.symm.trans hy.2.2

end FixedSum29
#print axioms FixedSum29.decode_total
#print axioms FixedSum29.decode_injective
#print axioms FixedSum29.fits_weight
