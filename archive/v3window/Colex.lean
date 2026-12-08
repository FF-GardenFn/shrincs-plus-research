import Init.Data.List.Lemmas
import Init.Omega

namespace ShrincsGolfCandidate.V3Window.Colex

/-- Pascal's rule; the assembler calculates the same binomial via a falling product. -/
def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n+1, k+1 => bin n (k+1) + bin n k

theorem above (n k : Nat) (h : n < k) : bin n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [bin]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      change bin n (k+1) + bin n k = 0
      rw [ih (k+1) (by omega), ih k (by omega)]

theorem mono {i j : Nat} (k : Nat) (h : i ≤ j) : bin i k ≤ bin j k := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    rw [hi]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i; exact Nat.le_refl _
    · have small := ih (by omega)
      cases k with
      | zero => simp only [bin,Nat.le_refl]
      | succ k => exact Nat.le_trans small (Nat.le_add_right _ _)

/-- Largest permitted bar, scanning downward from the upper bound (as in the program). -/
def bar (k r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if bin (n+1) k ≤ r then n+1 else bar k r n

theorem bar_le (k r upper : Nat) : bar k r upper ≤ upper := by
  induction upper with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [bar]; split <;> omega

theorem bar_ok (k r upper : Nat) : bin (bar (k+1) r upper) (k+1) ≤ r := by
  induction upper with
  | zero => exact Nat.zero_le _
  | succ n ih => simp only [bar]; split <;> assumption

theorem greatest {k r upper n : Nat} (hn : n≤upper) (fits : bin n k≤r) :
    n ≤ bar k r upper := by
  induction upper with
  | zero => exact hn
  | succ u ih =>
    simp only [bar]; split
    · exact hn
    · rename_i no
      apply ih
      apply Classical.byContradiction
      intro h
      have eq : n=u+1 := by omega
      exact no (eq ▸ fits)

theorem ceiling {k r u : Nat} (h : r < bin (u+1) k) :
    r < bin (bar k r u + 1) k := by
  have bound := bar_le k r u
  by_cases eq : bar k r u = u
  · rw [eq]; exact h
  · apply Classical.byContradiction
    intro fail
    have bad := greatest (k:=k) (r:=r) (upper:=u) (n:=bar k r u+1) (by omega) (by omega)
    omega

def rank : List Nat → Nat
  | [] => 0
  | x::xs => bin (x+xs.sum+xs.length) (xs.length+1) + rank xs

theorem rank_lt (xs : List Nat) : rank xs < bin (xs.sum+xs.length) xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [rank,List.sum_cons,List.length_cons]
    rw [show x+xs.sum+(xs.length+1) = (x+xs.sum+xs.length)+1 by omega,bin]
    have big := mono (i:=xs.sum+xs.length) (j:=x+xs.sum+xs.length) xs.length (by omega)
    omega

def unrank : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, bound, r =>
    let b := bar (k+1) r (bound+k)
    let xs := unrank k (b-k) (r-bin b (k+1))
    (b-k-xs.sum)::xs

theorem unrank_rank (xs : List Nat) (bound : Nat) (fits : xs.sum ≤ bound) :
    unrank xs.length bound (rank xs) = xs := by
  induction xs generalizing bound with
  | nil => rfl
  | cons x xs ih =>
    let k := xs.length
    let b := x+xs.sum+k
    let r := bin b (k+1)+rank xs
    have start : bin b (k+1) ≤ r := Nat.le_add_right _ _
    have incl : b≤bound+k := by change x+xs.sum ≤ bound at fits; dsimp [b]; omega
    have suffix := rank_lt xs
    have small := mono (i:=xs.sum+k) (j:=b) k (by dsimp [b]; omega)
    have stop : r < bin (b+1) (k+1) := by
      change bin b (k+1)+rank xs < bin b (k+1)+bin b k
      exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le suffix small) _
    have place : bar (k+1) r (bound+k)=b := by
      have ge := greatest incl start
      have ok := bar_ok k r (bound+k)
      apply Classical.byContradiction
      intro h
      have larger := mono (i:=b+1) (j:=bar (k+1) r (bound+k)) (k+1) (by omega)
      omega
    let u := bar (k+1) r (bound+k)
    change (u-k-(unrank k (u-k) (r-bin u (k+1))).sum)::unrank k (u-k) (r-bin u (k+1)) = x::xs
    rw [show u=b from place,show b-k=x+xs.sum by dsimp [b]; omega,
      show r-bin b (k+1)=rank xs by dsimp [r]; omega,ih (x+xs.sum) (by omega)]
    simp

theorem unrank_spec (k bound r : Nat) (hr : r < bin (bound+k) k) :
    (unrank k bound r).length=k ∧ (unrank k bound r).sum≤bound ∧ rank (unrank k bound r)=r := by
  induction k generalizing bound r with
  | zero =>
    simp only [bin] at hr
    change 0=0 ∧ 0≤bound ∧ 0=r; omega
  | succ k ih =>
    let b := bar (k+1) r (bound+k)
    have hb : b≤bound+k := bar_le _ _ _
    have h0 : k≤b := greatest (by omega : k≤bound+k) (by rw [above k (k+1) (by omega)]; omega)
    have lo : bin b (k+1)≤r := bar_ok _ _ _
    have hi : r < bin (b+1) (k+1) := ceiling (by simpa only [Nat.add_assoc] using hr)
    change r < bin b (k+1)+bin b k at hi
    have re : r-bin b (k+1) < bin ((b-k)+k) k := by rw [show b-k+k=b by omega]; omega
    let xs := unrank k (b-k) (r-bin b (k+1))
    obtain ⟨hl,hs,he⟩ := ih (b-k) (r-bin b (k+1)) re
    change xs.length=k at hl
    change xs.sum≤b-k at hs
    change rank xs = r-bin b (k+1) at he
    change ((b-k-xs.sum)::xs).length=k+1 ∧ ((b-k-xs.sum)::xs).sum≤bound ∧ rank ((b-k-xs.sum)::xs)=r
    refine ⟨by change xs.length+1=k+1; rw [hl], by change b-k-xs.sum+xs.sum≤bound; omega, ?_⟩
    change bin (b-k-xs.sum+xs.sum+xs.length) (xs.length+1)+rank xs = r
    rw [hl,he,show b-k-xs.sum+xs.sum+k=b by omega]; exact Nat.add_sub_of_le lo

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

def items (x : Quad) := [x.a,x.b,x.c,x.d]
def ofItems : List Nat → Quad
  | [a,b,c,d] => ⟨a,b,c,d⟩
  | _ => ⟨0,0,0,0⟩
def Fits (x : Quad) : Prop := (items x).sum≤15
instance (x : Quad) : Decidable (Fits x) := inferInstanceAs (Decidable ((items x).sum≤15))
def encode (x : Quad) := rank (items x)
def decode (r : Nat) := ofItems (unrank 4 15 r)

theorem of_items (x : Quad) : ofItems (items x)=x := by cases x; rfl
theorem items_of {xs : List Nat} (h : xs.length=4) : items (ofItems xs)=xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e,t⟩⟩⟩⟩⟩ <;> simp_all [items,ofItems]
theorem shape : bin 19 4=3876 := by decide
theorem encode_lt {x : Quad} (h : Fits x) : encode x <3876 := by
  have sub := rank_lt (items x)
  have n : (items x).length=4 := rfl
  rw [n] at sub
  rw [←shape]
  exact Nat.lt_of_lt_of_le sub (mono (i:=(items x).sum+4) (j:=19) 4 (by change (items x).sum≤15 at h; omega))
theorem decode_encode {x : Quad} (h : Fits x) : decode (encode x)=x := by
  unfold decode encode
  rw [show 4=(items x).length from rfl,unrank_rank _ 15 h,of_items]
theorem decode_spec {r : Nat} (hr : r<3876) : Fits (decode r) ∧ encode (decode r)=r := by
  have h := unrank_spec 4 15 r (by change r<bin 19 4; rw [shape]; exact hr)
  simp only [Fits,encode,decode,items_of h.1]; exact h.2

end ShrincsGolfCandidate.V3Window.Colex
