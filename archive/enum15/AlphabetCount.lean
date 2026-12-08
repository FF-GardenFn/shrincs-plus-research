import Language
namespace ShrincsGolfCandidate.Enum15.Language

theorem pref_congr {f g : Nat → Nat} (n : Nat) (eq : ∀ d, d<n → f d=g d) : pref f n=pref g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold pref
    rw [ih (fun d h => eq d (by omega)), eq n (by omega)]

theorem pref_add (f g : Nat → Nat) (n : Nat) :
    pref (fun d => f d+g d) n = pref f n+pref g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pref,ih];omega

theorem pref_times (f : Nat → Nat) (k n : Nat) :
    pref (fun d => f d*k) n = pref f n*k := by
  induction n with
  | zero => simp [pref]
  | succ n ih => simp only [pref,ih,Nat.add_mul]

theorem pref_delta (e z n : Nat) :
    pref (fun d => if d=e then z else 0) n = if e<n then z else 0 := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    by_cases h : n=e
    · subst e;simp [pref,ih]
    · by_cases he : e<n
      · simp [pref,ih,h,he,show e<n+1 by omega]
      · simp [pref,ih,h,he,show ¬e<n+1 by omega]

theorem pref_bound (f : Nat → Nat) (n k : Nat) (bound : ∀ d, d<n → f d≤k) :
    pref f n ≤ n*k := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [pref,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun d h => bound d (by omega))) (bound n (by omega))

theorem count_bound (w n s a : Nat) : count w n s a ≤ w^n := by
  induction n generalizing s a with
  | zero => simp [count];split <;> decide
  | succ n ih =>
    change pref (bucket w n s a) w ≤ w^(n+1)
    rw [Nat.pow_succ,Nat.mul_comm]
    apply pref_bound
    intro d _
    unfold bucket
    split
    · exact ih _ _
    · exact Nat.zero_le _

/-- Coefficients of a polynomial evaluated at b, least significant coefficient first. -/
def digit (b : Nat) : Nat → Nat → Nat
  | 0,x => x%b
  | k+1,x => digit b k (x/b)

theorem digit_zero (b k : Nat) : digit b k 0=0 := by induction k with
  | zero => simp [digit]
  | succ k ih => simpa [digit] using ih

theorem digit_shift (b : Nat) (hb : 0<b) (d x k : Nat) :
    digit b k (b^d*x) = if d≤k then digit b (k-d) x else 0 := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    have he : b^(d+1)*x = b*(b^d*x) := by rw [Nat.pow_succ,Nat.mul_comm (b^d) b,Nat.mul_assoc]
    cases k with
    | zero => simp [digit,he]
    | succ k =>
      simp only [he,digit,Nat.mul_div_cancel_left _ hb,ih,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]

theorem pref_div_split (b : Nat) (f : Nat → Nat) (n : Nat) :
    pref f n = pref (fun d => f d%b) n + b*pref (fun d => f d/b) n := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    simp only [pref,Nat.mul_add]
    have e:=Nat.mod_add_div (f n) b
    omega

/-- No carry between coefficients if each column sum fits the base. -/
theorem digit_pref (b : Nat) (hb : 0<b) (f : Nat → Nat) (n k : Nat)
    (fit : ∀ j, j≤k → pref (fun d => digit b j (f d)) n < b) :
    digit b k (pref f n) = pref (fun d => digit b k (f d)) n := by
  induction k generalizing f with
  | zero =>
    change pref f n % b = pref (fun d => f d%b) n
    have small : pref (fun d => f d%b) n < b := fit 0 (by omega)
    rw [pref_div_split b f n,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  | succ k ih =>
    have small := fit 0 (by omega)
    change pref (fun d => f d%b) n < b at small
    have ed : pref f n / b = pref (fun d => f d/b) n := by
      rw [pref_div_split b f n,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt small,Nat.zero_add]
    change digit b k (pref f n / b) = _
    rw [ed]
    exact ih (fun d => f d/b) (fun j hj => fit (j+1) (by omega))

def plainPoly (b w : Nat) := pref (fun d => if d=w-2 then 0 else b^d) w
def polyRows (b w : Nat) : Nat → Nat × Nat
  | 0 => (1,1)
  | n+1 =>
    let r := polyRows b w n
    (plainPoly b w*r.1, plainPoly b w*r.2+b^(w-2)*r.1)
def mass (b w n a : Nat) := if a=0 then (polyRows b w n).1 else (polyRows b w n).2
def part (b w n a d : Nat) :=
  if d=w-2 then (if a=0 then 0 else b^d * mass b w n 0) else b^d * mass b w n a

theorem mass_succ (b w n a : Nat) (width : 2≤w) :
    mass b w (n+1) a = pref (part b w n a) w := by
  by_cases empty : a=0
  · subst a
    change plainPoly b w * (polyRows b w n).1 = _
    rw [plainPoly,←pref_times]
    apply pref_congr;intro d _
    by_cases hd : d=w-2 <;> simp [part,hd,mass]
  · change (if a=0 then _ else _) = _
    rw [if_neg empty]
    change plainPoly b w * (polyRows b w n).2 + b^(w-2)*(polyRows b w n).1 = _
    have he : w-2<w := by omega
    have hd := pref_delta (w-2) (b^(w-2)*(polyRows b w n).1) w
    rw [if_pos he] at hd
    rw [plainPoly,←pref_times,←hd,←pref_add]
    apply pref_congr;intro d _
    by_cases hd' : d=w-2
    · subst d;simp [part,mass,empty]
    · simp [part,mass,empty,hd']

theorem digit_one (b : Nat) (hb : 1<b) (s : Nat) :
    digit b s 1 = if s=0 then 1 else 0 := by
  cases s with
  | zero => simp [digit,Nat.mod_eq_of_lt hb]
  | succ s => simp [digit,Nat.div_eq_of_lt hb,digit_zero]

/-- An independent polynomial evaluation gives each exact enumerative count, with no table hypothesis. -/
theorem count_eq_digit (b w n s a : Nat) (base : 1<b) (width : 2≤w) (room : a≤1) (fit : w^n<b) :
    count w n s a = digit b s (mass b w n a) := by
  induction n generalizing s a with
  | zero =>
    have em : mass b w 0 a=1 := by unfold mass;split <;> rfl
    rw [em,digit_one b base,count]
  | succ n ih =>
    have oldfit : w^n<b := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0<w) (Nat.le_succ n)) fit
    have cell (d k : Nat) : digit b k (part b w n a d) = bucket w n k a d := by
      by_cases hd : d=w-2
      · by_cases empty : a=0
        · subst a;simp [part,hd,digit_zero,bucket,allowed]
        · have one : a=1 := by omega
          subst a
          subst d
          simp [part,digit_shift b (by omega),bucket,allowed,after,ih _ 0 (by decide) oldfit]
      · by_cases hs : d≤k <;> simp [part,hd,digit_shift b (by omega),bucket,allowed,hs,after,ih _ a room oldfit]
    have col (k : Nat) : pref (fun d => digit b k (part b w n a d)) w=count w (n+1) k a :=
      pref_congr w (fun d _ => cell d k)
    rw [mass_succ b w n a width,digit_pref b (by omega) _ w s]
    · exact (col s).symm
    · intro j _;rw [col j];exact Nat.lt_of_le_of_lt (count_bound _ _ _ _) fit

end ShrincsGolfCandidate.Enum15.Language
