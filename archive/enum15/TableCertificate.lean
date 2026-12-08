import AlphabetCount
import Init.Data.Nat.Mod
namespace ShrincsGolfCandidate.Enum15.Language

theorem pref_shift (f : Nat → Nat) (n : Nat) : pref f (n+1)=f 0+pref (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [pref]
  | succ n ih => change pref f (n+1)+f (n+1) = f 0+(pref (fun i => f (i+1)) n+f (n+1));rw [ih,Nat.add_assoc]

theorem reverse_prefix (f : Nat → Nat) (k : Nat) : pref (fun d => f (k-d)) (k+1)=pref f (k+1) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    change pref (fun d => f (k+1-d)) (k+1) + f (k+1-(k+1)) = _
    have eq : pref (fun d => f (k+1-d)) (k+1)=pref (fun d => f ((k-d)+1)) (k+1) := by
      apply pref_congr; intro d hd; rw [show k+1-d=k-d+1 by omega]
    rw [eq,ih (fun i => f (i+1)),Nat.sub_self,pref_shift f (k+1),Nat.add_comm]

theorem pad_reverse (f : Nat → Nat) (n k : Nat) (hk : k<n) :
    pref (fun d => if d≤k then f (k-d) else 0) n = pref f (k+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : k=n
    · subst n
      apply Eq.trans _ (reverse_prefix f k)
      apply pref_congr;intro d h;rw [if_pos (by omega)]
    · have lt : k<n := by omega
      rw [pref,if_neg (by omega : ¬n≤k),Nat.add_zero,ih lt]

theorem digit_truncate (b i h x : Nat) (lt : i<h) : digit b i (x%b^h)=digit b i x := by
  induction i generalizing h x with
  | zero =>
    cases h with
    | zero => omega
    | succ h =>
      change (x%b^(h+1))%b=x%b
      rw [Nat.pow_succ]
      exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b _)
  | succ i ih =>
    cases h with
    | zero => omega
    | succ h =>
      change digit b i ((x%b^(h+1))/b)=digit b i (x/b)
      rw [Nat.pow_succ,Nat.mod_mul_left_div_self,ih h (x/b) (by omega)]

theorem geom_formula (b n : Nat) (hb : 1<b) :
    pref (fun d => b^d) n = (b^n-1)/(b-1) := by
  have hh (m : Nat) : pref (fun d => b^d) m * (b-1) + 1 = b^m := by
    induction m with
    | zero => simp [pref]
    | succ m ih =>
      have he : b^m*(b-1)+b^m=b^m*b := by
        rw [← Nat.mul_succ,show (b-1).succ=b by omega]
      rw [pref,Nat.add_mul,Nat.pow_succ];omega
  have sub : b^n-1=pref (fun d => b^d) n*(b-1) := by have := hh n;omega
  rw [sub,Nat.mul_div_cancel _ (by omega)]

/-- A physical table row consists of h consecutive unsigned 128-bit LE cells. For b=2^128,
packing all h cumulative counts into one natural is an exact (non-hashing) row certificate. -/
def prefixWord (b w m a h : Nat) :=
  (((b^h-1)/(b-1)) * mass b w m a) % b^h

theorem stored_cell (b w m a h s : Nat) (base : 1<b) (width : 2≤w) (room : a≤1)
    (idx : s<h) (size : h*w^m < b) :
    digit b s (prefixWord b w m a h) = pref (fun k => count w m k a) (s+1) := by
  have fit : w^m<b := by
    have he : 1*w^m≤h*w^m := Nat.mul_le_mul_right _ (show 1≤h by omega)
    simp only [Nat.one_mul] at he;omega
  let g := fun d => b^d * mass b w m a
  have col (j : Nat) : pref (fun d => digit b j (g d)) h =
      pref (fun d => if d≤j then count w m (j-d) a else 0) h := by
    apply pref_congr;intro d _
    change digit b j (b^d*mass b w m a)=_
    rw [digit_shift b (by omega),←count_eq_digit b w m (j-d) a base width room fit]
  have small (j : Nat) : pref (fun d => digit b j (g d)) h < b := by
    rw [col]
    apply Nat.lt_of_le_of_lt _ size
    apply pref_bound;intro d _
    split
    · exact count_bound _ _ _ _
    · exact Nat.zero_le _
  unfold prefixWord
  rw [digit_truncate b s h _ idx,←geom_formula b h base,←pref_times]
  change digit b s (pref g h)=_
  rw [digit_pref b (by omega) g h s (fun j _ => small j),col s,pad_reverse (fun k => count w m k a) h s idx]

end ShrincsGolfCandidate.Enum15.Language
