import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5_2871 Self-Contained 2^224-Scaled Numeric DP & 832-Bit Lane Replay Engine

Self-contained integer DP, rational ceiling bounds, `T = 2^37` binomial position mass (`Q_CUT = 67`),
and packed 832-bit `Nat` lane verification engine supporting BOTH guarded (`locG m v`) and
guardless Model E (`locGL v o u`) Sparse De Bruijn transition kernels, plus `s5` diagonal-max
extraction for the 4-term firewall theorem.
-/

namespace ShrincsGolfCandidate.F5_2871.OccNumeric

open scoped BigOperators

set_option maxRecDepth 16384
set_option exponentiation.threshold 10000

/-! ### Core 2^224-Scaled Integer Primitives & Rational Interpretation -/

def unit : Nat := 2 ^ 224
def ceilDiv (x d : Nat) : Nat := (x + d - 1) / d
def round (x : Nat) : Nat := ceilDiv x unit
def round2 (x : Nat) : Nat := ceilDiv x (unit * unit)

def interp (n : Nat) : ℚ := (n : ℚ) / (unit : ℚ)

theorem unit_pos : (0 : ℚ) < unit := by norm_num [unit]
@[simp] theorem interp_nonneg (n : Nat) : 0 ≤ interp n := by unfold interp; positivity

theorem ceilDiv_spec (x d : Nat) (hd : 0 < d) : (x : ℚ) / (d : ℚ) ≤ (ceilDiv x d : ℚ) := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hdq]
  have hnat : x ≤ ceilDiv x d * d := by
    unfold ceilDiv
    have hdm := Nat.div_add_mod (x + d - 1) d
    have hlt := Nat.mod_lt (x + d - 1) hd
    rw [mul_comm] at hdm
    omega
  exact_mod_cast hnat

theorem interp_round (n : Nat) : (n : ℚ) / (unit : ℚ) / (unit : ℚ) ≤ interp (round n) :=
  div_le_div_of_nonneg_right (ceilDiv_spec n unit (by decide)) unit_pos.le

theorem interp_round2 (n : Nat) :
    (n : ℚ) / ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) ≤ interp (round2 n) := by
  have h := div_le_div_of_nonneg_right (ceilDiv_spec n (unit * unit) (by decide)) unit_pos.le
  unfold interp round2
  simpa only [Nat.cast_mul] using h

/-! ### Exact Rational Binomial PMF & Ceiling Table -/

def binomPmf (p : ℚ) (n k : Nat) : ℚ :=
  (n.choose k : ℚ) * p ^ k * (1 - p) ^ (n - k)

theorem binomPmf_nonneg {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n k : Nat) :
    0 ≤ binomPmf p n k := by
  unfold binomPmf
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr h1
  positivity

theorem binomPmf_inv_nonneg (d n k : Nat) (hd : 1 ≤ d) :
    0 ≤ binomPmf (1 / (d : ℚ)) n k := by
  apply binomPmf_nonneg
  · positivity
  · rw [div_le_one (by exact_mod_cast hd : (0 : ℚ) < d)]
    exact_mod_cast hd

theorem binomPmf_inv_eq (d n k : Nat) (hk : k ≤ n) :
    binomPmf (1 / ((d + 1 : Nat) : ℚ)) n k =
      (n.choose k : ℚ) * (d : ℚ) ^ (n - k) / ((d + 1 : Nat) : ℚ) ^ n := by
  unfold binomPmf
  have hd1 : ((d + 1 : Nat) : ℚ) ≠ 0 := by positivity
  have hsub : (1 : ℚ) - 1 / ((d + 1 : Nat) : ℚ) = (d : ℚ) / ((d + 1 : Nat) : ℚ) := by
    push_cast; field_simp; ring
  rw [hsub, one_div_pow, div_pow]
  have hpow : ((d + 1 : Nat) : ℚ) ^ k * ((d + 1 : Nat) : ℚ) ^ (n - k) =
      ((d + 1 : Nat) : ℚ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  field_simp [hd1]
  rw [← hpow]; ring

theorem sum_binomPmf (p : ℚ) (n : Nat) :
    ∑ k ∈ Finset.range (n + 1), binomPmf p n k = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binomPmf; ring

def chooseFast (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => chooseFast n k * (n - k) / (k + 1)

theorem chooseFast_eq (n k : Nat) : chooseFast n k = n.choose k := by
  induction k with
  | zero => simp [chooseFast]
  | succ k ih =>
    simp only [chooseFast, ih]
    have h := Nat.choose_succ_right_eq n k
    rw [← h, Nat.mul_div_cancel _ (Nat.succ_pos k)]

def bin (d n k : Nat) : Nat :=
  if n < k then 0 else ceilDiv (unit * chooseFast n k * (d - 1) ^ (n - k)) (d ^ n)

theorem bin_spec (d n k : Nat) (hd : 1 ≤ d) (hk : k ≤ n) :
    binomPmf (1 / (d : ℚ)) n k ≤ interp (bin d n k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [binomPmf_inv_eq d n k hk]
  unfold bin interp
  simp only [Nat.not_lt.mpr hk, ↓reduceIte, chooseFast_eq]
  rw [le_div_iff₀ unit_pos]
  have h := ceilDiv_spec (unit * n.choose k * d ^ (n - k)) ((d + 1) ^ n) (by positivity)
  push_cast at h ⊢
  exact le_trans (le_of_eq (by ring)) h

/-! ### Generic Array/Matrix DP Operators -/

abbrev Vec := Array Nat
abbrev Mat := Array Vec
abbrev Tensor := Array Mat

def tab {α : Type} (n : Nat) (f : Nat → α) : Array α := ((List.range n).map f).toArray

def sum (n : Nat) (f : Nat → Nat) : Nat := (List.range n).foldl (fun t i => t + f i) 0

def read (a : Mat) (i j : Nat) : Nat := (a.getD i #[]).getD j 0

def bins (d q : Nat) : Mat := tab (q + 1) (fun i => tab (i + 1) (bin d i))

def step (q : Nat) (p : Mat) (k : Tensor) (old : Mat) : Mat :=
  tab (q + 1) fun z =>
    let tmp := tab (z + 1) fun j => round (sum (q - z + 1) (fun b => read p (q - z) b * read old (j + b) j))
    tab (z + 1) fun m => round (sum (z + 1) (fun j => read (k.getD z #[]) m j * tmp.getD j 0))

def iterate (q : Nat) (p : Mat) (k : Tensor) : Nat → Mat → Mat
  | 0, old => old
  | n + 1, old => iterate q p k n (step q p k old)

def initial (q : Nat) (p a : Mat) (v : Mat) : Nat :=
  round2 (sum (q + 1) (fun z => sum (z + 1) (fun m => read p q z * read a z m * read v z m)))

theorem tab_next {α : Type} (f : Nat → α) (n : Nat) :
    tab (n + 1) f = (tab n f).push (f n) := by
  apply Array.toList_inj.mp
  simp [tab, List.range_succ]

theorem tab_pair {α : Type} {f g : Nat → α} (n : Nat) (h : ∀ i < n, f i = g i) :
    tab n f = tab n g := by
  unfold tab; congr 1; apply List.map_congr_left; simpa using h

theorem tab_get {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (hi : i < n) (a : α) :
    (tab n f).getD i a = f i := by
  simp [tab, Array.getD, hi]

theorem read_bins (d q n k : Nat) (hn : n ≤ q) (hk : k ≤ n) :
    read (bins d q) n k = bin d n k := by
  simp only [read, bins, tab_get _ _ _ (Nat.lt_succ_of_le hn), tab_get _ _ _ (Nat.lt_succ_of_le hk)]

theorem read_bins_full (d q n k : Nat) (hn : n ≤ q) :
    read (bins d q) n k = bin d n k := by
  have hn' : n < q + 1 := by omega
  by_cases hk : k < n + 1
  · simp [read, bins, tab, Array.getD, hn', hk]
  · have h : n < k := by omega
    simp [read, bins, tab, Array.getD, hn', hk, bin, h]

theorem list_sum_congr (l : List Nat) (f g : Nat → Nat) (h : ∀ i ∈ l, f i = g i) (v : Nat) :
    l.foldl (fun t i => t + f i) v = l.foldl (fun t i => t + g i) v := by
  induction l generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h x (by simp)]
    exact ih (fun i hi => h i (by simp [hi])) _

theorem sum_eq (n : Nat) (f : Nat → Nat) : sum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ] at ih ⊢
    rw [ih]

theorem sum_mul_round {n : Nat} {x y : Nat → Nat} {f g : Nat → ℚ}
    (_hf : ∀ i < n, 0 ≤ f i) (hg : ∀ i < n, 0 ≤ g i)
    (hx : ∀ i < n, f i ≤ interp (x i)) (hy : ∀ i < n, g i ≤ interp (y i)) :
    (∑ i ∈ Finset.range n, f i * g i) ≤ interp (round (sum n (fun i => x i * y i))) := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, interp (x i) * interp (y i) := by
      apply Finset.sum_le_sum; intro i hi; have hi := Finset.mem_range.mp hi
      exact mul_le_mul (hx i hi) (hy i hi) (hg i hi) (interp_nonneg _)
    _ = ((sum n (fun i => x i * y i) : Nat) : ℚ) / (unit : ℚ) / (unit : ℚ) := by
      unfold interp; rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _; push_cast; ring
    _ ≤ _ := interp_round _

/-! ### Exact `T = 2^37` Position Mass (`life = 2^40`, `Q_CUT = 67`) -/

def posSize : Nat := 2 ^ 37
def life : Nat := 2 ^ 40
def Q_CUT : Nat := 67

noncomputable def posPMF (q : Nat) : ℚ := binomPmf (1 / (posSize : ℚ)) life q

theorem posPMF_nonneg (q : Nat) : 0 ≤ posPMF q := binomPmf_inv_nonneg posSize life q (by decide)

def initMassT37 : Nat :=
  Nat.iterate (fun x => round (x * x)) 40 (ceilDiv (unit * (2 ^ 37 - 1)) (2 ^ 37))

def massT37 : Nat → Nat
  | 0 => initMassT37
  | q + 1 => ceilDiv (massT37 q * (2 ^ 40 - q)) ((q + 1) * (2 ^ 37 - 1))

def tail68 : Nat := 2 * massT37 68

theorem pmf_ratio (d n k : Nat) (hk : k < n) :
    binomPmf (1 / ((d + 1 : Nat) : ℚ)) n (k + 1) * ((k + 1 : Nat) : ℚ) * (d : ℚ) =
      binomPmf (1 / ((d + 1 : Nat) : ℚ)) n k * ((n - k : Nat) : ℚ) := by
  rw [binomPmf_inv_eq _ _ _ (by omega), binomPmf_inv_eq _ _ _ (by omega)]
  have h : (n.choose (k + 1) : ℚ) * ((k + 1 : Nat) : ℚ) =
      (n.choose k : ℚ) * ((n - k : Nat) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have ex : (d : ℚ) ^ (n - k) = (d : ℚ) ^ (n - (k + 1)) * (d : ℚ) := by
    rw [← pow_succ, show n - (k + 1) + 1 = n - k by omega]
  rw [ex]; push_cast at h ⊢
  rw [show (↑(n.choose (k + 1)) * (d : ℚ) ^ (n - (k + 1)) / ((d : ℚ) + 1) ^ n * (k + 1) * d) =
      (↑(n.choose (k + 1)) * (k + 1)) * ((d : ℚ) ^ (n - (k + 1)) * d / ((d : ℚ) + 1) ^ n) by ring, h]
  ring

theorem init_iter_bound_T37 (k : Nat) :
    (1 - (1 : ℚ) / (posSize : ℚ)) ^ (2 ^ k) ≤
      interp ((fun x : Nat => round (x * x))^[k] (ceilDiv (unit * (posSize - 1)) posSize)) := by
  induction k with
  | zero =>
    simp only [pow_zero, pow_one, Function.iterate_zero, id_eq]
    unfold interp
    rw [le_div_iff₀ unit_pos]
    have h := ceilDiv_spec (unit * (posSize - 1)) posSize (by decide)
    have hsub : (1 : ℚ) - 1 / (posSize : ℚ) = ((posSize - 1 : Nat) : ℚ) / (posSize : ℚ) := by
      have hp : (posSize : ℚ) ≠ 0 := by norm_num [posSize]
      rw [Nat.cast_sub (by decide : 1 ≤ posSize), Nat.cast_one]
      field_simp [hp]
    rw [hsub]
    push_cast at h ⊢
    exact le_trans (le_of_eq (by ring)) h
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    have hnonneg : (0 : ℚ) ≤ (1 - 1 / (posSize : ℚ)) ^ (2 ^ k) := by
      apply pow_nonneg; norm_num [posSize]
    have hsq := mul_le_mul ih ih hnonneg (interp_nonneg _)
    rw [← sq] at hsq
    refine hsq.trans ?_
    refine le_trans (le_of_eq ?_) (interp_round _)
    unfold interp; push_cast; ring

theorem massT37_upper (q : Nat) (hq : q ≤ life) : posPMF q ≤ interp (massT37 q) := by
  induction q with
  | zero =>
    simpa only [posPMF, binomPmf, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      Nat.sub_zero, life, massT37, initMassT37, posSize] using init_iter_bound_T37 40
  | succ k ih =>
    have hk : k < life := by omega
    have h := pmf_ratio (posSize - 1) life k hk
    have hD : posSize - 1 + 1 = posSize := by decide
    rw [hD] at h
    change posPMF (k + 1) * ((k + 1 : Nat) : ℚ) * ((posSize - 1 : Nat) : ℚ) =
      posPMF k * ((life - k : Nat) : ℚ) at h
    let den := (k + 1) * (posSize - 1)
    have hd : 0 < den := Nat.mul_pos (Nat.succ_pos _) (by decide)
    have hr : posPMF (k + 1) = posPMF k * ((life - k : Nat) : ℚ) / (den : ℚ) := by
      rw [eq_div_iff (by exact_mod_cast hd.ne')]
      simpa only [den, Nat.cast_mul, ← mul_assoc] using h
    rw [hr]
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ih (by omega)) (Nat.cast_nonneg (life - k) : (0 : ℚ) ≤ _))
      (Nat.cast_nonneg den)
    have h2 := div_le_div_of_nonneg_right (ceilDiv_spec (massT37 k * (life - k)) den hd) unit_pos.le
    refine h1.trans (le_trans (le_of_eq ?_) h2)
    unfold interp; push_cast; ring

theorem pos_halves_T37 (q : Nat) (hq : 67 ≤ q) : 2 * posPMF (q + 1) ≤ posPMF q := by
  by_cases h : q < life
  · let D := (q + 1) * (posSize - 1)
    have dpos : 0 < D := Nat.mul_pos (Nat.succ_pos _) (by decide)
    have b0 : 2 * (life - q) ≤ 68 * (posSize - 1) :=
      (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)).trans (by decide)
    have bd : 2 * (life - q) ≤ D := b0.trans (Nat.mul_le_mul_right _ (by omega))
    have hr := pmf_ratio (posSize - 1) life q h
    rw [show posSize - 1 + 1 = posSize by decide] at hr
    change posPMF (q + 1) * ((q + 1 : Nat) : ℚ) * ((posSize - 1 : Nat) : ℚ) =
      posPMF q * ((life - q : Nat) : ℚ) at hr
    apply le_of_mul_le_mul_right _ (show (0 : ℚ) < D by exact_mod_cast dpos)
    have hr' : posPMF (q + 1) * (D : ℚ) = posPMF q * ((life - q : Nat) : ℚ) := by
      simpa only [D, Nat.cast_mul, ← mul_assoc] using hr
    calc
      _ = 2 * (posPMF (q + 1) * (D : ℚ)) := by ring
      _ = posPMF q * (2 * ((life - q : Nat) : ℚ)) := by rw [hr']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast bd) (posPMF_nonneg q)
  · have hp : posPMF (q + 1) = 0 := by
      simp [posPMF, binomPmf, Nat.choose_eq_zero_of_lt (show life < q + 1 by omega)]
    rw [hp, mul_zero]; exact posPMF_nonneg _

theorem tail_sequence_T37 (q n : Nat) (hq : 67 ≤ q) :
    (∑ i ∈ Finset.range n, posPMF (q + i)) ≤ 2 * posPMF q := by
  induction n generalizing q with
  | zero => simpa using mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) (posPMF_nonneg q)
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h : (∑ i ∈ Finset.range n, posPMF (q + (i + 1))) ≤ 2 * posPMF (q + 1) := by
      simpa only [Nat.add_right_comm q 1, Nat.add_assoc, Nat.add_comm 1] using ih (q + 1) (by omega)
    simp only [Nat.add_zero]
    exact (add_le_add (h.trans (pos_halves_T37 q hq)) (le_refl (posPMF q))).trans_eq
      (show posPMF q + posPMF q = 2 * posPMF q by ring)

theorem tail68_bound (F : Nat → ℚ) (fone : ∀ q, F q ≤ 1) :
    (∑ i ∈ Finset.range (life + 1 - 68), posPMF (68 + i) * F (68 + i)) ≤ interp tail68 := by
  calc
    _ ≤ ∑ i ∈ Finset.range (life + 1 - 68), posPMF (68 + i) := by
      apply Finset.sum_le_sum; intro i _
      simpa using mul_le_mul_of_nonneg_left (fone (68 + i)) (posPMF_nonneg _)
    _ ≤ 2 * posPMF 68 := tail_sequence_T37 68 _ (by decide)
    _ ≤ 2 * interp (massT37 68) := mul_le_mul_of_nonneg_left (massT37_upper 68 (by decide)) (by norm_num)
    _ = interp tail68 := by unfold tail68 interp; push_cast; ring

/-! ### 832-Bit Packed Lane Replay Engine (`Lane`) -/

namespace Lane

def enc (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + B * enc B n (fun i => f (i + 1))

theorem enc_congr {n B : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    enc B n f = enc B n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [enc]
    rw [h 0 (by omega), ih (f := fun i => f (i + 1)) (g := fun i => g (i + 1)) (by intro i hi; apply h; omega)]

theorem enc_zero (n B : Nat) : enc B n (fun _ => 0) = 0 := by
  induction n <;> simp [enc, *]

theorem enc_add (n B : Nat) (f g : Nat → Nat) :
    enc B n (fun i => f i + g i) = enc B n f + enc B n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [enc]
    rw [ih (fun i => f (i + 1)) (fun i => g (i + 1)), Nat.mul_add]; omega

theorem enc_scale (n B a : Nat) (f : Nat → Nat) :
    enc B n (fun i => a * f i) = a * enc B n f := by
  induction n generalizing f with
  | zero => simp [enc]
  | succ n ih =>
    simp only [enc]
    rw [ih (fun i => f (i + 1)), Nat.mul_add]; ac_rfl

theorem enc_inject {B n : Nat} (hb : 0 < B) {f g : Nat → Nat}
    (hf : ∀ i < n, f i < B) (hg : ∀ i < n, g i < B) (h : enc B n f = enc B n g) :
    ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => omega
  | succ n ih =>
    change f 0 + B * enc B n (fun i => f (i + 1)) = g 0 + B * enc B n (fun i => g (i + 1)) at h
    have h0 := congrArg (· % B) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega)),
      Nat.mod_eq_of_lt (hg 0 (by omega))] at h0
    have hs : enc B n (fun i => f (i + 1)) = enc B n (fun i => g (i + 1)) := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact ih (fun j hj => hf (j + 1) (by omega)) (fun j hj => hg (j + 1) (by omega)) hs i (by omega)

theorem enc_succ_tail (b n : Nat) (f : Nat → Nat) :
    enc b (n + 1) f = enc b n f + b ^ n * f n := by
  induction n generalizing f with
  | zero => simp [enc]
  | succ n ih =>
    change f 0 + b * enc b (n + 1) (fun i => f (i + 1)) = _
    rw [ih, Nat.mul_add, Nat.pow_succ, ← Nat.add_assoc]; congr 1; ac_rfl

def dot : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | n + 1, w, f => dot n w f + w n * f n

theorem dot_head (n : Nat) (w f : Nat → Nat) :
    dot (n + 1) w f = w 0 * f 0 + dot n (fun j => w (j + 1)) (fun j => f (j + 1)) := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp only [dot] at ih ⊢; omega

theorem dot_numeric (n : Nat) (w v : Nat → Nat) : dot n w v = sum n (fun j => w j * v j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot, sum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    rw [ih]

theorem dot_congr (n : Nat) (w f g : Nat → Nat) (h : ∀ i < n, f i = g i) : dot n w f = dot n w g := by
  rw [dot_numeric, dot_numeric]
  apply list_sum_congr; intro i hi; rw [h i (List.mem_range.mp hi)]

theorem dot_le {t W F : Nat} {w v : Nat → Nat} (hw : ∀ j < t, w j ≤ W) (hf : ∀ j < t, v j ≤ F) :
    dot t w v ≤ t * (W * F) := by
  induction t with
  | zero => simp [dot]
  | succ t ih =>
    rw [dot, Nat.succ_mul]
    apply Nat.add_le_add (ih (fun j hj => hw j (by omega)) (fun j hj => hf j (by omega)))
    exact Nat.mul_le_mul (hw _ (by omega)) (hf _ (by omega))

theorem linear (n t B : Nat) (w : Nat → Nat) (f : Nat → Nat → Nat) :
    enc B n (fun i => dot t w (fun j => f j i)) = dot t w (fun j => enc B n (f j)) := by
  induction t with
  | zero => simp [dot, enc_zero]
  | succ t ih =>
    simp only [dot]
    rw [enc_add n B _ _, enc_scale n B (w t) (f t), ih]

theorem rounded {S B n : Nat} (hs : 0 < S) (hb : 0 < B) (x y rem : Nat → Nat)
    (hx : ∀ i < n, x i + (S - 1) < B) (hy : ∀ i < n, S * y i + rem i < B)
    (hr : ∀ i < n, rem i < S)
    (h : enc B n x + (S - 1) * enc B n (fun _ => 1) = S * enc B n y + enc B n rem) :
    ∀ i < n, (x i + (S - 1)) / S = y i := by
  have a : enc B n (fun i => x i + (S - 1)) = enc B n (fun i => S * y i + rem i) := by
    have hc := enc_scale n B (S - 1) (fun _ => 1)
    simp only [Nat.mul_one] at hc
    simpa only [enc_add, enc_scale, hc] using h
  intro i hi
  have e := enc_inject hb hx hy a i hi
  rw [e, Nat.mul_add_div hs, Nat.div_eq_of_lt (hr i hi), Nat.add_zero]

theorem dot_replay {n t B S W F Y : Nat} (hs : 0 < S) (hb : 0 < B)
    (w : Nat → Nat) (f : Nat → Nat → Nat) (y rem : Nat → Nat)
    (hw : ∀ j < t, w j ≤ W) (hf : ∀ j < t, ∀ i < n, f j i ≤ F)
    (hy : ∀ i < n, y i ≤ Y) (hr : ∀ i < n, rem i < S)
    (cap1 : t * (W * F) + S ≤ B) (cap2 : S * Y + S ≤ B)
    (h : dot t w (fun j => enc B n (f j)) + (S - 1) * enc B n (fun _ => 1) =
      S * enc B n y + enc B n rem) :
    ∀ i < n, ceilDiv (sum t (fun j => w j * f j i)) S = y i := by
  have h1 : ∀ i < n, dot t w (fun j => f j i) + (S - 1) < B := by
    intro i hi; have e := dot_le hw (fun j hj => hf j hj i hi); omega
  have h2 : ∀ i < n, S * y i + rem i < B := by
    intro i hi; have e := Nat.mul_le_mul_left S (hy i hi); have r := hr i hi; omega
  rw [← linear] at h
  have e := rounded hs hb (fun i => dot t w (fun j => f j i)) y rem h1 h2 hr h
  intro i hi
  unfold ceilDiv
  rw [← dot_numeric]
  have k : dot t w (fun j => f j i) + S - 1 = dot t w (fun j => f j i) + (S - 1) := by omega
  rw [k]; exact e i hi

/-! ### Bit-Slice & Fast 832-Bit Lane Primitives -/

def slice (s w x i : Nat) : Nat := (x / (2 ^ s) ^ i) % 2 ^ w
def mask (s w n : Nat) : Nat := enc (2 ^ s) n (fun _ => 2 ^ w - 1)

theorem slice_lt (s w x i : Nat) : slice s w x i < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem slice_next (s w x i : Nat) : slice s w x (i + 1) = slice s w (x / 2 ^ s) i := by
  unfold slice; rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm ((2 ^ s) ^ i)]

theorem read_mask (s w n x : Nat) (h : w ≤ s) :
    enc (2 ^ s) n (slice s w x) = x &&& mask s w n := by
  have lh : 2 ^ w - 1 < 2 ^ s := by
    have p : 0 < 2 ^ w := Nat.two_pow_pos _
    have l : 2 ^ w ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) h
    omega
  induction n generalizing x with
  | zero => simp [enc, mask]
  | succ n ih =>
    change slice s w x 0 + 2 ^ s * enc (2 ^ s) n (fun i => slice s w x (i + 1)) =
      x &&& (2 ^ w - 1 + 2 ^ s * mask s w n)
    simp only [slice_next, ih]
    rw [← Nat.mod_add_div (x &&& (2 ^ w - 1 + 2 ^ s * mask s w n)) (2 ^ s)]
    rw [Nat.and_div_two_pow, Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lh,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt lh, Nat.zero_add,
      Nat.and_two_pow_sub_one_eq_mod]
    simp [slice, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)]

theorem repunit (B n : Nat) (hb : 1 < B) : enc B n (fun _ => 1) * (B - 1) + 1 = B ^ n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    change (1 + B * enc B n (fun _ => 1)) * (B - 1) + 1 = B ^ (n + 1)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (B ^ n), ← ih,
      Nat.mul_add, Nat.mul_one]
    omega

def quickMask (s w n : Nat) : Nat :=
  (((1 <<< (s * n)) - 1) / ((1 <<< s) - 1)) * ((1 <<< w) - 1)

theorem quickMask_eq (s w n : Nat) (hs : 0 < s) : mask s w n = quickMask s w n := by
  have h : 1 < 2 ^ s := Nat.one_lt_two_pow (by omega)
  have a := repunit (2 ^ s) n h
  have b : enc (2 ^ s) n (fun _ => 1) * (2 ^ s - 1) = (2 ^ s) ^ n - 1 := by omega
  have c := Nat.div_eq_of_eq_mul_left (by omega : 0 < 2 ^ s - 1) b.symm
  have d := enc_scale n (2 ^ s) (2 ^ w - 1) (fun _ => 1)
  simp only [Nat.mul_one] at d
  simp only [quickMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]
  unfold mask; rw [d, c, Nat.mul_comm]

theorem slice_fast (s w x i : Nat) : slice s w x i = (x >>> (s * i)) &&& ((1 <<< w) - 1) := by
  simp [slice, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.pow_mul]

def stride : Nat := 832
def base : Nat := 2 ^ stride
def word (r i : Nat) : Nat := slice stride 256 r i
def atWidth (w n r : Nat) : Nat := r &&& mask stride w n
def allOne (n : Nat) : Nat := enc base n (fun _ => 1)

def qword (x i : Nat) : Nat := (x >>> (832 * i)) &&& ((1 <<< 256) - 1)
def qenc : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => qenc n f + (f n <<< (832 * n))

theorem word_fast (r i : Nat) : word r i = qword r i := slice_fast ..

theorem enc_fast (n : Nat) (f : Nat → Nat) : enc base n f = qenc n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [enc_succ_tail, ih, qenc, Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_comm (f n)]; rfl

theorem width_fast (w n x : Nat) : atWidth w n x = x &&& quickMask 832 w n := by
  unfold atWidth; rw [quickMask_eq _ _ _ (by decide)]; rfl

theorem ones_fast (n : Nat) : allOne n = quickMask 832 1 n :=
  quickMask_eq stride 1 n (by decide)

def dotBand (t n w : Nat) (c : Nat → Nat) : Nat :=
  dot t (word w) (fun j => atWidth 256 n (c j)) + (unit - 1) * allOne n

def BandCorrect (t n w : Nat) (c : Nat → Nat) (out : Nat) : Prop :=
  let x := dotBand t n w c
  x = unit * atWidth 256 n out + atWidth 224 n x

theorem checked_band {t n w : Nat} (ht : t ≤ 114) (c : Nat → Nat) (out : Nat)
    (h : BandCorrect t n w c out) :
    ∀ i < n, round (sum t (fun j => word w j * word (c j) i)) = word out i := by
  let r := dotBand t n w c
  have ec (u : Nat) : enc base n (word u) = atWidth 256 n u := read_mask _ _ _ _ (by decide)
  have er : enc base n (slice stride 224 r) = atWidth 224 n r := read_mask _ _ _ _ (by decide)
  have cap : t * (2 ^ 256 * 2 ^ 256) + unit ≤ base :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _).trans (by decide)
  apply dot_replay (S := unit) (W := 2 ^ 256) (F := 2 ^ 256) (Y := 2 ^ 256) (by decide) (by decide)
    (word w) (fun j => word (c j)) (word out) (slice stride 224 r)
    (fun _ _ => (slice_lt ..).le) (fun _ _ _ _ => (slice_lt ..).le)
    (fun _ _ => (slice_lt ..).le) (fun _ _ => slice_lt ..) cap (by decide)
  simp only [ec, er]; exact h

def matrix (q : Nat) (rows : Vec) : Mat :=
  tab (q + 1) (fun z => tab (z + 1) (word (rows.getD z 0)))

theorem read_matrix (q : Nat) (rows : Vec) {z i : Nat} (hz : z ≤ q) (hi : i ≤ z) :
    read (matrix q rows) z i = word (rows.getD z 0) i := by
  have h1 : z < q + 1 := by omega
  have h2 : i < z + 1 := by omega
  simp [read, matrix, tab, Array.getD, h1, h2]

def DiagonalCorrect (q b : Nat) (rows : Vec) (diag : Nat) : Prop :=
  enc base (q - b + 1) (fun j => word (rows.getD (j + b) 0) j) = atWidth 256 (q - b + 1) diag

theorem diagonal {q b : Nat} (rows : Vec) (d : Nat) (h : DiagonalCorrect q b rows d) :
    ∀ j < q - b + 1, word (rows.getD (j + b) 0) j = word d j := by
  have e := read_mask stride 256 (q - b + 1) d (by decide)
  apply enc_inject (B := base) (by decide) _ _ (h.trans e.symm)
  all_goals intro i _; exact (slice_lt ..).trans_le (by decide : 2 ^ 256 ≤ base)

theorem scalar_step (q : Nat) (p : Mat) (k : Tensor) (old : Mat) (t y : Nat → Nat → Nat)
    (ht : ∀ z ≤ q, ∀ j ≤ z, round (sum (q - z + 1) (fun b => read p (q - z) b * read old (j + b) j)) = t z j)
    (hy : ∀ z ≤ q, ∀ m ≤ z, round (sum (z + 1) (fun j => read (k.getD z #[]) m j * t z j)) = y z m) :
    step q p k old = tab (q + 1) (fun z => tab (z + 1) (y z)) := by
  unfold step
  apply tab_pair; intro z hz
  have hz' : z ≤ q := by omega
  change tab (z + 1) (fun m => _) = _
  have he : tab (z + 1) (fun j => round (sum (q - z + 1) (fun b => read p (q - z) b * read old (j + b) j))) =
      tab (z + 1) (t z) := tab_pair _ (fun j hj => ht z hz' j (by omega))
  rw [he]
  apply tab_pair; intro m hm
  have he' : ∀ j, j ∈ List.range (z + 1) → (tab (z + 1) (t z)).getD j 0 = t z j := by
    intro j hj; have hlen := List.mem_range.mp hj; simp [tab, Array.getD, hlen]
  have hh : sum (z + 1) (fun j => read (k.getD z #[]) m j * (tab (z + 1) (t z)).getD j 0) =
      sum (z + 1) (fun j => read (k.getD z #[]) m j * t z j) := by
    unfold sum; apply list_sum_congr; intro j h; rw [he' j h]
  rw [hh]; exact hy z hz' m (by omega)

def WeightsCorrect (q : Nat) (p : Mat) (pw : Vec) : Prop :=
  ∀ z ≤ q, ∀ j ≤ z, read p z j = word (pw.getD z 0) j

def KernelCorrect (q : Nat) (k : Tensor) (cols : Mat) : Prop :=
  ∀ z ≤ q, ∀ m ≤ z, ∀ j ≤ z, read (k.getD z #[]) m j = word (read cols z j) m

def StepInput (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat) : Prop :=
  (∀ b ≤ q, DiagonalCorrect q b rows (ds.getD b 0)) ∧
  (∀ z ≤ q, BandCorrect (q - z + 1) (z + 1) (pw.getD (q - z) 0) (ds.getD · 0) (tmp.getD z 0)) ∧
  (∀ z ≤ q, BandCorrect (z + 1) (z + 1) (tmp.getD z 0) (read cols z) (output.getD z 0))

theorem mat_step {q : Nat} (hq : q ≤ 113) (p : Mat) (k : Tensor)
    (pw rows ds tmp output : Vec) (cols : Mat) (hp : WeightsCorrect q p pw)
    (hk : KernelCorrect q k cols) (input : StepInput q pw rows ds tmp output cols) :
    step q p k (matrix q rows) = matrix q output := by
  obtain ⟨hd, ht, ho⟩ := input
  apply scalar_step q p k (matrix q rows)
    (fun z j => word (tmp.getD z 0) j) (fun z m => word (output.getD z 0) m)
  · intro z hz j hj
    have e := checked_band (by omega : q - z + 1 ≤ 114) _ _ (ht z hz) j (by omega)
    rw [← e]; congr 1
    apply list_sum_congr; intro b hb
    have bsmall := List.mem_range.mp hb
    rw [hp _ (by omega) _ (by omega), read_matrix _ _ (by omega) (by omega)]
    rw [diagonal rows _ (hd b (by omega)) j (by omega)]
  · intro z hz m hm
    have e := checked_band (by omega : z + 1 ≤ 114) _ _ (ho z hz) m (by omega)
    rw [← e]; congr 1
    apply list_sum_congr; intro j hj
    have hjs := List.mem_range.mp hj
    rw [hk _ hz _ hm _ (by omega), Nat.mul_comm]

/-! ### Streaming Boolean Step Checker (`streamI`) & Range Combinators -/

def diagOK (q b : Nat) (rows : Vec) (d : Nat) : Bool :=
  decide (enc base (q - b + 1) (fun j => word (rows.getD (j + b) 0) j) = atWidth 256 (q - b + 1) d)

def bandOK (t n w : Nat) (c : Nat → Nat) (y : Nat) : Bool :=
  let x := dotBand t n w c
  decide (x = unit * atWidth 256 n y + atWidth 224 n x)

def checkI (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat) (z : Nat) : Bool :=
  diagOK q z rows (ds.getD z 0) &&
  bandOK (q - z + 1) (z + 1) (pw.getD (q - z) 0) (ds.getD · 0) (tmp.getD z 0) &&
  bandOK (z + 1) (z + 1) (tmp.getD z 0) (read cols z) (output.getD z 0)

theorem checkI_correct (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat)
    (all : ∀ z ≤ q, checkI q pw rows ds tmp output cols z = true) :
    StepInput q pw rows ds tmp output cols := by
  have h (z : Nat) (hz : z ≤ q) := all z hz
  simp only [checkI, diagOK, bandOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨fun z hz => (h z hz).1.1, fun z hz => (h z hz).1.2, fun z hz => (h z hz).2⟩

def rangeCheck (a n : Nat) (f : Nat → Bool) : Bool := (List.range n).all (fun i => f (a + i))

theorem checked_range {a n : Nat} {f : Nat → Bool} (h : rangeCheck a n f = true) {i : Nat}
    (lo : a ≤ i) (hi : i < a + n) : f i = true := by
  have e := List.all_eq_true.mp h (i - a) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using e

theorem concatenate {f : Nat → Bool} (a n m : Nat)
    (left : rangeCheck a n f = true) (right : rangeCheck (a + n) m f = true) :
    rangeCheck a (n + m) f = true := by
  apply List.all_eq_true.mpr; intro i hi
  have hi' := List.mem_range.mp hi
  by_cases h : i < n
  · apply checked_range left <;> omega
  · apply checked_range right <;> omega

def qdiag (q b : Nat) (rows : Vec) (v : Nat) : Bool :=
  decide (qenc (q - b + 1) (fun j => qword (rows.getD (j + b) 0) j) =
    v &&& quickMask 832 256 (q - b + 1))

def qband (t n w : Nat) (c : Nat → Nat) (out : Nat) : Bool :=
  let m := quickMask 832 256 n
  let x := dot t (qword w) (fun j => c j &&& m) + (unit - 1) * quickMask 832 1 n
  decide (x = unit * (out &&& m) + (x &&& quickMask 832 224 n))

theorem qdiag_eq (q b : Nat) (rs : Vec) (d : Nat) : diagOK q b rs d = qdiag q b rs d := by
  simp only [diagOK, qdiag, enc_fast, word_fast, width_fast]

theorem qband_eq (t n w : Nat) (c : Nat → Nat) (o : Nat) : bandOK t n w c o = qband t n w c o := by
  simp only [bandOK, dotBand, qband, width_fast, ones_fast, funext (word_fast w)]

def seqDot : Nat → Nat → Nat → Nat → List Nat → Nat
  | 0, _, _, _, _ => 0
  | _ + 1, _, _, _, [] => 0
  | t + 1, i, w, m, x :: xs => qword w i * (x &&& m) + seqDot t (i + 1) w m xs

theorem seqDot_eq (t i w m : Nat) (l : List Nat) :
    seqDot t i w m l = dot t (fun j => qword w (i + j)) (fun j => (l[j]?.getD 0) &&& m) := by
  induction t generalizing i l with
  | zero => rfl
  | succ t ih =>
    rw [dot_head]
    cases l with
    | nil =>
      simp only [List.getElem?_nil, Option.getD_none, Nat.zero_and, Nat.mul_zero, Nat.zero_add, seqDot]
      clear ih
      induction t with
      | zero => rfl
      | succ k ihk => simp [dot, ← ihk]
    | cons x xs =>
      simp only [seqDot, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero, List.getElem?_cons_succ]
      rw [ih]; simp only [Nat.add_assoc, Nat.add_comm 1]

theorem array_get (a : Vec) (i : Nat) : a.getD i 0 = a.toList[i]?.getD 0 := by
  by_cases hi : i < a.size <;> simp [Array.getD, hi]

def listBand (t n w : Nat) (a : Vec) (out : Nat) : Bool :=
  let m := quickMask 832 256 n
  let x := seqDot t 0 w m a.toList + (unit - 1) * quickMask 832 1 n
  decide (x = unit * (out &&& m) + (x &&& quickMask 832 224 n))

theorem listBand_eq (t n w : Nat) (a : Vec) (out : Nat) :
    qband t n w (a.getD · 0) out = listBand t n w a out := by
  simp only [qband, listBand, seqDot_eq, Nat.zero_add, array_get]

def diagonalList : Nat → Nat → List Nat → Nat
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | n + 1, i, x :: xs => (qword x i <<< (832 * i)) + diagonalList n (i + 1) xs

theorem enc_dot (n : Nat) (f : Nat → Nat) :
    qenc n f = dot n (fun _ => 1) (fun i => f i <<< (832 * i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qenc, dot, ih]

theorem diagonal_list_eq (n a : Nat) (l : List Nat) :
    diagonalList n a l = dot n (fun _ => 1) (fun j => qword (l[j]?.getD 0) (a + j) <<< (832 * (a + j))) := by
  induction n generalizing a l with
  | zero => rfl
  | succ n ih =>
    rw [dot_head]
    cases l with
    | nil =>
      simp only [diagonalList, List.getElem?_nil, Option.getD_none, qword, Nat.zero_shiftRight,
        Nat.zero_and, Nat.zero_shiftLeft, Nat.mul_zero, Nat.zero_add]
      clear ih
      induction n with
      | zero => rfl
      | succ k ihk => simp [dot, ← ihk]
    | cons x xs =>
      simp only [diagonalList, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero,
        List.getElem?_cons_succ, Nat.one_mul]
      rw [ih]; simp only [Nat.add_assoc, Nat.add_comm 1]

def streamDiag (q b : Nat) (rows : Vec) (out : Nat) : Bool :=
  decide (diagonalList (q - b + 1) 0 (rows.toList.drop b) = out &&& quickMask 832 256 (q - b + 1))

theorem stream_diag_eq (q b : Nat) (a : Vec) (out : Nat) :
    qdiag q b a out = streamDiag q b a out := by
  simp only [qdiag, streamDiag, diagonal_list_eq, enc_dot, List.getElem?_drop, Nat.zero_add,
    array_get, Nat.add_comm b]

def streamI (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat) (z : Nat) : Bool :=
  streamDiag q z rows (ds.getD z 0) &&
  listBand (q - z + 1) (z + 1) (pw.getD (q - z) 0) ds (tmp.getD z 0) &&
  listBand (z + 1) (z + 1) (tmp.getD z 0) (cols.getD z #[]) (output.getD z 0)

theorem stream_correct (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat) (z : Nat) :
    checkI q pw rows ds tmp output cols z = streamI q pw rows ds tmp output cols z := by
  have col : read cols z = (fun j => (cols.getD z #[]).getD j 0) := rfl
  simp only [checkI, streamI, qdiag_eq, qband_eq, col, listBand_eq, stream_diag_eq]

/-! ### Weights, Transpose, Guarded & Guardless Kernel Checkers -/

def WeightOK (d n r : Nat) : Bool :=
  (List.range (n + 1)).all (fun j => bin d n j == word r j) && decide (r < base ^ (n + 1))

theorem weight_value {d n r : Nat} (h : WeightOK d n r = true) (i : Nat) :
    bin d n i = word r i := by
  simp only [WeightOK, Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases hi : i < n + 1
  · simpa using List.all_eq_true.mp h.1 i (List.mem_range.mpr hi)
  · have he : r < base ^ i := h.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt : n < i := by omega
    change r < (2 ^ stride) ^ i at he
    simp [bin, hlt, word, slice, Nat.div_eq_of_lt he]

theorem weights_full {d q : Nat} (pw : Vec) (h : ∀ n ≤ q, WeightOK d n (pw.getD n 0) = true) :
    ∀ n ≤ q, ∀ i, read (bins d q) n i = word (pw.getD n 0) i := by
  intro n hn i
  exact (read_bins_full _ _ _ _ hn).trans (weight_value (h n hn) i)

theorem weights_correct_of_ok {d q : Nat} (pw : Vec) (h : ∀ n ≤ q, WeightOK d n (pw.getD n 0) = true) :
    WeightsCorrect q (bins d q) pw :=
  fun z hz j _ => weights_full pw h z hz j

def transposeOK (z j : Nat) (rows : Vec) (c : Nat) : Bool :=
  decide (enc base (z + 1) (fun m => word (rows.getD m 0) j) = atWidth 256 (z + 1) c)

def fastTranspose (z j : Nat) (rows : Vec) (out : Nat) : Bool :=
  decide (qenc (z + 1) (fun m => qword (rows.getD m 0) j) = out &&& quickMask 832 256 (z + 1))

theorem transpose_fast (z j : Nat) (rows : Vec) (c : Nat) :
    transposeOK z j rows c = fastTranspose z j rows c := by
  simp only [transposeOK, fastTranspose, enc_fast, word_fast, width_fast]

theorem transpose_cell {z j : Nat} (rows : Vec) (c : Nat) (h : transposeOK z j rows c = true) :
    ∀ m < z + 1, word (rows.getD m 0) j = word c m := by
  unfold transposeOK at h
  have he : enc base (z + 1) (fun m => word (rows.getD m 0) j) = enc base (z + 1) (word c) :=
    (of_decide_eq_true h).trans (read_mask stride 256 (z + 1) c (by decide)).symm
  apply enc_inject (B := base) (by decide) _ _ he
  all_goals intro m _; exact (slice_lt ..).trans_le (by decide : 2 ^ 256 ≤ base)

def shifted (x v : Nat) : Nat := x * base ^ v

theorem shift_fast (r v : Nat) : shifted r v = r <<< (832 * v) := by
  simp only [shifted, Nat.shiftLeft_eq, Nat.pow_mul]; rfl

theorem shifted_cell (x v j : Nat) :
    word (shifted x v) j = if v ≤ j then word x (j - v) else 0 := by
  change (x * base ^ v / base ^ j) % 2 ^ 256 = _
  by_cases hv : v ≤ j
  · rw [if_pos hv]
    change _ = (x / base ^ (j - v)) % 2 ^ 256
    have e : base ^ j = base ^ (j - v) * base ^ v := by rw [← Nat.pow_add]; congr 1; omega
    rw [e, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]
  · rw [if_neg hv]
    have e : base ^ v = base ^ (v - j - 1) * base * base ^ j := by
      rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    rw [e, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    have hd : 2 ^ 256 ∣ base := by decide
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hd _) _)

/-- Generic guarded kernel checker parameterized by `loc : Nat → Nat → Nat` (`≤ unit`). -/
def fastKernelG (loc : Nat → Nat → Nat) (z m wm pm out : Nat) : Bool :=
  let n := z + 1; let mask256 := quickMask 832 256 n
  let x := dot (m + 1) (fun v => qword wm v * loc m v)
    (fun v => (pm <<< (832 * v)) &&& mask256) + (unit * unit - 1) * quickMask 832 1 n
  decide (x = unit * unit * (out &&& mask256) + (x &&& quickMask 832 448 n))

theorem checked_fastKernelG {loc : Nat → Nat → Nat} (hloc : ∀ m v, loc m v ≤ unit)
    {z m : Nat} (hz : z ≤ 113) (hm : m ≤ z) (wm pm out : Nat)
    (h : fastKernelG loc z m wm pm out = true) :
    ∀ j ≤ z, round2 (sum (m + 1) (fun v =>
      if v ≤ j then word wm v * loc m v * word pm (j - v) else 0)) = word out j := by
  let x := dot (m + 1) (fun v => word wm v * loc m v) (fun v => atWidth 256 (z + 1) (shifted pm v)) +
    (unit * unit - 1) * allOne (z + 1)
  have hx : x = unit * unit * atWidth 256 (z + 1) out + atWidth 448 (z + 1) x := by
    have h' := of_decide_eq_true h
    simpa only [x, fastKernelG, word_fast, width_fast, shift_fast, ones_fast] using h'
  have hw : ∀ v < m + 1, word wm v * loc m v ≤ 2 ^ 256 * unit :=
    fun v _ => Nat.mul_le_mul (slice_lt ..).le (hloc _ _)
  have hj : ∀ j < z + 1, ceilDiv (sum (m + 1) (fun v => (word wm v * loc m v) * word (shifted pm v) j))
      (unit * unit) = word out j := by
    apply dot_replay (B := base) (S := unit * unit) (W := 2 ^ 256 * unit) (F := 2 ^ 256) (Y := 2 ^ 256)
      (by decide) (by decide) (fun v => word wm v * loc m v) (fun v => word (shifted pm v))
      (word out) (slice stride 448 x) hw (fun _ _ _ _ => (slice_lt ..).le)
      (fun _ _ => (slice_lt ..).le) (fun _ _ => slice_lt ..)
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show m + 1 ≤ 114 by omega)) _).trans (by decide)
    · decide
    · have ec (r : Nat) : enc base (z + 1) (word r) = atWidth 256 (z + 1) r := read_mask _ _ _ _ (by decide)
      have er : enc base (z + 1) (slice stride 448 x) = atWidth 448 (z + 1) x := read_mask _ _ _ _ (by decide)
      simp only [ec, er]; exact hx
  intro j hjz
  rw [← hj j (by omega)]; congr 1
  apply list_sum_congr; intro v _
  rw [shifted_cell]; split <;> simp

/-- Generic guardless kernel checker parameterized by `loc : Nat → Nat → Nat → Nat` (`loc v o u ≤ unit`).
    For `m > mCut` where `loc = unit`, collapses to a single shift; for `m ≤ mCut`, encodes each `v`-shifted
    product row `a ↦ word pm a * loc v (m - v) (z - m - a)` in 832-bit lanes (`≤ 2^480` per lane). -/
def fastKernelGL (loc : Nat → Nat → Nat → Nat) (mCut : Nat) (z m wm pm out : Nat) : Bool :=
  let n := z + 1; let mask256 := quickMask 832 256 n
  let x :=
    (if m ≤ mCut then
      dot (m + 1) (qword wm) (fun v =>
        qenc n (fun j => if v ≤ j then qword pm (j - v) * loc v (m - v) (z - m - (j - v)) else 0))
    else
      dot (m + 1) (fun v => qword wm v * unit) (fun v => (pm <<< (832 * v)) &&& mask256)) +
    (unit * unit - 1) * quickMask 832 1 n
  decide (x = unit * unit * (out &&& mask256) + (x &&& quickMask 832 448 n))

theorem checked_fastKernelGL {loc : Nat → Nat → Nat → Nat} {mCut : Nat}
    (hloc : ∀ v o u, loc v o u ≤ unit)
    (hcut : ∀ v o u, mCut < v + o → loc v o u = unit)
    {z m : Nat} (hz : z ≤ 113) (hm : m ≤ z) (wm pm out : Nat)
    (h : fastKernelGL loc mCut z m wm pm out = true) :
    ∀ j ≤ z, round2 (sum (m + 1) (fun v =>
      if v ≤ j then word wm v * loc v (m - v) (z - m - (j - v)) * word pm (j - v) else 0)) = word out j := by
  by_cases hmcut : m ≤ mCut
  · let f (v j : Nat) : Nat := if v ≤ j then word pm (j - v) * loc v (m - v) (z - m - (j - v)) else 0
    let x := dot (m + 1) (word wm) (fun v => enc base (z + 1) (f v)) + (unit * unit - 1) * allOne (z + 1)
    have hx : x = unit * unit * atWidth 256 (z + 1) out + atWidth 448 (z + 1) x := by
      have h' := of_decide_eq_true h
      simp only [hmcut, ↓reduceIte] at h'
      have hfeq : (fun v => qenc (z + 1) (fun j => if v ≤ j then qword pm (j - v) * loc v (m - v) (z - m - (j - v)) else 0)) =
          (fun v => enc base (z + 1) (f v)) := by
        funext v; simp only [f, enc_fast, word_fast]
      have hw' : qword wm = word wm := funext (fun i => (word_fast wm i).symm)
      simpa only [x, hfeq, hw', width_fast, ones_fast] using h'
    have hf : ∀ v < m + 1, ∀ j < z + 1, f v j ≤ 2 ^ 256 * unit := by
      intro v _ j _
      unfold f; split_ifs
      · exact Nat.mul_le_mul (slice_lt ..).le (hloc _ _ _)
      · exact Nat.zero_le _
    have hj : ∀ j < z + 1, ceilDiv (sum (m + 1) (fun v => word wm v * f v j)) (unit * unit) = word out j := by
      apply dot_replay (B := base) (S := unit * unit) (W := 2 ^ 256) (F := 2 ^ 256 * unit) (Y := 2 ^ 256)
        (by decide) (by decide) (word wm) f (word out) (slice stride 448 x)
        (fun _ _ => (slice_lt ..).le) hf (fun _ _ => (slice_lt ..).le) (fun _ _ => slice_lt ..)
      · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show m + 1 ≤ 114 by omega)) _).trans (by decide)
      · decide
      · have ec : enc base (z + 1) (word out) = atWidth 256 (z + 1) out := read_mask _ _ _ _ (by decide)
        have er : enc base (z + 1) (slice stride 448 x) = atWidth 448 (z + 1) x := read_mask _ _ _ _ (by decide)
        simp only [ec, er]; exact hx
    intro j hjz
    rw [← hj j (by omega)]; congr 1
    apply list_sum_congr; intro v _
    unfold f; split_ifs <;> ring
  · have hg : fastKernelG (fun _ _ => unit) z m wm pm out = true := by
      unfold fastKernelGL at h
      simp only [hmcut, ↓reduceIte] at h
      exact h
    have hres := checked_fastKernelG (loc := fun _ _ => unit) (fun _ _ => le_rfl) hz hm wm pm out hg
    intro j hjz
    rw [← hres j hjz]; congr 1
    apply list_sum_congr; intro v hv
    have hv' := List.mem_range.mp hv
    have hvo : mCut < v + (m - v) := by omega
    rw [hcut v (m - v) (z - m - (j - v)) hvo]

/-! ### Start, Root, and Lower-6 Diagonal-Max Checkers -/

def StartOK (z : Nat) (r e : Nat) : Bool :=
  decide (atWidth 256 (z + 1) r = atWidth 256 (z + 1) e)

def fastStartOK (z : Nat) (r e : Nat) : Bool :=
  let m := quickMask 832 256 (z + 1)
  decide ((r &&& m) = (e &&& m))

theorem startOK_fast (z r e : Nat) : StartOK z r e = fastStartOK z r e := by
  simp only [StartOK, fastStartOK, width_fast]

theorem start_correct_gen (d q : Nat) (loc : Nat → Nat → Nat) (s : Vec) (ends : Nat)
    (he : ∀ m ≤ q, round (sum (m + 1) (fun v => bin d m v * loc m v)) = word ends m)
    (hs : ∀ z ≤ q, StartOK z (s.getD z 0) ends = true) :
    tab (q + 1) (fun z => tab (z + 1) (fun m => round (sum (m + 1) (fun v => read (bins d q) m v * loc m v)))) =
      matrix q s := by
  unfold matrix
  apply tab_pair; intro z hz
  apply tab_pair; intro m hm
  have hze : z ≤ q := by omega
  have hme : m ≤ q := by omega
  have e : enc base (z + 1) (word (s.getD z 0)) = enc base (z + 1) (word ends) :=
    (read_mask stride 256 (z + 1) _ (by decide)).trans
      ((of_decide_eq_true (hs z hze)).trans (read_mask stride 256 (z + 1) _ (by decide)).symm)
  have ee := enc_inject (by decide : 0 < base)
    (fun _ _ => (slice_lt ..).trans_le (by decide : 2 ^ 256 ≤ base))
    (fun _ _ => (slice_lt ..).trans_le (by decide : 2 ^ 256 ≤ base)) e m hm
  change word (s.getD z 0) m = word ends m at ee
  rw [ee, ← he m hme]; congr 1
  apply list_sum_congr; intro v _
  rw [read_bins_full _ _ _ _ hme]

def rootRaw (q : Nat) (p a out : Vec) : Nat :=
  round2 (dot (q + 1) (word (p.getD q 0)) (fun z => dot (z + 1) (word (a.getD z 0)) (word (out.getD z 0))))

theorem root_correct {q : Nat} (p a out : Vec)
    (hp : ∀ z ≤ q, WeightOK 16 z (p.getD z 0) = true)
    (ha : ∀ z ≤ q, WeightOK 2 z (a.getD z 0) = true) :
    initial q (bins 16 q) (bins 2 q) (matrix q out) = rootRaw q p a out := by
  unfold initial rootRaw; congr 1
  rw [dot_numeric]
  apply list_sum_congr; intro z hz
  have hzs := List.mem_range.mp hz
  have hz' : z ≤ q := by omega
  rw [dot_numeric]
  have factor (n c : Nat) (f : Nat → Nat) : sum n (fun j => c * f j) = c * sum n f := by
    induction n with
    | zero => simp [sum]
    | succ n ih =>
      simp only [sum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      rw [ih, Nat.mul_add]
  rw [← factor]
  apply list_sum_congr; intro m hm
  have hms := List.mem_range.mp hm
  rw [read_matrix _ _ hz' (by omega), weights_full p hp _ (by omega), weights_full a ha _ hz', Nat.mul_assoc]

def rootRowOK (z : Nat) (a s sums : Vec) : Bool :=
  decide (dot (z + 1) (qword (a.getD z 0)) (qword (s.getD z 0)) = sums.getD z 0)

def rootLast (q : Nat) (p sums : Vec) : Nat :=
  round2 (dot (q + 1) (qword (p.getD q 0)) (sums.getD · 0))

theorem root_rows (q : Nat) (p a s sums : Vec)
    (h : ∀ z ≤ q, rootRowOK z a s sums = true) : rootRaw q p a s = rootLast q p sums := by
  unfold rootRaw rootLast; congr 1
  rw [dot_numeric, dot_numeric]
  apply list_sum_congr; intro z hz
  have hz' : z ≤ q := by have := List.mem_range.mp hz; omega
  rw [word_fast]
  have hrow := of_decide_eq_true (h z hz')
  have hdot : dot (z + 1) (word (a.getD z 0)) (word (s.getD z 0)) =
      dot (z + 1) (qword (a.getD z 0)) (qword (s.getD z 0)) := by
    rw [dot_numeric, dot_numeric]; apply list_sum_congr; intro m _; simp only [word_fast]
  rw [hdot, hrow]

/-- Checks that in row `z` of snapshot `s5`, the diagonal entry `m = z` dominates all `m ≤ z`. -/
def rowMaxOK (z : Nat) (row : Nat) : Bool :=
  (List.range (z + 1)).all (fun m => decide (qword row m ≤ qword row z))

theorem rowMax_le {z row m : Nat} (h : rowMaxOK z row = true) (hm : m ≤ z) :
    word row m ≤ word row z := by
  have he := of_decide_eq_true (List.all_eq_true.mp h m (List.mem_range.mpr (by omega)))
  simpa only [word_fast] using he

/-- Exact Lower-6 extraction from snapshot `s5` (round 6..11 bound for Term 2 of the Firewall Theorem). -/
def lower6Raw (q : Nat) (p s5 : Vec) : Nat :=
  round (dot (q + 1) (qword (p.getD q 0)) (fun z => qword (s5.getD z 0) z))

theorem lower6_bound {q : Nat} (p s5 : Vec) (hp : ∀ z ≤ q, WeightOK 16 z (p.getD z 0) = true)
    (hmax : ∀ z ≤ q, rowMaxOK z (s5.getD z 0) = true) (pick : Nat → Nat) (hpick : ∀ z ≤ q, pick z ≤ z) :
    round (sum (q + 1) (fun z => read (bins 16 q) q z * read (matrix q s5) z (pick z))) ≤
      lower6Raw q p s5 := by
  unfold lower6Raw round ceilDiv
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  rw [dot_numeric, sum_eq, sum_eq]
  apply Finset.sum_le_sum; intro z hz
  have hz' : z ≤ q := by have := Finset.mem_range.mp hz; omega
  rw [weights_full p hp q le_rfl z, read_matrix q s5 hz' (hpick z hz'), word_fast, word_fast]
  exact Nat.mul_le_mul_left _ (by simpa only [word_fast] using rowMax_le (hmax z hz') (hpick z hz'))

theorem upto_zero {p : Nat → Prop} : ∀ i < 0, p i := by omega
theorem upto_next {n : Nat} {p : Nat → Prop} (prev : ∀ i < n, p i) (last : p n) :
    ∀ i < n + 1, p i := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with h | h
  · exact prev i h
  · simpa [h] using last

theorem sum_up (u : Nat) {p : Nat → Prop} (hs : ∀ i < u + 1, p i) : ∀ i ≤ u, p i :=
  fun i hi => hs i (by omega)

end Lane

/-! ### Fast Witness Packing Helpers (Untrusted Elaborator Side) -/

namespace Fast

def dig (s x i : Nat) : Nat := (x >>> (s * i)) &&& (2 ^ s - 1)
def ones (s n : Nat) : Nat := (2 ^ (s * n) - 1) / (2 ^ s - 1)
def pack (s n : Nat) (f : Nat → Nat) : Nat := sum n (fun i => f i <<< (s * i))
def bins (d q : Nat) : Vec := tab (q + 1) fun n => pack 704 (n + 1) (bin d n)
def roundpack (x u : Nat) : Nat := (((x + (2 ^ 224 - 1) * u) >>> 224) &&& ((2 ^ 256 - 1) * u))

def reenc (src n x : Nat) : Nat := Id.run do
  let mut out := 0
  for j in [0:n] do
    out := out + (dig src x j <<< (832 * j))
  return out

def widePack (n : Nat) (f : Nat → Nat) : Nat := Id.run do
  let mut out := 0
  for j in [0:n] do out := out + (f j <<< (832 * j))
  return out

end Fast

end ShrincsGolfCandidate.F5_2871.OccNumeric
