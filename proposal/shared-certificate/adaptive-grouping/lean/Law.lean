import SphincsProof.Instance

/-!
# Finite reuse laws

Taking the expectation of an exponential polynomial only uses linearity.
The reuse law enters through its binomial moments, or just its probability
generating function (PGF) for FORS. The higher moments are given by formal
derivatives of the same polynomial. Convolution lets us compute the PGF for
a sum of independent counts. All identities hold for rational weights;
positivity and normalization are not needed.
-/

namespace SphincsProof

/-- The generating function of the weights `P 0, …, P N`, evaluated at `z`. -/
def pgf (N : Nat) (P : Nat → Rat) (z : Rat) : Rat :=
  ∑ γ in range (N + 1), P γ * z ^ γ

/-- The generating function weighted by the binomial moment `(γ choose j)`. -/
def choose_mgf (N : Nat) (P : Nat → Rat) (j : Nat) (z : Rat) : Rat :=
  ∑ γ in range (N + 1), P γ * ((choose γ j : Rat) * z ^ γ)

/-- The zeroth binomial moment is the ordinary generating function, at every argument. -/
theorem choose_mgf_zero (N : Nat) (P : Nat → Rat) : choose_mgf N P 0 = pgf N P := by
  funext z
  simp [choose_mgf, pgf, choose_zero_right]

/-- The expectation of an exponential polynomial under any finite law is the
sum of its coefficients times the corresponding binomial moments of that law. -/
theorem exp_poly_closed_of_law (N : Nat) (P : Nat → Rat) (m : Nat)
    (d : Nat → Nat) (c : Nat → Nat → Rat) (z : Nat → Rat)
    : ∑ γ in range (N + 1), P γ
          * ∑ i in range m, ∑ j in range (d i + 1), c i j * ((choose γ j : Rat) * (z i) ^ γ)
      = ∑ i in range m, ∑ j in range (d i + 1), c i j * choose_mgf N P j (z i) := by
  rw [sum_rat_distribute]
  refine sum_rat_congr (fun i _ => ?_)
  rw [sum_rat_distribute]
  refine sum_rat_congr (fun j _ => ?_)
  unfold choose_mgf
  rw [← sum_rat_mul_const]
  exact sum_rat_congr (fun γ _ => by grind)

/-- Specializing the law to a binomial and evaluating its moments recovers
the statement of `exp_poly_binomial_closed`. -/
theorem exp_poly_binomial_closed_of_law
    (p : Rat) (m q : Nat) (d : Nat → Nat) (c : Nat → Nat → Rat) (z : Nat → Rat)
    : ∑ γ in range (q + 1), binom_pmf p q γ
          * ∑ i in range m, ∑ j in range (d i + 1), c i j * ((choose γ j : Rat) * (z i) ^ γ)
      = ∑ i in range m, ∑ j in range (d i + 1),
          c i j * ((choose q j : Rat) * (p * z i) ^ j * (1 - p + p * z i) ^ (q - j)) := by
  simpa only [choose_mgf, choose_moment] using exp_poly_closed_of_law q (binom_pmf p q) m d c z

/-- The PGF of a binomial count with `q` trials is `(1 - p + p*z)^q`. -/
theorem pgf_binom_pmf (p : Rat) (q : Nat) (z : Rat)
    : pgf q (binom_pmf p q) z = (1 - p + p * z) ^ q := by
  rw [← choose_mgf_zero]
  simpa [choose_mgf, choose_zero_right] using choose_moment p z q 0

/-- For any reuse law, the FORS expectation uses only the values of its PGF
at the `k + 1` bases `(1 - 2^(-a))^i`. -/
theorem fors_closed_of_law (a k N : Nat) (P : Nat → Rat)
    : ∑ γ in range (N + 1), dark_side a k γ * P γ
      = ∑ i in range (k + 1), (choose k i : Rat) * (-1 : Rat) ^ i * pgf N P ((1 - p2 a) ^ i) := by
  rw [sum_rat_congr (fun γ _ => (Rat.mul_comm (dark_side a k γ) (P γ)).trans
    (congrArg (P γ * ·) (dark_side_exp_poly a k γ)))]
  simpa only [sum_rat_succ 0, sum_rat_zero, Rat.zero_add, choose_zero_right, natCast_one,
    Rat.one_mul, choose_mgf_zero] using
    exp_poly_closed_of_law N P (k + 1) (fun _ => 0)
      (fun i _ => (choose k i : Rat) * (-1 : Rat) ^ i) (fun i => (1 - p2 a) ^ i)

/-! ## Binomial moments as formal derivatives -/

/-- The natural factorial, with `0! = 1`. -/
def factorial : Nat → Nat
  | 0 => 1
  | j + 1 => (j + 1) * factorial j

/-- A factorial is positive, so the derivative formula can divide by it. -/
theorem factorial_pos (j : Nat) : 0 < factorial j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih => exact Nat.mul_pos (Nat.succ_pos j) ih

/-- Marking an element of a chosen subset is equivalent to choosing the marked
element first and then selecting the rest of the subset. -/
theorem choose_marked (n j : Nat)
    : (j + 1) * choose (n + 1) (j + 1) = (n + 1) * choose n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [choose]
  | succ n ih =>
    cases j with
    | zero =>
      have h := ih 0
      simp only [Nat.zero_add, Nat.one_mul, choose_zero_right, Nat.mul_one] at h ⊢
      rw [choose_succ_succ, choose_zero_right, h, Nat.add_comm]
    | succ j =>
      rw [choose_succ_succ (n + 1) (j + 1), Nat.mul_add,
        Nat.succ_mul (j + 1) (choose (n + 1) (j + 1)), ih j, ih (j + 1),
        Nat.succ_mul (n + 1), choose_succ_succ n j, Nat.mul_add]
      ac_rfl

/-- Evaluate the `j`-th formal derivative of the degree-at-most-`N` PGF.
One differentiation sends coefficient `P (γ+1)` to `(γ+1) * P (γ+1)`
at degree `γ`; differentiating a constant gives zero. -/
def pgf_deriv : Nat → (Nat → Rat) → Nat → Rat → Rat
  | N, P, 0, z => pgf N P z
  | 0, _, _ + 1, _ => 0
  | N + 1, P, j + 1, z => pgf_deriv N (fun γ => ((γ + 1 : Nat) : Rat) * P (γ + 1)) j z

/-- For the PGF `G`, the binomial moment at `z` is `z^j / j! * G^(j)(z)`.
This is a polynomial identity, valid also at `z = 0` and for `j > N`. -/
theorem choose_mgf_eq_pgf_deriv (N : Nat) (P : Nat → Rat) (j : Nat) (z : Rat)
    : choose_mgf N P j z = z ^ j / (factorial j : Rat) * pgf_deriv N P j z := by
  have scaled (n : Nat) (w : Nat → Rat) (r : Nat) :
      (factorial r : Rat) * choose_mgf n w r z = z ^ r * pgf_deriv n w r z := by
    induction r generalizing n w with
    | zero => simp [factorial, choose_mgf_zero, pgf_deriv]
    | succ r ih =>
      cases n with
      | zero => simp [choose_mgf, sum_rat, choose, Rat.zero_add, pgf_deriv]
      | succ n =>
        let v := fun γ : Nat => ((γ + 1 : Nat) : Rat) * w (γ + 1)
        have step : ((r + 1 : Nat) : Rat) * choose_mgf (n + 1) w (r + 1) z =
            z * choose_mgf n v r z := by
          unfold choose_mgf
          have first : w 0 * ((choose 0 (r + 1) : Rat) * z ^ 0) = 0 := by simp [choose]
          rw [sum_rat_shift (n + 1), first, Rat.zero_add, ← sum_rat_mul_const, ← sum_rat_mul_const]
          refine sum_rat_congr (fun γ _ => ?_)
          have hm := congrArg (fun k : Nat => (k : Rat)) (choose_marked γ r)
          simp only [Rat.natCast_mul] at hm
          dsimp [v]
          rw [Rat.pow_succ]
          grind
        change (((r + 1) * factorial r : Nat) : Rat) * _ = z ^ (r + 1) * pgf_deriv n v r z
        rw [Rat.natCast_mul, Rat.mul_comm _ (factorial r : Rat), Rat.mul_assoc, step, Rat.pow_succ]
        have h := ih n v
        grind
  have h := scaled N P j
  have hn : (factorial j : Rat) ≠ 0 := fun hz =>
    (Nat.ne_of_gt (factorial_pos j)) (Rat.natCast_eq_zero_iff.mp hz)
  grind

/-! ## Convolution of two independent counts -/

/-- The mass at `γ` of the sum of two independent counts with masses `f` and `g`. -/
def conv (f g : Nat → Rat) (γ : Nat) : Rat :=
  ∑ s in range (γ + 1), f s * g (γ - s)

/-- If the counts are bounded by `N` and `M`, their convolution vanishes above `N + M`. -/
theorem conv_support {N M : Nat} {f g : Nat → Rat}
    (hf : ∀ s, N < s → f s = 0) (hg : ∀ t, M < t → g t = 0)
    (γ : Nat) (hγ : N + M < γ) : conv f g γ = 0 := by
  apply sum_rat_zero_of_zero
  intro s _
  by_cases hs : N < s
  · rw [hf s hs, Rat.zero_mul]
  · rw [hg (γ - s) (by omega), Rat.mul_zero]

/-- Sum the triangle `s + t < n` by rows instead of diagonals. -/
theorem sum_rat_triangle (n : Nat) (F : Nat → Nat → Rat)
    : ∑ γ in range n, ∑ s in range (γ + 1), F s (γ - s)
      = ∑ s in range n, ∑ t in range (n - s), F s t := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    -- Peel off the row s = 0. The remaining triangle has side n.
    rw [sum_rat_congr (fun γ _ => sum_rat_shift γ (fun s => F s (γ - s))), sum_rat_add]
    rw [sum_rat_shift n (fun γ => ∑ s in range γ, F (s + 1) (γ - (s + 1))),
      sum_rat_shift n (fun s => ∑ t in range (n + 1 - s), F s t)]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, sum_rat_zero, Rat.zero_add]
    rw [ih (fun s t => F (s + 1) t)]

/-- Reducing an exclusive upper bound from `hi` to `lo` preserves the sum
if all terms at or above `lo` are zero. -/
theorem sum_rat_truncate {lo hi : Nat} {f : Nat → Rat} (hle : lo ≤ hi)
    (hf : ∀ i, lo ≤ i → f i = 0) : (∑ i in range hi, f i) = ∑ i in range lo, f i := by
  induction hi with
  | zero =>
    have : lo = 0 := by omega
    subst lo
    rfl
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · rw [sum_rat_succ, hf hi h, Rat.add_zero, ih h]
    · have : lo = hi + 1 := by omega
      subst lo
      rfl

/-- The PGF of the convolution of two bounded laws is the product of their PGFs. -/
theorem pgf_conv (N M : Nat) (f g : Nat → Rat) (z : Rat)
    (hf : ∀ s, N < s → f s = 0) (hg : ∀ t, M < t → g t = 0)
    : pgf (N + M) (conv f g) z = pgf N f z * pgf M g z := by
  let F := fun s t => (f s * z ^ s) * (g t * z ^ t)
  have diag (γ : Nat) : conv f g γ * z ^ γ = ∑ s in range (γ + 1), F s (γ - s) := by
    unfold conv
    rw [Rat.mul_comm, ← sum_rat_mul_const]
    refine sum_rat_congr (fun s hs => ?_)
    have hz : z ^ γ = z ^ s * z ^ (γ - s) := by
      rw [← pow_add, show s + (γ - s) = γ by omega]
    rw [hz]
    dsimp [F]
    grind
  unfold pgf
  rw [sum_rat_congr (fun γ _ => diag γ), sum_rat_triangle]
  -- Only the rectangle s ≤ N, t ≤ M can contribute to the triangle.
  rw [sum_rat_truncate (lo := N + 1) (by omega) (fun s hs =>
    sum_rat_zero_of_zero _ _ (fun t _ => by simp [F, hf s (by omega)]))]
  rw [Rat.mul_comm, ← sum_rat_mul_const]
  refine sum_rat_congr (fun s hs => ?_)
  rw [sum_rat_truncate (lo := M + 1) (by omega) (fun t ht => by simp [F, hg t (by omega)]),
    sum_rat_mul_const, Rat.mul_comm]

#print axioms choose_mgf_zero
#print axioms exp_poly_closed_of_law
#print axioms exp_poly_binomial_closed_of_law
#print axioms pgf_binom_pmf
#print axioms fors_closed_of_law
#print axioms factorial_pos
#print axioms choose_marked
#print axioms choose_mgf_eq_pgf_deriv
#print axioms conv_support
#print axioms sum_rat_triangle
#print axioms sum_rat_truncate
#print axioms pgf_conv

end SphincsProof
