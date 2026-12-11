import SphincsProof.Law

/-!
# FORS security with grouped reuse

A group of `c` signatures shares its top `b` address bits. Conditional on
that prefix hitting, each remaining address hits independently. Different
groups are independent, so their reuse counts convolve and their PGFs multiply.
-/

namespace SphincsProof

/-- The law of a count that is always zero. -/
def point_mass_zero (γ : Nat) : Rat := if γ = 0 then 1 else 0

/-- A count that is always zero has constant PGF one, for any support bound. -/
theorem pgf_point_mass_zero (N : Nat) (z : Rat) : pgf N point_mass_zero z = 1 := by
  rw [pgf, sum_rat_shift]
  simp [point_mass_zero, sum_rat_zero_fun, Rat.add_zero]

/-- A prefix miss gives no hits; on a prefix hit the `c` members hit independently. -/
def group_pmf (b h c γ : Nat) : Rat :=
  (1 - p2 b) * point_mass_zero γ + p2 b * binom_pmf (p2 (h - b)) c γ

/-- A single group cannot contribute more hits than its size. -/
theorem group_pmf_support (b h c γ : Nat) (hγ : c < γ) : group_pmf b h c γ = 0 := by
  simp [group_pmf, point_mass_zero, show γ ≠ 0 by omega, binom_pmf, choose_eq_zero_of_lt hγ, Rat.zero_add]

/-- Conditioning on the shared prefix gives the one-group PGF as a mixture
of the constant one and the binomial PGF. -/
theorem pgf_group_pmf (b h c : Nat) (z : Rat)
    : pgf c (group_pmf b h c) z =
        1 - p2 b + p2 b * (1 - p2 (h - b) + p2 (h - b) * z) ^ c := by
  unfold pgf group_pmf
  simp only [Rat.add_mul, Rat.mul_assoc, sum_rat_add, sum_rat_mul_const]
  change (1 - p2 b) * pgf c point_mass_zero z + p2 b * pgf c (binom_pmf (p2 (h - b)) c) z = _
  rw [pgf_point_mass_zero, pgf_binom_pmf, Rat.mul_one]

/-- The total hit count for `n` independent groups of size `c`, starting at zero hits. -/
def grouped_pmf (b h c : Nat) : Nat → Nat → Rat
  | 0 => point_mass_zero
  | n + 1 => conv (group_pmf b h c) (grouped_pmf b h c n)

/-- The total hit count from `n` groups of size `c` vanishes above `n * c`. -/
theorem grouped_pmf_support (b h c n γ : Nat) (hγ : n * c < γ) : grouped_pmf b h c n γ = 0 := by
  induction n generalizing γ with
  | zero => simp [grouped_pmf, point_mass_zero, show γ ≠ 0 by omega]
  | succ n ih =>
    exact conv_support (group_pmf_support b h c) ih γ (by simpa [Nat.succ_mul, Nat.add_comm] using hγ)

/-- The PGF for `n` independent groups is the `n`-th power of the one-group PGF. -/
theorem pgf_grouped_pmf (b h c n : Nat) (z : Rat)
    : pgf (n * c) (grouped_pmf b h c n) z =
        (1 - p2 b + p2 b * (1 - p2 (h - b) + p2 (h - b) * z) ^ c) ^ n := by
  induction n with
  | zero => simp [grouped_pmf, pgf_point_mass_zero]
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n * c) c, grouped_pmf,
      pgf_conv c (n * c) _ _ z (group_pmf_support b h c) (grouped_pmf_support b h c n),
      pgf_group_pmf, ih, Rat.pow_succ, Rat.mul_comm]

/-- The closed-form base for mode `i`: the one-group PGF at `(1 - 2^(-a))^i`. -/
def grouped_base (a b h c i : Nat) : Rat :=
  1 - p2 b + p2 b * (1 - p2 (h - b) * (1 - (1 - p2 a) ^ i)) ^ c

/-- Evaluating the one-group PGF at the `i`-th FORS base gives `grouped_base`. -/
theorem grouped_base_eq_pgf (a b h c i : Nat)
    : grouped_base a b h c i = pgf c (group_pmf b h c) ((1 - p2 a) ^ i) := by
  rw [grouped_base, pgf_group_pmf, show 1 - p2 (h - b) * (1 - (1 - p2 a) ^ i) =
    1 - p2 (h - b) + p2 (h - b) * (1 - p2 a) ^ i by grind]

/-- The naive FORS expectation over all hit counts, including zero, for `n` groups of size `c`. -/
def sigma_grouped_naive (a k b h c n : Nat) : Rat :=
  ∑ γ in range (n * c + 1), dark_side a k γ * grouped_pmf b h c n γ

/-- The `k + 1`-term FORS closed form for `n` groups of size `c`. -/
def fors_grouped_closed (a k b h c n : Nat) : Rat :=
  ∑ i in range (k + 1), (choose k i : Rat) * (-1 : Rat) ^ i * grouped_base a b h c i ^ n

/-- The grouped FORS closed form equals the naive expectation for all natural parameters. -/
theorem fors_grouped_closed_eq_naive (a k b h c n : Nat)
    : sigma_grouped_naive a k b h c n = fors_grouped_closed a k b h c n := by
  simp only [sigma_grouped_naive, fors_closed_of_law, fors_grouped_closed, grouped_base_eq_pgf,
    pgf_grouped_pmf, pgf_group_pmf]

/-! ## Singleton groups recover the ordinary signer -/

/-- For a prefix of length `b ≤ h`, the prefix and suffix hit probabilities multiply to `2^(-h)`. -/
theorem p2_mul_sub (b h : Nat) (hbh : b ≤ h) : p2 b * p2 (h - b) = p2 h := by
  have hp : (2 : Rat) ^ h = 2 ^ b * 2 ^ (h - b) := by
    rw [← pow_add, show b + (h - b) = h by omega]
  simp [p2, hp, Rat.div_def, Rat.inv_mul_rev, Rat.mul_comm]

/-- For singleton groups the FORS base is the ordinary independent-signature base. -/
theorem grouped_base_one (a b h i : Nat) (hbh : b ≤ h)
    : grouped_base a b h 1 i = fors_base a h i := by
  rw [grouped_base, Rat.pow_one, fors_base_eq_mul, ← p2_mul_sub b h hbh]
  grind

/-- The grouped formula with one signature per group recovers the original closed form. -/
theorem fors_grouped_closed_one (a k b h q : Nat) (hbh : b ≤ h)
    : fors_grouped_closed a k b h 1 q = fors_closed a k h q := by
  unfold fors_grouped_closed fors_closed
  exact sum_rat_congr (fun i _ => by rw [grouped_base_one a b h i hbh])

/-- A single member behind a shared prefix still has a Bernoulli hit with probability `2^(-h)`. -/
theorem group_pmf_one (b h : Nat) (hbh : b ≤ h) : group_pmf b h 1 = binom_pmf (p2 h) 1 := by
  funext γ
  have hp := p2_mul_sub b h hbh
  match γ with
  | 0 =>
    simp [group_pmf, point_mass_zero, binom_pmf, choose_zero_right]
    grind
  | 1 => simpa [group_pmf, point_mass_zero, binom_pmf, choose_self, Rat.zero_add] using hp
  | γ + 2 =>
    rw [group_pmf_support b h 1 _ (by omega)]
    simp [binom_pmf, choose_eq_zero_of_lt (show 1 < γ + 2 by omega)]

/-- Adding an independent Bernoulli trial to a binomial count increases its trial count by one. -/
theorem conv_binom_one (p : Rat) (q : Nat)
    : conv (binom_pmf p 1) (binom_pmf p q) = binom_pmf p (q + 1) := by
  funext γ
  cases γ with
  | zero => simp [conv, sum_rat, binom_pmf, choose_zero_right, Rat.pow_succ, Rat.mul_comm, Rat.zero_add]
  | succ γ =>
    unfold conv
    rw [sum_rat_truncate (lo := 2) (by omega) (fun s hs => by
      simp [binom_pmf, choose_eq_zero_of_lt (show 1 < s by omega)]), binom_pmf_succ]
    have h0 : binom_pmf p 1 0 = 1 - p := by simp [binom_pmf, choose_zero_right]
    have h1 : binom_pmf p 1 1 = p := by simp [binom_pmf, choose_self]
    simp [sum_rat, h0, h1, Rat.zero_add, Rat.add_comm]

/-- The full reuse law for `q` singleton groups is `Binomial(q, 2^(-h))`, at every hit count. -/
theorem grouped_pmf_one (b h q γ : Nat) (hbh : b ≤ h)
    : grouped_pmf b h 1 q γ = binom_pmf (p2 h) q γ := by
  induction q generalizing γ with
  | zero => cases γ <;> simp [grouped_pmf, point_mass_zero, binom_pmf, choose]
  | succ q ih =>
    rw [grouped_pmf, group_pmf_one b h hbh, funext ih, conv_binom_one]

/-! ## Groups of different sizes -/

/-- The reuse law for independent groups with the given sizes, including a partial last group. -/
def grouped_list_pmf (b h : Nat) : List Nat → Nat → Rat
  | [] => point_mass_zero
  | c :: cs => conv (group_pmf b h c) (grouped_list_pmf b h cs)

/-- A list of identical sizes gives exactly the fixed-size grouped law. -/
theorem grouped_list_pmf_replicate (b h c n : Nat)
    : grouped_list_pmf b h (List.replicate n c) = grouped_pmf b h c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, grouped_list_pmf, grouped_pmf, ih]

/-- With varying group sizes, the total number of signatures bounds the possible hit counts. -/
theorem grouped_list_pmf_support (b h : Nat) (cs : List Nat) (γ : Nat) (hγ : cs.sum < γ)
    : grouped_list_pmf b h cs γ = 0 := by
  induction cs generalizing γ with
  | nil =>
    change 0 < γ at hγ
    exact ite_eq_right (Nat.ne_of_gt hγ)
  | cons c cs ih => exact conv_support (group_pmf_support b h c) ih γ hγ

/-- The PGF for a list of groups is the product of the individual generating functions. -/
theorem pgf_grouped_list_pmf (b h : Nat) (cs : List Nat) (z : Rat)
    : pgf cs.sum (grouped_list_pmf b h cs) z =
        (cs.map (fun c => 1 - p2 b + p2 b * (1 - p2 (h - b) + p2 (h - b) * z) ^ c)).prod := by
  induction cs with
  | nil => exact pgf_point_mass_zero 0 z
  | cons c cs ih =>
    rw [List.sum_cons, grouped_list_pmf,
      pgf_conv c cs.sum _ _ z (group_pmf_support b h c) (grouped_list_pmf_support b h cs),
      pgf_group_pmf, ih, List.map_cons, List.prod_cons]

/-- For independent groups of arbitrary sizes, each FORS mode contributes the
product of its bases over all groups (one for the empty product). -/
theorem fors_grouped_list_closed_eq_naive (a k b h : Nat) (cs : List Nat)
    : ∑ γ in range (cs.sum + 1), dark_side a k γ * grouped_list_pmf b h cs γ
      = ∑ i in range (k + 1), (choose k i : Rat) * (-1 : Rat) ^ i *
          (cs.map (fun c => grouped_base a b h c i)).prod := by
  simp only [fors_closed_of_law, pgf_grouped_list_pmf, grouped_base_eq_pgf, pgf_group_pmf]

-- Evaluate both sides independently on a toy instance and on a larger FORS address.
example : sigma_grouped_naive 1 2 1 2 2 2 = fors_grouped_closed 1 2 1 2 2 2 := by native_decide
example : sigma_grouped_naive 13 10 9 45 2 3 = fors_grouped_closed 13 10 9 45 2 3 := by native_decide

-- Two full groups and one last singleton: the third factor is the ordinary FORS base.
example : (∑ γ in range 6, dark_side 1 2 γ * grouped_list_pmf 1 2 [2, 2, 1] γ) =
    ∑ i in range 3, (choose 2 i : Rat) * (-1 : Rat) ^ i * grouped_base 1 1 2 2 i ^ 2 *
      fors_base 1 2 i := by native_decide

#print axioms pgf_point_mass_zero
#print axioms group_pmf_support
#print axioms pgf_group_pmf
#print axioms grouped_pmf_support
#print axioms pgf_grouped_pmf
#print axioms grouped_base_eq_pgf
#print axioms fors_grouped_closed_eq_naive
#print axioms p2_mul_sub
#print axioms grouped_base_one
#print axioms fors_grouped_closed_one
#print axioms group_pmf_one
#print axioms conv_binom_one
#print axioms grouped_pmf_one
#print axioms grouped_list_pmf_replicate
#print axioms grouped_list_pmf_support
#print axioms pgf_grouped_list_pmf
#print axioms fors_grouped_list_closed_eq_naive

end SphincsProof
