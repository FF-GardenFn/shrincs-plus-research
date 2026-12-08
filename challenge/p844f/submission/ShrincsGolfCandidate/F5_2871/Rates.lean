import ShrincsGolf
import ShrincsGolfCandidate.F5_2871.Requests

/-!
# F5_2871 Per-Query Rates for Radix-35 Nodes (`M = 35`, Pure-Additive `rHi + rLo = 2^-127`)

Every Radix-35 node reads its base-35 digit as
`quintOf v = ((w2 % 35) + 16 * (w3 % 35)) % 35 = (w2 + 2^64 * w3) % 35` from the upper two 64-bit
words `(w2, w3)` of a 256-bit random-oracle answer `v`:
- `loNodeC v` reads 123 low bits + `quintOf v` (`M_c = 35 * 2^123`),
- `loNodeM v` / `merkleWords v` reads 122 low bits + `quintOf v` (`M_a = 35 * 2^122`),
- `loNode v` reads the raw low 128 bits (used for the public-key comparison).

Because `2^128 = 35 * q128 + 11`, for every digit `d : Fin 35` the exact number of `(w2, w3)` pairs
with `((w2 % 35) + 16 * (w3 % 35)) % 35 = d` is `q128 + 1` (if `d < 11`) or `q128` (if `11 ≤ d`),
giving exact counts in `BitVec 256` with `baseUnit = unitRisk = (2^256)⁻¹`:
- `chainWeight  = 32 * (q128 + 1)`,
- `merkleWeight = 64 * (q128 + 1) = 2 * chainWeight`,
- `pairWeight   = 4` (`rHiWeight^2 ≤ 4 * 2^256`),
- `rHiWeight    = merkleWeight + pairWeight`,
- `rLoWeight    = 2 * 2^128 - rHiWeight`,
- `rHi + rLo = 2^-127` exact, `pairRisk = 4 * unitRisk`.
-/

namespace ShrincsGolfCandidate.F5_2871.Rates

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871.Requests
open scoped ENNReal BigOperators

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

/-- `2^-128` (key and full-width 128-bit events). -/
noncomputable abbrev risk : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 128)⁻¹
/-- `2^-256` (one 256-bit oracle answer). -/
noncomputable abbrev unitRisk : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 256)⁻¹
/-- `(2^256)⁻¹` (exact common denominator for `rHi`, `rLo`, `chainMass`, `merkleMass`). -/
noncomputable abbrev baseUnit : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 256)⁻¹

/-- `2^128 = 35 * q128 + 11`. -/
abbrev q128 : Nat := 9722353340598241813239274498050520327

theorem q128_spec : 2 ^ 128 = 35 * q128 + 11 := by decide

/-- Exact integer weights in units of `baseUnit = (2^256)⁻¹`. -/
abbrev chainWeight : Nat := 32 * (q128 + 1)
abbrev merkleWeight : Nat := 64 * (q128 + 1)
abbrev pairWeight : Nat := 4
abbrev rHiWeight : Nat := merkleWeight + pairWeight
abbrev rLoWeight : Nat := 2 * 2 ^ 128 - rHiWeight

theorem unitRisk_eq_baseUnit : unitRisk = baseUnit := rfl

theorem nat_mul_base_le {a b : Nat} (h : a ≤ b) :
    (a : ℝ≥0∞) * baseUnit ≤ (b : ℝ≥0∞) * baseUnit :=
  mul_le_mul' (by exact_mod_cast h) le_rfl

theorem nat_mul_base_add (a b : Nat) :
    (a : ℝ≥0∞) * baseUnit + (b : ℝ≥0∞) * baseUnit = ((a + b : Nat) : ℝ≥0∞) * baseUnit := by
  rw [← add_mul, Nat.cast_add]

theorem nat_mul_unit_le {a b : Nat} (h : a ≤ b) :
    (a : ℝ≥0∞) * unitRisk ≤ (b : ℝ≥0∞) * unitRisk :=
  mul_le_mul' (by exact_mod_cast h) le_rfl

theorem nat_mul_unit_add (a b : Nat) :
    (a : ℝ≥0∞) * unitRisk + (b : ℝ≥0∞) * unitRisk = ((a + b : Nat) : ℝ≥0∞) * unitRisk := by
  rw [← add_mul, Nat.cast_add]

/-! ### Exact counting of `(w2, w3)` pairs with `((w2 % 35) + 16 * (w3 % 35)) % 35 = d` -/

private def pair64Equiv128 : BitVec 64 × BitVec 64 ≃ BitVec 128 where
  toFun p := p.2 ++ p.1
  invFun w := (w.extractLsb' 0 64, w.extractLsb' 64 64)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
        BitVec.getLsbD_append, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
        BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  right_inv w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h64 : i < 64
    · rw [if_pos h64, BitVec.getLsbD_extractLsb']; simp [h64]
    · rw [if_neg h64, BitVec.getLsbD_extractLsb']
      have h1 : i - 64 < 64 := by omega
      have h2 : 64 + (i - 64) = i := by omega
      simp [h1, h2]

private theorem pair64Equiv128_toNat (p : BitVec 64 × BitVec 64) :
    (pair64Equiv128 p).toNat = p.1.toNat + 2 ^ 64 * p.2.toNat := by
  have hlo : (pair64Equiv128 p).toNat % 2 ^ 64 = p.1.toNat := by
    have h := congrArg (fun q : BitVec 64 × BitVec 64 => q.1.toNat) (pair64Equiv128.left_inv p)
    simpa only [pair64Equiv128, Equiv.symm_mk, Equiv.coe_fn_mk, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero] using h
  have hhi : (pair64Equiv128 p).toNat / 2 ^ 64 = p.2.toNat := by
    have h := congrArg (fun q : BitVec 64 × BitVec 64 => q.2.toNat) (pair64Equiv128.left_inv p)
    have hlt : (p.2 ++ p.1).toNat / 2 ^ 64 < 2 ^ 64 := by
      have := (p.2 ++ p.1).isLt; omega
    simpa only [pair64Equiv128, Equiv.symm_mk, Equiv.coe_fn_mk, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt] using h
  rw [← hlo, ← hhi]
  exact (Nat.mod_add_div (pair64Equiv128 p).toNat (2 ^ 64)).symm

theorem card_word128_mod35 (r : Fin 35) :
    (Finset.univ.filter (fun w : BitVec 128 => w.toNat % 35 = r.val)).card =
      if r.val < 11 then q128 + 1 else q128 := by
  classical
  have hcard :
      (Finset.univ.filter (fun w : BitVec 128 => w.toNat % 35 = r.val)).card =
      ((Finset.range (2 ^ 128)).filter (fun x => x % 35 = r.val)).card := by
    refine Finset.card_bij (fun w _ => w.toNat) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hw ⊢
      exact ⟨w.isLt, hw⟩
    · intro a _ b _ h; exact BitVec.eq_of_toNat_eq h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      have hmod : (BitVec.ofNat 128 x).toNat = x := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1]
      exact ⟨BitVec.ofNat 128 x, by simp [hmod, hx.2], hmod⟩
  rw [hcard]
  have hcnt (M : Nat) (hM : M = if r.val < 11 then q128 + 1 else q128) :
      ((Finset.range (2 ^ 128)).filter (fun x => x % 35 = r.val)).card = M := by
    have hq := q128_spec
    have hr := r.isLt
    have hbij :
        ((Finset.range (2 ^ 128)).filter (fun x => x % 35 = r.val)).card =
        (Finset.range M).card := by
      refine Finset.card_bij (fun x _ => x / 35) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
        have hdm := Nat.div_add_mod x 35
        by_cases h11 : r.val < 11 <;> simp only [h11, ↓reduceIte] at hM <;> omega
      · intro a ha b hb heq
        simp only [Finset.mem_filter, Finset.mem_range] at ha hb
        have da := Nat.div_add_mod a 35
        have db := Nat.div_add_mod b 35
        omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨35 * k + r.val, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, ?_⟩
          · by_cases h11 : r.val < 11 <;> simp only [h11, ↓reduceIte] at hM <;> omega
          · rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
        · rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [hbij, Finset.card_range]
  exact hcnt _ rfl

theorem card_pair_quintOf (d : Fin 35) :
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 =>
        (p.1.toNat % 35 + 16 * (p.2.toNat % 35)) % 35 = d.val)).card =
      if d.val < 11 then q128 + 1 else q128 := by
  have hmod (p : BitVec 64 × BitVec 64) :
      (pair64Equiv128 p).toNat % 35 = (p.1.toNat % 35 + 16 * (p.2.toNat % 35)) % 35 := by
    rw [pair64Equiv128_toNat, Nat.add_mod, Nat.mul_mod, show (2 ^ 64 : Nat) % 35 = 16 by decide]
    simp [Nat.add_mod, Nat.mul_mod]
  have hbij :
      (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 =>
        (p.1.toNat % 35 + 16 * (p.2.toNat % 35)) % 35 = d.val)).card =
      (Finset.univ.filter (fun w : BitVec 128 => w.toNat % 35 = d.val)).card := by
    refine Finset.card_bij (fun p _ => pair64Equiv128 p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [hmod]; exact hp
    · intro _ _ _ _ h; exact pair64Equiv128.injective h
    · intro w hw
      refine ⟨pair64Equiv128.symm w, ?_, pair64Equiv128.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [← hmod, pair64Equiv128.apply_symm_apply]; exact hw
  rw [hbij, card_word128_mod35 d]

/-! ### Exact counting of radix-35 points in `BitVec 256` -/

/-- Answers whose low `b` bits equal `X` and whose `quintOf` digit equals `d`. -/
def NatPoint (b X : Nat) (d : Fin 35) (v : BitVec 256) : Prop :=
  v.toNat % 2 ^ b = X ∧ quintOf v = d

instance (b X : Nat) (d : Fin 35) (v : BitVec 256) : Decidable (NatPoint b X d v) := by
  unfold NatPoint; infer_instance

private def bitvec256_split_equiv (b : Nat) (hb : b ≤ 128) :
    BitVec 256 ≃ (BitVec b × BitVec (128 - b)) × (BitVec 64 × BitVec 64) :=
  { toFun := fun v =>
      ((v.extractLsb' 0 b, v.extractLsb' b (128 - b)),
       (v.extractLsb' 128 64, v.extractLsb' 192 64))
    invFun := fun p =>
      BitVec.ofNat 256 (p.1.1.toNat + 2 ^ b * (p.1.2.toNat + 2 ^ (128 - b) *
        (p.2.1.toNat + 2 ^ 64 * p.2.2.toNat)))
    left_inv := fun v => by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
        pow_zero, Nat.div_one]
      have h1 := Nat.mod_add_div v.toNat (2 ^ b)
      have h2 := Nat.mod_add_div (v.toNat / 2 ^ b) (2 ^ (128 - b))
      have h3 := Nat.mod_add_div (v.toNat / 2 ^ 128) (2 ^ 64)
      have e1 : v.toNat / 2 ^ b / 2 ^ (128 - b) = v.toNat / 2 ^ 128 := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show b + (128 - b) = 128 by omega]
      have e2 : v.toNat / 2 ^ 128 / 2 ^ 64 = v.toNat / 2 ^ 192 := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
      have hlt64 : v.toNat / 2 ^ 192 < 2 ^ 64 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact v.isLt
      have hsum_eq : v.toNat % 2 ^ b + 2 ^ b * (v.toNat / 2 ^ b % 2 ^ (128 - b) +
          2 ^ (128 - b) * (v.toNat / 2 ^ 128 % 2 ^ 64 + 2 ^ 64 * (v.toNat / 2 ^ 192 % 2 ^ 64))) = v.toNat := by
        rw [Nat.mod_eq_of_lt hlt64, ← e2, h3, ← e1, h2, h1]
      rw [hsum_eq, Nat.mod_eq_of_lt v.isLt]
    right_inv := fun ⟨⟨x, y⟩, ⟨w2, w3⟩⟩ => by
      have hx := x.isLt; have hy := y.isLt; have hw2 := w2.isLt; have hw3 := w3.isLt
      have hsum : x.toNat + 2 ^ b * (y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat)) < 2 ^ 256 := by
        have h1 : w2.toNat + 2 ^ 64 * w3.toNat < 2 ^ 128 := by
          have : w3.toNat + 1 ≤ 2 ^ 64 := hw3
          calc w2.toNat + 2 ^ 64 * w3.toNat < 2 ^ 64 + 2 ^ 64 * w3.toNat := by omega
            _ = 2 ^ 64 * (w3.toNat + 1) := by ring
            _ ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_left _ this
            _ = 2 ^ 128 := by norm_num
        have h2 : y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat) < 2 ^ (256 - b) := by
          have : w2.toNat + 2 ^ 64 * w3.toNat + 1 ≤ 2 ^ 128 := h1
          calc y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat)
              < 2 ^ (128 - b) + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat) := by omega
            _ = 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat + 1) := by ring
            _ ≤ 2 ^ (128 - b) * 2 ^ 128 := Nat.mul_le_mul_left _ this
            _ = 2 ^ (256 - b) := by rw [← pow_add]; congr 1; omega
        have h3 : y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat) + 1 ≤ 2 ^ (256 - b) := h2
        calc x.toNat + 2 ^ b * (y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat))
            < 2 ^ b + 2 ^ b * (y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat)) := by omega
          _ = 2 ^ b * (y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat) + 1) := by ring
          _ ≤ 2 ^ b * 2 ^ (256 - b) := Nat.mul_le_mul_left _ h3
          _ = 2 ^ 256 := by rw [← pow_add]; congr 1; omega
      have hposb : 0 < 2 ^ b := by positivity
      have hpos128b : 0 < 2 ^ (128 - b) := by positivity
      have hpos64 : 0 < 2 ^ 64 := by positivity
      let N := x.toNat + 2 ^ b * (y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat))
      have hN : (BitVec.ofNat 256 N).toNat = N := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      have hdiv_b : N / 2 ^ b = y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat) := by
        dsimp only [N]; rw [Nat.add_mul_div_left _ _ hposb, Nat.div_eq_of_lt hx, zero_add]
      have hdiv_128 : N / 2 ^ 128 = w2.toNat + 2 ^ 64 * w3.toNat := by
        rw [show (128 : Nat) = b + (128 - b) by omega, pow_add, ← Nat.div_div_eq_div_mul, hdiv_b,
          Nat.add_mul_div_left _ _ hpos128b, Nat.div_eq_of_lt hy, zero_add]
      have hdiv_192 : N / 2 ^ 192 = w3.toNat := by
        rw [show (192 : Nat) = 128 + 64 by decide, pow_add, ← Nat.div_div_eq_div_mul, hdiv_128,
          Nat.add_mul_div_left _ _ hpos64, Nat.div_eq_of_lt hw2, zero_add]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · apply BitVec.eq_of_toNat_eq
        change ((BitVec.ofNat 256 N).extractLsb' 0 b).toNat = x.toNat
        rw [BitVec.extractLsb'_toNat, hN, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
        dsimp only [N]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      · apply BitVec.eq_of_toNat_eq
        change ((BitVec.ofNat 256 N).extractLsb' b (128 - b)).toNat = y.toNat
        rw [BitVec.extractLsb'_toNat, hN, Nat.shiftRight_eq_div_pow, hdiv_b]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      · apply BitVec.eq_of_toNat_eq
        change ((BitVec.ofNat 256 N).extractLsb' 128 64).toNat = w2.toNat
        rw [BitVec.extractLsb'_toNat, hN, Nat.shiftRight_eq_div_pow, hdiv_128]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw2]
      · apply BitVec.eq_of_toNat_eq
        change ((BitVec.ofNat 256 N).extractLsb' 192 64).toNat = w3.toNat
        rw [BitVec.extractLsb'_toNat, hN, Nat.shiftRight_eq_div_pow, hdiv_192]
        exact Nat.mod_eq_of_lt hw3 }

private theorem card_bitvec_eq (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by
  let e : BitVec n ≃ Fin (2 ^ n) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem card_natPoint_exact (b X : Nat) (d : Fin 35) (hb : b ≤ 128) (hX : X < 2 ^ b) :
    (Finset.univ.filter (NatPoint b X d)).card =
      2 ^ (128 - b) * (if d.val < 11 then q128 + 1 else q128) := by
  classical
  let e := bitvec256_split_equiv b hb
  let xbv : BitVec b := BitVec.ofNat b X
  have hxbv : xbv.toNat = X := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX]
  let S : Finset ((BitVec b × BitVec (128 - b)) × (BitVec 64 × BitVec 64)) :=
    (({xbv} : Finset (BitVec b)) ×ˢ (Finset.univ : Finset (BitVec (128 - b)))) ×ˢ
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 =>
      (p.1.toNat % 35 + 16 * (p.2.toNat % 35)) % 35 = d.val))
  have hbij : (Finset.univ.filter (NatPoint b X d)).card = S.card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, NatPoint] at hv
      simp only [S, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true, true_and,
        Finset.mem_filter, e, bitvec256_split_equiv, Equiv.coe_fn_mk]
      refine ⟨?_, ?_⟩
      · apply BitVec.eq_of_toNat_eq
        rw [hxbv, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
        exact hv.1
      · have hq := congrArg Fin.val hv.2
        simpa only [quintOf] using hq
    · intro a _ c _ heq; exact e.injective heq
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [S, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true, true_and,
        Finset.mem_filter] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, NatPoint]
      have hrt : e (e.symm p) = p := e.apply_symm_apply p
      have h1 : (e.symm p).extractLsb' 0 b = xbv :=
        (congrArg (fun z => z.1.1) hrt).trans hp.1
      have h2 : (e.symm p).extractLsb' 128 64 = p.2.1 :=
        congrArg (fun z => z.2.1) hrt
      have h3 : (e.symm p).extractLsb' 192 64 = p.2.2 :=
        congrArg (fun z => z.2.2) hrt
      refine ⟨?_, ?_⟩
      · have := congrArg BitVec.toNat h1
        simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one, hxbv] using this
      · apply Fin.ext; simp only [quintOf, h2, h3]; exact hp.2
  rw [hbij]
  simp only [S, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
    card_bitvec_eq, card_pair_quintOf]

theorem card_natPoint_le (b X : Nat) (d : Fin 35) (hb : b ≤ 128) :
    (Finset.univ.filter (NatPoint b X d)).card ≤ 2 ^ (128 - b) * (q128 + 1) := by
  by_cases hX : X < 2 ^ b
  · rw [card_natPoint_exact b X d hb hX]
    refine Nat.mul_le_mul_left _ ?_
    split_ifs <;> omega
  · have hemp : Finset.univ.filter (NatPoint b X d) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hv; exact hX (hv.1 ▸ Nat.mod_lt v.toNat (by positivity))
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

theorem card_natPoint_ge (b X : Nat) (d : Fin 35) (hb : b ≤ 128) (hX : X < 2 ^ b) :
    2 ^ (128 - b) * q128 ≤ (Finset.univ.filter (NatPoint b X d)).card := by
  rw [card_natPoint_exact b X d hb hX]
  refine Nat.mul_le_mul_left _ ?_
  split_ifs <;> omega

theorem loNodeC_iff_natPoint (v : BitVec 256) (x : NodeC) :
    loNodeC v = x ↔ NatPoint 123 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 v := by
  have hx1 : x.1.toNat < 2 ^ 64 := x.1.isLt
  have hx2 : x.2.1.toNat < 2 ^ 59 := x.2.1.isLt
  have h123 : v.toNat % 2 ^ 123 = v.toNat % 2 ^ 64 + 2 ^ 64 * (v.toNat / 2 ^ 64 % 2 ^ 59) := by
    rw [show (123 : Nat) = 64 + 59 by decide, pow_add, Nat.mod_mul]
  constructor
  · intro hv
    have h0 := congrArg (fun p : NodeC => p.1.toNat) hv
    have h1 := congrArg (fun p : NodeC => p.2.1.toNat) hv
    have hq := congrArg (fun p : NodeC => p.2.2) hv
    simp only [loNodeC, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one] at h0 h1 hq
    exact ⟨by rw [h123, h0, h1], hq⟩
  · rintro ⟨hlow, hq⟩
    rw [h123] at hlow
    have hv0 : v.toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
    have h0 : v.toNat % 2 ^ 64 = x.1.toNat := by omega
    have h1 : v.toNat / 2 ^ 64 % 2 ^ 59 = x.2.1.toNat := by omega
    refine Prod.ext ?_ (Prod.ext ?_ hq)
    · apply BitVec.eq_of_toNat_eq
      simpa only [loNodeC, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one] using h0
    · apply BitVec.eq_of_toNat_eq
      simpa only [loNodeC, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] using h1

theorem loNodeM_iff_natPoint (v : BitVec 256) (x : NodeM) :
    loNodeM v = x ↔ NatPoint 122 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 v := by
  have hx1 : x.1.toNat < 2 ^ 64 := x.1.isLt
  have hx2 : x.2.1.toNat < 2 ^ 58 := x.2.1.isLt
  have h122 : v.toNat % 2 ^ 122 = v.toNat % 2 ^ 64 + 2 ^ 64 * (v.toNat / 2 ^ 64 % 2 ^ 58) := by
    rw [show (122 : Nat) = 64 + 58 by decide, pow_add, Nat.mod_mul]
  constructor
  · intro hv
    have h0 := congrArg (fun p : NodeM => p.1.toNat) hv
    have h1 := congrArg (fun p : NodeM => p.2.1.toNat) hv
    have hq := congrArg (fun p : NodeM => p.2.2) hv
    simp only [loNodeM, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one] at h0 h1 hq
    exact ⟨by rw [h122, h0, h1], hq⟩
  · rintro ⟨hlow, hq⟩
    rw [h122] at hlow
    have hv0 : v.toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
    have h0 : v.toNat % 2 ^ 64 = x.1.toNat := by omega
    have h1 : v.toNat / 2 ^ 64 % 2 ^ 58 = x.2.1.toNat := by omega
    refine Prod.ext ?_ (Prod.ext ?_ hq)
    · apply BitVec.eq_of_toNat_eq
      simpa only [loNodeM, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one] using h0
    · apply BitVec.eq_of_toNat_eq
      simpa only [loNodeM, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] using h1

theorem card_loNodeM_ge (x : NodeM) :
    64 * q128 ≤ (Finset.univ.filter (fun v : BitVec 256 => loNodeM v = x)).card := by
  have heq : Finset.univ.filter (fun v : BitVec 256 => loNodeM v = x) =
      Finset.univ.filter (NatPoint 122 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2) :=
    Finset.filter_congr fun v _ => loNodeM_iff_natPoint v x
  rw [heq]
  have hX : x.1.toNat + 2 ^ 64 * x.2.1.toNat < 2 ^ 122 := by
    have h1 := x.1.isLt; have h2 := x.2.1.isLt; omega
  exact (show 64 * q128 = 2 ^ (128 - 122) * q128 by decide).le.trans
    (card_natPoint_ge 122 _ x.2.2 (by decide) hX)

theorem card_merkleWords_ge (lo hi : BitVec 64) (hhi : hi.toNat < 35 * 2 ^ 58) :
    64 * q128 ≤ (Finset.univ.filter (fun v : BitVec 256 => merkleWords v = (lo, hi))).card := by
  let x : NodeM := (lo, hi.extractLsb' 0 58, ⟨hi.toNat / 2 ^ 58, by omega⟩)
  have hpack : packNodeM x = (lo, hi) := by
    refine Prod.ext rfl ?_
    apply BitVec.eq_of_toNat_eq
    rw [packNodeM_snd_toNat]
    dsimp only [x]
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    have hdm := Nat.div_add_mod hi.toNat (2 ^ 58)
    omega
  have heq : Finset.univ.filter (fun v : BitVec 256 => merkleWords v = (lo, hi)) =
      Finset.univ.filter (fun v : BitVec 256 => loNodeM v = x) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, merkleWords, ← hpack]
    exact ⟨fun h => packNodeM_injective h, fun h => congrArg packNodeM h⟩
  rw [heq]
  exact card_loNodeM_ge x

/-! ### Exact Radix-35 per-query rates (`rHi + rLo = 2^-127`) -/

theorem inv_pow_eq (k : Nat) (hk : k ≤ 256) :
    ((2 : ℝ≥0∞) ^ k)⁻¹ = ((2 ^ (256 - k) : Nat) : ℝ≥0∞) * unitRisk := by
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hpow : (2 : ℝ≥0∞) ^ 256 = (2 : ℝ≥0∞) ^ (256 - k) * (2 : ℝ≥0∞) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [unitRisk, hpow, ENNReal.mul_inv (Or.inl (pow_ne_zero _ h20)) (Or.inl (ENNReal.pow_ne_top h2t)),
    ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.mul_inv_cancel (pow_ne_zero _ h20) (ENNReal.pow_ne_top h2t), one_mul]

theorem risk_eq : risk = ((2 ^ 128 : Nat) : ℝ≥0∞) * unitRisk := inv_pow_eq 128 (by decide)

noncomputable def chainMass : ℝ≥0∞ := (chainWeight : ℝ≥0∞) * baseUnit
noncomputable def merkleMass : ℝ≥0∞ := (merkleWeight : ℝ≥0∞) * baseUnit
noncomputable def rHi : ℝ≥0∞ := (rHiWeight : ℝ≥0∞) * baseUnit
noncomputable def rLo : ℝ≥0∞ := (rLoWeight : ℝ≥0∞) * baseUnit
noncomputable def pairRisk : ℝ≥0∞ := (pairWeight : ℝ≥0∞) * unitRisk

theorem chainMass_add : chainMass + chainMass = merkleMass := by
  unfold chainMass merkleMass
  rw [nat_mul_base_add]
  congr 2

theorem merkleMass_le_rHi : merkleMass ≤ rHi := by
  unfold merkleMass rHi
  exact nat_mul_base_le (by decide)

theorem merkleMass_add_pairRisk_le_rHi : merkleMass + pairRisk ≤ rHi := by
  unfold merkleMass pairRisk rHi
  rw [unitRisk_eq_baseUnit, nat_mul_base_add]

theorem chainMass_add_le_rHi : chainMass + chainMass ≤ rHi := by
  rw [chainMass_add]; exact merkleMass_le_rHi

theorem chainMass_le_rHi : chainMass ≤ rHi :=
  (le_add_self.trans_eq chainMass_add).trans merkleMass_le_rHi

/-- Exact Pure-Additive split: `rHi + rLo = 2^-127`. -/
theorem rHi_add_rLo : rHi + rLo = ((2 : ℝ≥0∞) ^ 127)⁻¹ := by
  unfold rHi rLo
  rw [nat_mul_base_add, inv_pow_eq 127 (by decide), unitRisk_eq_baseUnit]
  congr 2

theorem risk_le_rHi : risk ≤ rHi := by
  rw [risk_eq, unitRisk_eq_baseUnit]; unfold rHi
  exact nat_mul_base_le (by decide)

theorem unitRisk_le_rHi : unitRisk ≤ rHi := by
  calc unitRisk = ((1 : Nat) : ℝ≥0∞) * baseUnit := by simp [unitRisk_eq_baseUnit]
    _ ≤ rHi := nat_mul_base_le (by decide)

/-! ### Uniform-answer probability bounds -/

private theorem card_bitvec256 : (Fintype.card (BitVec 256) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by
  rw [card_bitvec_eq, Nat.cast_pow, Nat.cast_ofNat]

theorem prob_le_card (P : BitVec 256 → Prop) [DecidablePred P] (n : Nat)
    (hc : (Finset.univ.filter P).card ≤ n) :
    Pr[P | ($ᵗ BitVec 256)] ≤ (n : ℝ≥0∞) * unitRisk := by
  rw [probEvent_uniformSample, card_bitvec256, div_eq_mul_inv]
  have h1 : ((Finset.univ.filter P).card : ℝ≥0∞) ≤ n := by exact_mod_cast hc
  exact mul_le_mul' h1 le_rfl

theorem uniform_loNodeC (x : NodeC) :
    Pr[fun v : BitVec 256 => loNodeC v = x | ($ᵗ BitVec 256)] ≤ chainMass := by
  have heq : Finset.univ.filter (fun v : BitVec 256 => loNodeC v = x) =
      Finset.univ.filter (fun v : BitVec 256 => NatPoint 123 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 v) :=
    Finset.filter_congr fun v _ => loNodeC_iff_natPoint v x
  have hc : (Finset.univ.filter (fun v : BitVec 256 => loNodeC v = x)).card ≤ chainWeight := by
    rw [heq]
    exact (card_natPoint_le 123 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 (by decide)).trans_eq
      (by unfold chainWeight; ring)
  exact prob_le_card _ _ hc

theorem uniform_loNodeM (x : NodeM) :
    Pr[fun v : BitVec 256 => loNodeM v = x | ($ᵗ BitVec 256)] ≤ merkleMass := by
  have heq : Finset.univ.filter (fun v : BitVec 256 => loNodeM v = x) =
      Finset.univ.filter (fun v : BitVec 256 => NatPoint 122 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 v) :=
    Finset.filter_congr fun v _ => loNodeM_iff_natPoint v x
  have hc : (Finset.univ.filter (fun v : BitVec 256 => loNodeM v = x)).card ≤ merkleWeight := by
    rw [heq]
    exact (card_natPoint_le 122 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 (by decide)).trans_eq
      (by unfold merkleWeight; ring)
  exact prob_le_card _ _ hc

theorem uniform_loNodeM_le_rHi (x : NodeM) :
    Pr[fun v : BitVec 256 => loNodeM v = x | ($ᵗ BitVec 256)] ≤ rHi :=
  (uniform_loNodeM x).trans merkleMass_le_rHi

theorem uniform_merkleWords (x : Node) :
    Pr[fun v : BitVec 256 => merkleWords v = x | ($ᵗ BitVec 256)] ≤ merkleMass := by
  by_cases h : ∃ y : NodeM, packNodeM y = x
  · obtain ⟨y, rfl⟩ := h
    have heq : (fun v : BitVec 256 => merkleWords v = packNodeM y) = (fun v => loNodeM v = y) := by
      funext v; exact propext ⟨fun h => packNodeM_injective h, fun h => congrArg packNodeM h⟩
    rw [heq]; exact uniform_loNodeM y
  · have hemp : (Finset.univ.filter (fun v : BitVec 256 => merkleWords v = x)).card ≤ 0 := by
      have : Finset.univ.filter (fun v : BitVec 256 => merkleWords v = x) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hv; exact h ⟨loNodeM v, hv⟩
      rw [this, Finset.card_empty]
    exact (prob_le_card _ 0 hemp).trans (by simp)

/-! ### Pair guesses and pure-additive budget combination -/

private theorem nat_base_mul_le (a b c : Nat) (h : a * b ≤ c * 2 ^ 256) :
    ((a : ℝ≥0∞) * baseUnit) * ((b : ℝ≥0∞) * baseUnit) ≤ (c : ℝ≥0∞) * unitRisk := by
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hb0 : (2 : ℝ≥0∞) ^ 256 ≠ 0 := pow_ne_zero _ h20
  have hbt : (2 : ℝ≥0∞) ^ 256 ≠ ⊤ := ENNReal.pow_ne_top h2t
  have hle : ((a * b : Nat) : ℝ≥0∞) ≤ ((c * 2 ^ 256 : Nat) : ℝ≥0∞) := by exact_mod_cast h
  have hstep :
      ((a : ℝ≥0∞) * baseUnit) * ((b : ℝ≥0∞) * baseUnit) =
      ((a * b : Nat) : ℝ≥0∞) * baseUnit * baseUnit := by
    rw [Nat.cast_mul]; ring
  rw [hstep, unitRisk_eq_baseUnit]
  calc ((a * b : Nat) : ℝ≥0∞) * baseUnit * baseUnit
      ≤ ((c * 2 ^ 256 : Nat) : ℝ≥0∞) * baseUnit * baseUnit := by gcongr
    _ = (c : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256 * baseUnit) * baseUnit := by
        push_cast; ring
    _ = (c : ℝ≥0∞) * baseUnit := by
        unfold baseUnit
        rw [ENNReal.mul_inv_cancel hb0 hbt, mul_one]

theorem rHi_mul_rHi : rHi * rHi ≤ pairRisk := by
  unfold rHi pairRisk
  exact nat_base_mul_le _ _ pairWeight (by decide)

theorem merkleMass_mul_merkleMass : merkleMass * merkleMass ≤ pairRisk :=
  (mul_le_mul' merkleMass_le_rHi merkleMass_le_rHi).trans rHi_mul_rHi

theorem chainMass_mul_rHi : chainMass * rHi ≤ pairRisk :=
  (mul_le_mul' chainMass_le_rHi le_rfl).trans rHi_mul_rHi

theorem chainMass_mul_chainMass : chainMass * chainMass ≤ pairRisk :=
  (mul_le_mul' chainMass_le_rHi chainMass_le_rHi).trans rHi_mul_rHi

/-- Per-call charge of every non-keygen call fits in `Q * rHi` once keygen calls pay for pair guesses. -/
theorem precise_budget_f5 (Q K : Nat) (enough : K ≤ Q) (small : Q < 2 ^ 127) (charged : 2 ≤ K) :
    ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk) ≤ (Q : ℝ≥0∞) * rHi := by
  have steps : ((Q - K : Nat) : ℝ≥0∞) ≤ ((2 ^ 127 : Nat) : ℝ≥0∞) := by
    exact_mod_cast (show Q - K ≤ 2 ^ 127 by omega)
  have allowance : ((Q - K : Nat) : ℝ≥0∞) * pairRisk ≤ (K : ℝ≥0∞) * rHi := by
    calc ((Q - K : Nat) : ℝ≥0∞) * pairRisk
        ≤ ((2 ^ 127 : Nat) : ℝ≥0∞) * pairRisk := mul_le_mul' steps le_rfl
      _ = ((2 ^ 127 * pairWeight : Nat) : ℝ≥0∞) * baseUnit := by
          unfold pairRisk; rw [unitRisk_eq_baseUnit, ← mul_assoc, ← Nat.cast_mul]
      _ ≤ ((2 * rHiWeight : Nat) : ℝ≥0∞) * baseUnit := nat_mul_base_le (by decide)
      _ = (2 : ℝ≥0∞) * rHi := by unfold rHi; rw [Nat.cast_mul, mul_assoc]; rfl
      _ ≤ (K : ℝ≥0∞) * rHi := mul_le_mul' (by exact_mod_cast charged) le_rfl
  calc ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk)
      = ((Q - K : Nat) : ℝ≥0∞) * rHi + ((Q - K : Nat) : ℝ≥0∞) * pairRisk := mul_add _ _ _
    _ ≤ ((Q - K : Nat) : ℝ≥0∞) * rHi + (K : ℝ≥0∞) * rHi := add_le_add le_rfl allowance
    _ = (Q : ℝ≥0∞) * rHi := by
        rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel enough]

/-- Main pure-additive security combination (`rHi + rLo = 2^-127`). -/
theorem combine_f5 (Q K : Nat) (enough : K ≤ Q) (small : Q < 2 ^ 127) (charged : 2 ≤ K)
    {perCall coverage : ℝ≥0∞}
    (first : perCall ≤ ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk))
    (second : coverage ≤ (Q : ℝ≥0∞) * rLo) :
    perCall + coverage ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  calc perCall + coverage
      ≤ (Q : ℝ≥0∞) * rHi + (Q : ℝ≥0∞) * rLo :=
        add_le_add (first.trans (precise_budget_f5 Q K enough small charged)) second
    _ = (Q : ℝ≥0∞) / 2 ^ 127 := by
        rw [← mul_add, rHi_add_rLo, div_eq_mul_inv]

/-! ### Raw low 128 bits (public key comparison) -/

theorem card_low_le (X : Nat) :
    (Finset.univ.filter (fun v : BitVec 256 => v.toNat % 2 ^ 128 = X)).card ≤ 2 ^ 128 := by
  classical
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : BitVec 256 => v.toNat % 2 ^ 128 = X),
      v.toNat / 2 ^ 128 ∈ Finset.range (2 ^ 128) := by
    intro v _
    simp only [Finset.mem_range]
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))), ← pow_add]
    exact v.isLt
  have hinj : Set.InjOn (fun v : BitVec 256 => v.toNat / 2 ^ 128)
      (Finset.univ.filter (fun v : BitVec 256 => v.toNat % 2 ^ 128 = X) : Set (BitVec 256)) := by
    intro v hv w hw he
    rw [Finset.mem_coe, Finset.mem_filter] at hv hw
    apply BitVec.eq_of_toNat_eq
    rw [← Nat.mod_add_div v.toNat (2 ^ 128), ← Nat.mod_add_div w.toNat (2 ^ 128), hv.2, hw.2]
    exact congrArg (fun t => X + 2 ^ 128 * t) he
  calc (Finset.univ.filter (fun v : BitVec 256 => v.toNat % 2 ^ 128 = X)).card
      ≤ (Finset.range (2 ^ 128)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 2 ^ 128 := Finset.card_range _

theorem loNode_point (v : BitVec 256) (x : Node) (hv : loNode v = x) :
    v.toNat % 2 ^ 128 = x.1.toNat + 2 ^ 64 * x.2.toNat := by
  subst hv
  simp only [loNode, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
  rw [show (128 : Nat) = 64 + 64 by decide, pow_add, Nat.mod_mul]

/-- The raw low 128 bits of a uniform answer (the public key compare): `2^-128`. -/
theorem uniform_loNode (x : Node) :
    Pr[fun v : BitVec 256 => loNode v = x | ($ᵗ BitVec 256)] ≤ ((2 ^ 128 : Nat) : ℝ≥0∞) * unitRisk := by
  have hc : (Finset.univ.filter (fun v : BitVec 256 => loNode v = x)).card ≤ 2 ^ 128 := by
    refine (Finset.card_le_card (fun v hv => ?_)).trans (card_low_le (x.1.toNat + 2 ^ 64 * x.2.toNat))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact loNode_point v x hv
  exact prob_le_card _ _ hc

end ShrincsGolfCandidate.F5_2871.Rates
