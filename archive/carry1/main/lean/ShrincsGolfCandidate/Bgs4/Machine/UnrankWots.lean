import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.SchemeCodec
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Carry1.WotsRank
import ShrincsGolfCandidate.Carry1.DecodeC

/-!
# Carry1 RV64IM dense decoder group: `check_hwots_carry`, `wots_build_dp`, the 128/64 divide, the half
# unrankers and `wots_unrank` (`UnrankWots.lean`)

Derived from the earlier accepted family's `Bgs4/Machine/UnrankWots.lean` (the organizer's repository, Apache
License 2.0), ported onto the Carry1 images (the group is appended to both, position independent; aliases in
`Base.lean`), the leader's accepted words (`(w, b, H, V) = (65, 63, 10, 521)` on layers 0 and 1,
`(43, 41, 11, 402)` on layers 2 and 3) and the ideal definitions of `Carry1/WotsRank.lean` (`unrankWots`,
`unrankMitm`, `unrankHalf0/1`, `mitmPref`, ...) and `Carry1/DecodeC.lean` (`hwX`, `hwCap`, `decodePairC`,
`htDigitRadix`). Changes against the donor: the five group constants (`V` 521 / 402, half-table size 261 / 202),
the table geometry (`wotsGrpQMax` 524 / 404, `wotsGrpEnd` `0x4f060` / `0x5ccb0`), the cycle bounds re-proved for
the new digit sums, and the `HT_PARAMS` rank fields read through `HtRankParamsAt` (written by `cinit`,
`TablesAndCtrs.lean`) instead of the donor's `HtRankParamsAt`. This file does not import `TablesAndCtrs`
(which imports it, for `cinit`).

1. `checkHwotsCarry_spec`: `check_hwots_carry` (`51` words, `≤ 62` cycles accepted / `≤ 48` rejected, no
   writes): `a0 = 1` iff `hwX ans < hwCap l` (`decodePairC l ans ≠ none`), then `a1, a3` = the rank
   `hwX ans % N_HTX l` (low, high word) and `a2` = the digit `(hwX ans / N_HTX l) % htDigitRadix l`.
2. `WotsDpTableAt` and `wotsBuildDp_spec`: `wots_build_dp` (`136` words, `g = 0, 1`): the tables `dpCnt` and the
   half prefix `mitmPref`, `≤ 34,955` / `≤ 28,011` cycles (exact counts of the proof's accounting).
3. `divmod128_64_spec`: 64-step restoring division (`15` words, `hi < d < 2^63`).
4. `unrankHalf0_spec`, `unrankHalf1_spec`: the half unrankers.
5. `wotsUnrank_spec`, `wotsUnrank_spec_sign`, `wotsUnrank_spec_verify`: `wots_unrank` (`178` words) writes
   `Carry1.unrankWots l rank` to `ADDR_DIGITS[0 .. htL l)` and returns `a0 = step1Idx l (unrankWots l rank)`,
   `≤ wotsUnrankMaxCycles l` = `4,985` (layers 0, 1) / `4,192` (layers 2, 3) cycles.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.UnrankWots

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Carry1
open scoped BigOperators

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-- Private copy of the leader's `TablesAndCtrs.testBit_add_mul_two_pow` (`TablesAndCtrs` imports this file). -/
private theorem testBit_add_mul_two_pow {a b k i : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [← nat_lor_eq_add_of_shift ha, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · rw [if_pos hik, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
  · rw [if_neg hik, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.false_or]

/-! ============================================================================
    SECTION 0: Shared 64-bit / 128-bit Arithmetic & BitVec Helpers
    ============================================================================ -/

private theorem bv_ult_eq (a b : Word) : BitVec.ult a b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

private theorem bv0_toNat : (0#64 : Word).toNat = 0 := by
  rw [BitVec.toNat_ofNat, Nat.zero_mod]

private theorem bv1_toNat : (1#64 : Word).toNat = 1 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_pow (by decide : 64 ≠ 0) (by decide : 1 < 2))]

private theorem rv64_divu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n / d) := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1; simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self n d) hn)]

private theorem rv64_remu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n % d) := by
  unfold rv64_remu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1; simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt n hd0) hd)]

private theorem rv64_mulhu_toNat (a b : Word) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu; dsimp only
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans a.isLt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))),
      Nat.mod_eq_of_lt (lt_trans b.isLt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)))]
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by
    have ha := a.isLt; have hb := b.isLt
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := (pow_add 2 64 64).symm
  rw [Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64)]

private theorem rv64_mulhu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    rv64_mulhu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 ((a * b) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]
  have hq : a * b / 2 ^ 64 < 2 ^ 64 := by
    have : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    omega
  rw [bv_ofNat_toNat_of_lt hq]

private theorem bv_ofNat_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod]

/-- Exact 128-bit addition with carry: `(a0 + a1 * 2^64) + (b0 + b1 * 2^64) < 2^128`. -/
private theorem add128_eq {a0 a1 b0 b1 : Word}
    (hsum : a0.toNat + b0.toNat + (a1.toNat + b1.toNat) * 2 ^ 64 < 2 ^ 128) :
    let lo := a0 + b0
    let c : Word := if BitVec.ult lo b0 then 1#64 else 0#64
    let hi := a1 + b1 + c
    lo.toNat + hi.toNat * 2 ^ 64 = (a0.toNat + a1.toNat * 2 ^ 64) + (b0.toNat + b1.toNat * 2 ^ 64) := by
  dsimp only
  have ha0 := a0.isLt; have hb0 := b0.isLt; have ha1 := a1.isLt; have hb1 := b1.isLt
  have hlo : (a0 + b0).toNat = (a0.toNat + b0.toNat) % 2 ^ 64 := BitVec.toNat_add a0 b0
  by_cases hc : a0.toNat + b0.toNat < 2 ^ 64
  · have hlo' : (a0 + b0).toNat = a0.toNat + b0.toNat := by rw [hlo, Nat.mod_eq_of_lt hc]
    have hult : BitVec.ult (a0 + b0) b0 = false := by rw [bv_ult_eq, hlo']; exact decide_eq_false (by omega)
    rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hhi : (a1 + b1).toNat = a1.toNat + b1.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [hlo', hhi]; omega
  · have hlo' : (a0 + b0).toNat = a0.toNat + b0.toNat - 2 ^ 64 := by
      rw [hlo]; omega
    have hult : BitVec.ult (a0 + b0) b0 = true := by rw [bv_ult_eq, hlo']; exact decide_eq_true (by omega)
    rw [hult]; simp only [↓reduceIte]
    have hhi : (a1 + b1 + 1#64).toNat = a1.toNat + b1.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_add]
      have h1 : (1#64 : Word).toNat = 1 := bv1_toNat
      rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hlo', hhi]; omega

/-- Exact 128-bit addition on `BitVec.ofNat` limb pairs when `a + b < 2^128`. -/
private theorem add128_ofNat_eq {a b : Nat} (hlt : a + b < 2 ^ 128) :
    BitVec.ofNat 64 (a % 2 ^ 64) + BitVec.ofNat 64 (b % 2 ^ 64) =
      BitVec.ofNat 64 ((a + b) % 2 ^ 64) ∧
    BitVec.ofNat 64 (a / 2 ^ 64) + BitVec.ofNat 64 (b / 2 ^ 64) +
      (if BitVec.ult (BitVec.ofNat 64 (a % 2 ^ 64) + BitVec.ofNat 64 (b % 2 ^ 64))
          (BitVec.ofNat 64 (b % 2 ^ 64)) then 1#64 else 0#64) =
      BitVec.ofNat 64 ((a + b) / 2 ^ 64) := by
  have ha0 : (BitVec.ofNat 64 (a % 2 ^ 64)).toNat = a % 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_mod]
  have hb0 : (BitVec.ofNat 64 (b % 2 ^ 64)).toNat = b % 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_mod]
  have ha1 : (BitVec.ofNat 64 (a / 2 ^ 64)).toNat = a / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; have : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := (pow_add 2 64 64).symm; omega
  have hb1 : (BitVec.ofNat 64 (b / 2 ^ 64)).toNat = b / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; have : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := (pow_add 2 64 64).symm; omega
  have hsum := add128_eq (a0 := BitVec.ofNat 64 (a % 2 ^ 64)) (a1 := BitVec.ofNat 64 (a / 2 ^ 64))
    (b0 := BitVec.ofNat 64 (b % 2 ^ 64)) (b1 := BitVec.ofNat 64 (b / 2 ^ 64)) (by
      rw [ha0, ha1, hb0, hb1]
      have hda := Nat.div_add_mod a (2 ^ 64)
      have hdb := Nat.div_add_mod b (2 ^ 64)
      rw [Nat.mul_comm (2 ^ 64)] at hda hdb; omega)
  dsimp only at hsum
  have hrhs : (BitVec.ofNat 64 (a % 2 ^ 64)).toNat + (BitVec.ofNat 64 (a / 2 ^ 64)).toNat * 2 ^ 64 +
      ((BitVec.ofNat 64 (b % 2 ^ 64)).toNat + (BitVec.ofNat 64 (b / 2 ^ 64)).toNat * 2 ^ 64) = a + b := by
    rw [ha0, ha1, hb0, hb1]
    have hda := Nat.div_add_mod a (2 ^ 64)
    have hdb := Nat.div_add_mod b (2 ^ 64)
    rw [Nat.mul_comm (2 ^ 64)] at hda hdb; omega
  rw [hrhs] at hsum
  have hlo_lt := (BitVec.ofNat 64 (a % 2 ^ 64) + BitVec.ofNat 64 (b % 2 ^ 64)).isLt
  have h2_128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := (pow_add 2 64 64).symm
  have hdab := Nat.div_add_mod (a + b) (2 ^ 64)
  rw [Nat.mul_comm (2 ^ 64)] at hdab
  have hmab := Nat.mod_lt (a + b) (pow_pos (by decide : 0 < 2) 64)
  have hdiv_lt : (a + b) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← h2_128]; exact hlt)
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_mod]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt]; omega

/-- Exact 128-bit subtraction with borrow when `(a0, a1) ≥ (b0, b1)`. -/
private theorem sub128_eq {a0 a1 b0 b1 : Word}
    (hge : b0.toNat + b1.toNat * 2 ^ 64 ≤ a0.toNat + a1.toNat * 2 ^ 64) :
    let borrow : Word := if BitVec.ult a0 b0 then 1#64 else 0#64
    let lo := a0 - b0
    let hi := a1 - b1 - borrow
    lo.toNat + hi.toNat * 2 ^ 64 = (a0.toNat + a1.toNat * 2 ^ 64) - (b0.toNat + b1.toNat * 2 ^ 64) := by
  dsimp only
  have ha0 := a0.isLt; have hb0 := b0.isLt; have ha1 := a1.isLt; have hb1 := b1.isLt
  by_cases hlt : a0.toNat < b0.toNat
  · have hult : BitVec.ult a0 b0 = true := by rw [bv_ult_eq]; simp [hlt]
    rw [hult]; simp only [↓reduceIte]
    have hlo : (a0 - b0).toNat = 2 ^ 64 + a0.toNat - b0.toNat := by
      rw [BitVec.toNat_sub]; omega
    have hhi1 : (a1 - b1).toNat = a1.toNat - b1.toNat := by
      rw [BitVec.toNat_sub]; omega
    have hhi : (a1 - b1 - 1#64).toNat = a1.toNat - b1.toNat - 1 := by
      rw [BitVec.toNat_sub, hhi1]; have : (1#64 : Word).toNat = 1 := bv1_toNat; rw [this]; omega
    rw [hlo, hhi]; omega
  · have hult : BitVec.ult a0 b0 = false := by rw [bv_ult_eq]; simp [hlt]
    rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
    have hlo : (a0 - b0).toNat = a0.toNat - b0.toNat := by
      rw [BitVec.toNat_sub]; omega
    have hhi : (a1 - b1).toNat = a1.toNat - b1.toNat := by
      rw [BitVec.toNat_sub]; omega
    rw [hlo, hhi]; omega

/-- Cancel a common addend modulo `2^128` (instant, no `omega` on `% 2^128`). -/
private theorem mod_add_right_cancel {M u v p : Nat} (hM : 0 < M)
    (hu : u < M) (hv : v < M) (h : (u + p) % M = (v + p) % M) : u = v := by
  have h1 : (u + p) % M = (u + p % M) % M := by rw [Nat.add_mod_mod]
  have h2 : (v + p) % M = (v + p % M) % M := by rw [Nat.add_mod_mod]
  rw [h1, h2] at h
  have hp : p % M < M := Nat.mod_lt p hM
  have hu1 : u + p % M < 2 * M := by omega
  have hv1 : v + p % M < 2 * M := by omega
  by_cases hA : u + p % M < M <;> by_cases hB : v + p % M < M
  · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h; omega
  · have hBm : (v + p % M) % M = v + p % M - M := by
      have := Nat.mod_eq_sub_mod (by omega : M ≤ v + p % M)
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hA, hBm] at h; omega
  · have hAm : (u + p % M) % M = u + p % M - M := by
      have := Nat.mod_eq_sub_mod (by omega : M ≤ u + p % M)
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hAm, Nat.mod_eq_of_lt hB] at h; omega
  · have hAm : (u + p % M) % M = u + p % M - M := by
      have := Nat.mod_eq_sub_mod (by omega : M ≤ u + p % M)
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hBm : (v + p % M) % M = v + p % M - M := by
      have := Nat.mod_eq_sub_mod (by omega : M ≤ v + p % M)
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hAm, hBm] at h; omega

/-- 128-bit modular `x - p + N` recovers `r < 2^128` whenever `A + N ≡ P + r (mod 2^128)`. -/
private theorem sub128_add128_eq {a0 a1 p0 p1 n0 n1 : Word}
    (r : Nat) (hr : r < 2 ^ 128)
    (hmod : (a0.toNat + a1.toNat * 2 ^ 64 + (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 =
            (p0.toNat + p1.toNat * 2 ^ 64 + r) % 2 ^ 128) :
    let b1 : Word := if BitVec.ult a0 p0 then 1#64 else 0#64
    let d0 := a0 - p0
    let d1 := a1 - p1 - b1
    let r0 := d0 + n0
    let c2 : Word := if BitVec.ult r0 n0 then 1#64 else 0#64
    let r1 := d1 + n1 + c2
    r0.toNat + r1.toNat * 2 ^ 64 = r := by
  dsimp only
  have ha0 := a0.isLt; have ha1 := a1.isLt
  have hp0 := p0.isLt; have hp1 := p1.isLt
  have hn0 := n0.isLt; have hn1 := n1.isLt
  have hmul_mod : ∀ u v : Nat, (u + v % 2 ^ 64 * 2 ^ 64) % 2 ^ 128 = (u + v * 2 ^ 64) % 2 ^ 128 := by
    intro u v
    have hdiv : v = v % 2 ^ 64 + v / 2 ^ 64 * 2 ^ 64 := (Nat.mod_add_div' v (2 ^ 64)).symm
    conv_rhs => rw [hdiv, Nat.add_mul, Nat.mul_assoc, show 2 ^ 64 * 2 ^ 64 = 2 ^ 128 from (pow_add 2 64 64).symm,
                    ← Nat.add_assoc, Nat.add_mul_mod_self_right]
  set d0 := a0 - p0
  set d1 := a1 - p1 - (if BitVec.ult a0 p0 then 1#64 else 0#64)
  have hd0 := d0.isLt; have hd1 := d1.isLt
  have hd_mod : (d0.toNat + d1.toNat * 2 ^ 64 + (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128 =
      (a0.toNat + a1.toNat * 2 ^ 64) % 2 ^ 128 := by
    dsimp only [d0, d1]
    by_cases hlt : a0.toNat < p0.toNat
    · have hult : BitVec.ult a0 p0 = true := by rw [bv_ult_eq]; simp [hlt]
      rw [hult]; simp only [↓reduceIte]
      have h1 : (a0 - p0).toNat = 2 ^ 64 + a0.toNat - p0.toNat := by rw [BitVec.toNat_sub]; omega
      have h2 : (a1 - p1 - 1#64).toNat = (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) % 2 ^ 64 := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub]; have : (1#64 : Word).toNat = 1 := bv1_toNat; rw [this]; omega
      rw [h1, h2]
      have h3 : 2 ^ 64 + a0.toNat - p0.toNat + (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) % 2 ^ 64 * 2 ^ 64 +
          (p0.toNat + p1.toNat * 2 ^ 64) =
          (2 ^ 64 + a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64)) +
          (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) % 2 ^ 64 * 2 ^ 64 := by ring
      rw [h3, hmul_mod]
      have h4 : 2 ^ 64 + a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
          (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) * 2 ^ 64 =
          a0.toNat + a1.toNat * 2 ^ 64 + 2 * 2 ^ 128 := by
        have hx1 : 2 ^ 64 + a0.toNat - p0.toNat + p0.toNat = a0.toNat + 2 ^ 64 := by omega
        have hx2 : 2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1 + p1.toNat = a1.toNat + (2 * 2 ^ 64 - 1) := by omega
        have hstep : 2 ^ 64 + a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
            (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) * 2 ^ 64 =
            (2 ^ 64 + a0.toNat - p0.toNat + p0.toNat) +
            (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1 + p1.toNat) * 2 ^ 64 := by ring
        rw [hstep, hx1, hx2, show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 from (pow_add 2 64 64).symm]; ring
      rw [h4, Nat.add_mul_mod_self_right]
    · have hult : BitVec.ult a0 p0 = false := by rw [bv_ult_eq]; simp [hlt]
      rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
      have h1 : (a0 - p0).toNat = a0.toNat - p0.toNat := by rw [BitVec.toNat_sub]; omega
      have h2 : (a1 - p1).toNat = (2 ^ 64 + a1.toNat - p1.toNat) % 2 ^ 64 := by rw [BitVec.toNat_sub]; omega
      rw [h1, h2]
      have h3 : a0.toNat - p0.toNat + (2 ^ 64 + a1.toNat - p1.toNat) % 2 ^ 64 * 2 ^ 64 +
          (p0.toNat + p1.toNat * 2 ^ 64) =
          (a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64)) +
          (2 ^ 64 + a1.toNat - p1.toNat) % 2 ^ 64 * 2 ^ 64 := by ring
      rw [h3, hmul_mod]
      have h4 : a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
          (2 ^ 64 + a1.toNat - p1.toNat) * 2 ^ 64 =
          a0.toNat + a1.toNat * 2 ^ 64 + 1 * 2 ^ 128 := by
        have hx1 : a0.toNat - p0.toNat + p0.toNat = a0.toNat := by omega
        have hx2 : 2 ^ 64 + a1.toNat - p1.toNat + p1.toNat = a1.toNat + 2 ^ 64 := by omega
        have hstep : a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
            (2 ^ 64 + a1.toNat - p1.toNat) * 2 ^ 64 =
            (a0.toNat - p0.toNat + p0.toNat) + (2 ^ 64 + a1.toNat - p1.toNat + p1.toNat) * 2 ^ 64 := by ring
        rw [hstep, hx1, hx2, show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 from (pow_add 2 64 64).symm]; ring
      rw [h4, Nat.add_mul_mod_self_right]
  set r0 := d0 + n0
  set r1 := d1 + n1 + (if BitVec.ult r0 n0 then 1#64 else 0#64)
  have hr_mod : (r0.toNat + r1.toNat * 2 ^ 64) % 2 ^ 128 =
      (d0.toNat + d1.toNat * 2 ^ 64 + (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 := by
    dsimp only [r0, r1]
    have hlo : (d0 + n0).toNat = (d0.toNat + n0.toNat) % 2 ^ 64 := BitVec.toNat_add d0 n0
    by_cases hc : d0.toNat + n0.toNat < 2 ^ 64
    · have hlo' : (d0 + n0).toNat = d0.toNat + n0.toNat := by rw [hlo, Nat.mod_eq_of_lt hc]
      have hult : BitVec.ult (d0 + n0) n0 = false := by rw [bv_ult_eq, hlo']; exact decide_eq_false (by omega)
      rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      rw [hlo', BitVec.toNat_add, hmul_mod]
      congr 1; ring
    · have hlo' : (d0 + n0).toNat = d0.toNat + n0.toNat - 2 ^ 64 := by rw [hlo]; omega
      have hult : BitVec.ult (d0 + n0) n0 = true := by rw [bv_ult_eq, hlo']; exact decide_eq_true (by omega)
      rw [hult]; simp only [↓reduceIte]
      have hhi : (d1 + n1 + 1#64).toNat = (d1.toNat + n1.toNat + 1) % 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_add]; have : (1#64 : Word).toNat = 1 := bv1_toNat; rw [this, Nat.mod_add_mod]
      rw [hlo', hhi, hmul_mod]
      apply congrArg (· % 2 ^ 128)
      have h2 : (d1.toNat + n1.toNat + 1) * 2 ^ 64 = (d1.toNat + n1.toNat) * 2 ^ 64 + 2 ^ 64 := by rw [Nat.add_mul, Nat.one_mul]
      rw [h2]; have h3 : d0.toNat + n0.toNat - 2 ^ 64 + ((d1.toNat + n1.toNat) * 2 ^ 64 + 2 ^ 64) = (d0.toNat + n0.toNat - 2 ^ 64 + 2 ^ 64) + (d1.toNat + n1.toNat) * 2 ^ 64 := by ring
      rw [h3, Nat.sub_add_cancel (by omega : 2 ^ 64 ≤ d0.toNat + n0.toNat)]; ring
  have hr_lt : r0.toNat + r1.toNat * 2 ^ 64 < 2 ^ 128 := by
    have h1 := r0.isLt; have h2 := r1.isLt
    have h3 : r0.toNat + r1.toNat * 2 ^ 64 < (r1.toNat + 1) * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h3 (le_trans (Nat.mul_le_mul_right _ h2) (le_of_eq (pow_add 2 64 64).symm))
  apply mod_add_right_cancel (M := 2 ^ 128) (p := p0.toNat + p1.toNat * 2 ^ 64) (pow_pos (by decide : 0 < 2) 128) hr_lt hr
  calc (r0.toNat + r1.toNat * 2 ^ 64 + (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128
      = ((r0.toNat + r1.toNat * 2 ^ 64) % 2 ^ 128 + (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128 := by
          exact (Nat.mod_add_mod _ _ _).symm
    _ = ((d0.toNat + d1.toNat * 2 ^ 64 + (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 +
          (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128 := by rw [hr_mod]
    _ = (d0.toNat + d1.toNat * 2 ^ 64 + (p0.toNat + p1.toNat * 2 ^ 64) +
          (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 := by
          rw [Nat.mod_add_mod]; congr 1; ring
    _ = ((d0.toNat + d1.toNat * 2 ^ 64 + (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128 +
          (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 := by
          exact (Nat.mod_add_mod _ _ _).symm
    _ = ((a0.toNat + a1.toNat * 2 ^ 64) % 2 ^ 128 + (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 := by rw [hd_mod]
    _ = (a0.toNat + a1.toNat * 2 ^ 64 + (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 :=
          Nat.mod_add_mod _ _ _
    _ = (p0.toNat + p1.toNat * 2 ^ 64 + r) % 2 ^ 128 := hmod
    _ = (r + (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128 := by congr 1; ring


/-- Direct 128-bit modular subtraction identity `(a - p) mod 2^128 = r` (for `chc_ge`). -/
private theorem sub128_mod_eq {a0 a1 p0 p1 : Word} (r : Nat) (hr : r < 2 ^ 128)
    (hmod : (a0.toNat + a1.toNat * 2 ^ 64) % 2 ^ 128 = (p0.toNat + p1.toNat * 2 ^ 64 + r) % 2 ^ 128) :
    (a0 - p0).toNat + (a1 - p1 - (if BitVec.ult a0 p0 then 1#64 else 0#64)).toNat * 2 ^ 64 = r := by
  have h2_128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := (pow_add 2 64 64).symm
  have hmul_mod : ∀ u v : Nat, (u + v % 2 ^ 64 * 2 ^ 64) % 2 ^ 128 = (u + v * 2 ^ 64) % 2 ^ 128 := by
    intro u v
    have hdiv := Nat.div_add_mod v (2 ^ 64)
    have h1 : u + v * 2 ^ 64 = u + v % 2 ^ 64 * 2 ^ 64 + (v / 2 ^ 64) * 2 ^ 128 := by
      calc u + v * 2 ^ 64
          = u + (2 ^ 64 * (v / 2 ^ 64) + v % 2 ^ 64) * 2 ^ 64 := by rw [hdiv]
        _ = u + v % 2 ^ 64 * 2 ^ 64 + (v / 2 ^ 64) * (2 ^ 64 * 2 ^ 64) := by ring
        _ = u + v % 2 ^ 64 * 2 ^ 64 + (v / 2 ^ 64) * 2 ^ 128 := by rw [h2_128]
    rw [h1, Nat.add_mul_mod_self_right]
  set d0 := a0 - p0
  set d1 := a1 - p1 - (if BitVec.ult a0 p0 then 1#64 else 0#64)
  have hd_lt : d0.toNat + d1.toNat * 2 ^ 64 < 2 ^ 128 := by
    have h1 := d0.isLt; have h2 := d1.isLt
    have h3 : d0.toNat + d1.toNat * 2 ^ 64 < (d1.toNat + 1) * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h3 (le_trans (Nat.mul_le_mul_right _ h2) (le_of_eq h2_128.symm))
  have hd_mod : (d0.toNat + d1.toNat * 2 ^ 64 + (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128 =
      (a0.toNat + a1.toNat * 2 ^ 64) % 2 ^ 128 := by
    dsimp only [d0, d1]
    by_cases hlt : a0.toNat < p0.toNat
    · have hult : BitVec.ult a0 p0 = true := by rw [bv_ult_eq]; simp [hlt]
      rw [hult]; simp only [↓reduceIte]
      have h1 : (a0 - p0).toNat = 2 ^ 64 + a0.toNat - p0.toNat := by rw [BitVec.toNat_sub]; omega
      have h2 : (a1 - p1 - 1#64).toNat = (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) % 2 ^ 64 := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub, bv1_toNat]; omega
      rw [h1, h2]
      have h3 : 2 ^ 64 + a0.toNat - p0.toNat + (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) % 2 ^ 64 * 2 ^ 64 +
          (p0.toNat + p1.toNat * 2 ^ 64) =
          (2 ^ 64 + a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64)) +
          (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) % 2 ^ 64 * 2 ^ 64 := by ring
      rw [h3, hmul_mod]
      have h4 : 2 ^ 64 + a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
          (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) * 2 ^ 64 =
          a0.toNat + a1.toNat * 2 ^ 64 + 2 * 2 ^ 128 := by
        have hx1 : 2 ^ 64 + a0.toNat - p0.toNat + p0.toNat = a0.toNat + 2 ^ 64 := by omega
        have hx2 : 2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1 + p1.toNat = a1.toNat + (2 * 2 ^ 64 - 1) := by omega
        have hstep : 2 ^ 64 + a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
            (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) * 2 ^ 64 =
            (2 ^ 64 + a0.toNat - p0.toNat + p0.toNat) +
            (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1 + p1.toNat) * 2 ^ 64 := by ring
        rw [hstep, hx1, hx2, show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 from (pow_add 2 64 64).symm]; ring
      rw [h4, Nat.add_mul_mod_self_right]
    · have hult : BitVec.ult a0 p0 = false := by rw [bv_ult_eq]; simp [hlt]
      rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
      have h1 : (a0 - p0).toNat = a0.toNat - p0.toNat := by rw [BitVec.toNat_sub]; omega
      have h2 : (a1 - p1).toNat = (2 ^ 64 + a1.toNat - p1.toNat) % 2 ^ 64 := by rw [BitVec.toNat_sub]; omega
      rw [h1, h2]
      have h3 : a0.toNat - p0.toNat + (2 ^ 64 + a1.toNat - p1.toNat) % 2 ^ 64 * 2 ^ 64 +
          (p0.toNat + p1.toNat * 2 ^ 64) =
          (a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64)) +
          (2 ^ 64 + a1.toNat - p1.toNat) % 2 ^ 64 * 2 ^ 64 := by ring
      rw [h3, hmul_mod]
      have h4 : a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
          (2 ^ 64 + a1.toNat - p1.toNat) * 2 ^ 64 =
          a0.toNat + a1.toNat * 2 ^ 64 + 1 * 2 ^ 128 := by
        have hx1 : a0.toNat - p0.toNat + p0.toNat = a0.toNat := by omega
        have hx2 : 2 ^ 64 + a1.toNat - p1.toNat + p1.toNat = a1.toNat + 2 ^ 64 := by omega
        have hstep : a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
            (2 ^ 64 + a1.toNat - p1.toNat) * 2 ^ 64 =
            (a0.toNat - p0.toNat + p0.toNat) + (2 ^ 64 + a1.toNat - p1.toNat + p1.toNat) * 2 ^ 64 := by ring
        rw [hstep, hx1, hx2, show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 from (pow_add 2 64 64).symm]; ring
      rw [h4, Nat.add_mul_mod_self_right]
  apply mod_add_right_cancel (M := 2 ^ 128) (p := p0.toNat + p1.toNat * 2 ^ 64) (pow_pos (by decide : 0 < 2) 128) hd_lt hr
  rw [hd_mod, hmod, Nat.add_comm r]

/-! ============================================================================
    SECTION 1: `check_hwots_carry` (`51` words, `≤ 62` cyc ok / `≤ 48` cyc fail)
    ============================================================================ -/

/-- The `HT_PARAMS[l]` fields the decoder group reads (stride `128 B`, `l = 0..3`), written by `cinit`
    (`TablesAndCtrs.cinit_spec`): `+32` `N_HTX l` low word, `+40` high word, `+48` `N_HTX l / 2^72`,
    `+56` `474 · htDigitRadix l`, `+112` `htDigitRadix l`. -/
def HtRankParamsAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem (b + 32#64) = BitVec.ofNat 64 (N_HTX l) ∧
    s.getMem (b + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
    s.getMem (b + 48#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 72) ∧
    s.getMem (b + 56#64) = BitVec.ofNat 64 (WOTS_HIT_K * htDigitRadix l) ∧
    s.getMem (b + 112#64) = BitVec.ofNat 64 (htDigitRadix l)

/-- Exact set of registers clobbered by `check_hwots_carry`. -/
def checkHwotsCarryClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Acceptance predicate of `check_hwots_carry`: `hwX ans < WOTS_HIT_K * htDigitRadix l * N_HTX l`
    (`= hwCap l`, the accepted slab of `decodePairC`). -/
def hwotsCarryOk (l : Nat) (ans : BitVec 256) : Prop :=
  hwX ans < WOTS_HIT_K * htDigitRadix l * N_HTX l

instance (l : Nat) (ans : BitVec 256) : Decidable (hwotsCarryOk l ans) := by
  unfold hwotsCarryOk; infer_instance

theorem decodePairC_isSome_iff_ok (l : Nat) (ans : BitVec 256) :
    (decodePairC l ans).isSome = true ↔ hwotsCarryOk l ans := by
  unfold decodePairC hwotsCarryOk
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun hc => (by cases hc), fun h' => absurd h' h⟩

private def chcBlk0    : List (BitVec 32) := (checkHwotsCarryCode.drop 0).take 8
private def chcBlk1    : List (BitVec 32) := (checkHwotsCarryCode.drop 9).take 7
private def chcBlk2    : List (BitVec 32) := (checkHwotsCarryCode.drop 16).take 9
private def chcBlkC25  : List (BitVec 32) := (checkHwotsCarryCode.drop 25).take 1
private def chcBlkC26  : List (BitVec 32) := (checkHwotsCarryCode.drop 26).take 1
private def chcBlkC27  : List (BitVec 32) := (checkHwotsCarryCode.drop 27).take 1
private def chcBlkC28  : List (BitVec 32) := (checkHwotsCarryCode.drop 28).take 1
private def chcBlkC29  : List (BitVec 32) := (checkHwotsCarryCode.drop 29).take 1
private def chcBlkSub1 : List (BitVec 32) := (checkHwotsCarryCode.drop 30).take 10
private def chcBlkGe0  : List (BitVec 32) := (checkHwotsCarryCode.drop 40).take 1
private def chcBlkGe1  : List (BitVec 32) := (checkHwotsCarryCode.drop 41).take 4
private def chcBlkOk   : List (BitVec 32) := (checkHwotsCarryCode.drop 45).take 3
private def chcBlkFail : List (BitVec 32) := (checkHwotsCarryCode.drop 49).take 1

shrincs_block chcSym0    := symRun {} chcBlk0 0x1000#64 12
shrincs_block chcSym1    := symRun {} chcBlk1 0x1000#64 12
shrincs_block chcSym2    := symRun {} chcBlk2 0x1000#64 16
shrincs_block chcSymC25  := symRun {} chcBlkC25 0x1000#64 4
shrincs_block chcSymC26  := symRun {} chcBlkC26 0x1000#64 4
shrincs_block chcSymC27  := symRun {} chcBlkC27 0x1000#64 4
shrincs_block chcSymC28  := symRun {} chcBlkC28 0x1000#64 4
shrincs_block chcSymC29  := symRun {} chcBlkC29 0x1000#64 4
shrincs_block chcSymSub1 := symRun {} chcBlkSub1 0x1000#64 16
shrincs_block chcSymGe0  := symRun {} chcBlkGe0 0x1000#64 4
shrincs_block chcSymGe1  := symRun {} chcBlkGe1 0x1000#64 8
shrincs_block chcSymOk   := symRun {} chcBlkOk 0x1000#64 6
shrincs_block chcSymFail := symRun {} chcBlkFail 0x1000#64 4

private theorem chcIndep0    : allPcIndep chcBlk0 = true := rfl
private theorem chcIndep1    : allPcIndep chcBlk1 = true := rfl
private theorem chcIndep2    : allPcIndep chcBlk2 = true := rfl
private theorem chcIndepC25  : allPcIndep chcBlkC25 = true := rfl
private theorem chcIndepC26  : allPcIndep chcBlkC26 = true := rfl
private theorem chcIndepC27  : allPcIndep chcBlkC27 = true := rfl
private theorem chcIndepC28  : allPcIndep chcBlkC28 = true := rfl
private theorem chcIndepC29  : allPcIndep chcBlkC29 = true := rfl
private theorem chcIndepSub1 : allPcIndep chcBlkSub1 = true := rfl
private theorem chcIndepGe0  : allPcIndep chcBlkGe0 = true := rfl
private theorem chcIndepGe1  : allPcIndep chcBlkGe1 = true := rfl
private theorem chcIndepOk   : allPcIndep chcBlkOk = true := rfl
private theorem chcIndepFail : allPcIndep chcBlkFail = true := rfl

private theorem chcPres0    : regFilePreserved [.x5, .x6, .x14, .x15] chcSym0.res.st.regs = true := rfl
private theorem chcPres1    : regFilePreserved [.x7, .x17, .x28, .x29] chcSym1.res.st.regs = true := rfl
private theorem chcPres2    : regFilePreserved [.x7, .x11, .x13, .x28, .x30, .x31] chcSym2.res.st.regs = true := rfl
private theorem chcPresC25  : regFilePreserved [] chcSymC25.res.st.regs = true := rfl
private theorem chcPresC26  : regFilePreserved [] chcSymC26.res.st.regs = true := rfl
private theorem chcPresC27  : regFilePreserved [] chcSymC27.res.st.regs = true := rfl
private theorem chcPresC28  : regFilePreserved [] chcSymC28.res.st.regs = true := rfl
private theorem chcPresC29  : regFilePreserved [] chcSymC29.res.st.regs = true := rfl
private theorem chcPresSub1 : regFilePreserved [.x7, .x11, .x13, .x17] chcSymSub1.res.st.regs = true := rfl
private theorem chcPresGe0  : regFilePreserved [] chcSymGe0.res.st.regs = true := rfl
private theorem chcPresGe1  : regFilePreserved [.x7, .x11, .x13] chcSymGe1.res.st.regs = true := rfl
private theorem chcPresOk   : regFilePreserved [.x7, .x10, .x12] chcSymOk.res.st.regs = true := rfl
private theorem chcPresFail : regFilePreserved [.x10] chcSymFail.res.st.regs = true := rfl

private theorem chcMemNil0    : chcSym0.res.st.mem = [] := rfl
private theorem chcMemNil1    : chcSym1.res.st.mem = [] := rfl
private theorem chcMemNil2    : chcSym2.res.st.mem = [] := rfl
private theorem chcMemNilC25  : chcSymC25.res.st.mem = [] := rfl
private theorem chcMemNilC26  : chcSymC26.res.st.mem = [] := rfl
private theorem chcMemNilC27  : chcSymC27.res.st.mem = [] := rfl
private theorem chcMemNilC28  : chcSymC28.res.st.mem = [] := rfl
private theorem chcMemNilC29  : chcSymC29.res.st.mem = [] := rfl
private theorem chcMemNilSub1 : chcSymSub1.res.st.mem = [] := rfl
private theorem chcMemNilGe0  : chcSymGe0.res.st.mem = [] := rfl
private theorem chcMemNilGe1  : chcSymGe1.res.st.mem = [] := rfl
private theorem chcMemNilOk   : chcSymOk.res.st.mem = [] := rfl
private theorem chcMemNilFail : chcSymFail.res.st.mem = [] := rfl

private theorem decode_lbu_x16_x6_16 : decodeInstruction 0x01034803#32 = some (.base (.LBU .x16 .x6 16#12)) := rfl

private theorem hwX_decomp (ans : BitVec 256) :
    hwX ans =
      (ans.extractLsb' 0 64).toNat +
      (ans.extractLsb' 64 64).toNat * 2 ^ 64 +
      (ans.extractLsb' 128 8).toNat * 2 ^ 128 := by
  have h1 : ans.extractLsb' 0 136 =
      BitVec.ofNat 136 ((ans.extractLsb' 0 64).toNat +
        (ans.extractLsb' 64 64).toNat * 2 ^ 64 +
        (ans.extractLsb' 128 8).toNat * 2 ^ 128) := by
    have h0 := (ans.extractLsb' 0 64).isLt
    have hm := (ans.extractLsb' 64 64).isLt
    have h01 : (ans.extractLsb' 0 64).toNat + (ans.extractLsb' 64 64).toNat * 2 ^ 64 < 2 ^ 128 := by omega
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb', Nat.zero_add,
        testBit_add_mul_two_pow h01]
    by_cases h128 : i < 128
    · rw [if_pos h128, testBit_add_mul_two_pow h0]
      by_cases h64 : i < 64
      · rw [if_pos h64, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']; simp [hi, h64]
      · rw [if_neg h64, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
        simp [hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
    · rw [if_neg h128, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
      simp [hi, show i - 128 < 8 by omega, show 128 + (i - 128) = i by omega]
  unfold hwX
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := (ans.extractLsb' 0 64).isLt
  have := (ans.extractLsb' 64 64).isLt
  have := (ans.extractLsb' 128 8).isLt
  omega

private theorem hwots_top64_word (ans : BitVec 256) :
    ((((ans.extractLsb' 128 8).zeroExtend 64) <<< ((56#64 : Word).toNat % 64)) |||
      ((ans.extractLsb' 64 64) >>> ((8#64 : Word).toNat % 64))) =
      BitVec.ofNat 64 (hwX ans / 2 ^ 72) := by
  have hdec := hwX_decomp ans
  have h0 := (ans.extractLsb' 0 64).isLt
  have hm := (ans.extractLsb' 64 64).isLt
  have hh := (ans.extractLsb' 128 8).isLt
  have hdiv : hwX ans / 2 ^ 72 =
      (ans.extractLsb' 64 64).toNat / 2 ^ 8 + (ans.extractLsb' 128 8).toNat * 2 ^ 56 := by
    rw [hdec]; omega
  have hmid56 : (ans.extractLsb' 64 64).toNat / 2 ^ 8 < 2 ^ 56 := by omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, hdiv, testBit_add_mul_two_pow hmid56]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.testBit_toNat, Nat.testBit_div_two_pow, hi, decide_true, Bool.true_and,
    show (56#64 : Word).toNat % 64 = 56 from rfl,
    show (8#64 : Word).toNat % 64 = 8 from rfl]
  by_cases h56 : i < 56
  · simp [h56, show 8 + i < 64 by omega, show i + 8 = 8 + i by omega]
  · simp [h56, show ¬ (8 + i < 64) by omega, show i - 56 < 8 by omega, show i - 56 < 64 by omega]

private theorem getByte_hout16 (s : MachineState) (ans : BitVec 256)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    s.getByte (ADDR_HOUT + 16#64) = ans.extractLsb' 128 8 := by
  unfold MachineState.getByte
  have hal : alignToDword (ADDR_HOUT + 16#64) = ADDR_HOUT + 16#64 := rfl
  have hbo : byteOffset (ADDR_HOUT + 16#64) = 0 := rfl
  rw [hal, hbo, hm2]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [extractByte, BitVec.getLsbD_extractLsb', hi, show i < 64 by omega]

private theorem nHtx_bounds (l : Nat) (hl : l < 4) :
    N_HTX l < 2 ^ 112 ∧
    0 < N_HTX l / 2 ^ 72 ∧
    N_HTX l / 2 ^ 72 < 2 ^ 64 ∧
    WOTS_HIT_K * htDigitRadix l < N_HTX l / 2 ^ 72 ∧
    WOTS_HIT_K * htDigitRadix l < 2 ^ 25 ∧
    htDigitRadix l < 2 ^ 64 := by
  match l, hl with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide

/-- Core 136-bit quotient estimate lemma:
    `q_est = (x / 2^72) / (N / 2^72)` satisfies:
    1. `x / N ≤ q_est` always;
    2. if `x < KH_T * N`, then `q_est ≤ KH_T`;
    3. if `q_est ≤ KH_T`, then `q_est = x / N ∨ q_est = x / N + 1` (and `q_est * N < 2^136`). -/
private theorem q_est_props {l x : Nat} (hl : l < 4) (_hx : x < 2 ^ 136) :
    let N := N_HTX l
    let Ttop := N / 2 ^ 72
    let khT := WOTS_HIT_K * htDigitRadix l
    let q := x / N
    let qEst := (x / 2 ^ 72) / Ttop
    q ≤ qEst ∧
    (x < khT * N → qEst ≤ khT) ∧
    (qEst ≤ khT → (qEst = q ∨ qEst = q + 1) ∧ qEst * N < 2 ^ 136) := by
  dsimp only
  obtain ⟨hN112, hTpos, _, hkhLtT, hkh25, _⟩ := nHtx_bounds l hl
  have hNpos : 0 < N_HTX l := nHtx_pos l
  have hN_ge : N_HTX l / 2 ^ 72 * 2 ^ 72 ≤ N_HTX l := Nat.div_mul_le_self _ _
  have hN_lt : N_HTX l < (N_HTX l / 2 ^ 72 + 1) * 2 ^ 72 := by
    have h1 := Nat.div_add_mod (N_HTX l) (2 ^ 72)
    have h2 := Nat.mod_lt (N_HTX l) (pow_pos (by decide : 0 < 2) 72)
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hq_le : x / N_HTX l ≤ x / 2 ^ 72 / (N_HTX l / 2 ^ 72) := by
    rw [Nat.le_div_iff_mul_le hTpos]
    have h1 : x / N_HTX l * (N_HTX l / 2 ^ 72) * 2 ^ 72 ≤ x := by
      calc x / N_HTX l * (N_HTX l / 2 ^ 72) * 2 ^ 72
          = x / N_HTX l * (N_HTX l / 2 ^ 72 * 2 ^ 72) := Nat.mul_assoc _ _ _
        _ ≤ x / N_HTX l * N_HTX l := Nat.mul_le_mul_left _ hN_ge
        _ ≤ x := Nat.div_mul_le_self _ _
    omega
  refine ⟨hq_le, ?_, ?_⟩
  · intro hxlt
    have hlt_top : x / 2 ^ 72 < (WOTS_HIT_K * htDigitRadix l + 1) * (N_HTX l / 2 ^ 72) := by
      have h1 : WOTS_HIT_K * htDigitRadix l * N_HTX l <
          (WOTS_HIT_K * htDigitRadix l + 1) * (N_HTX l / 2 ^ 72) * 2 ^ 72 := by
        have h2 : WOTS_HIT_K * htDigitRadix l * N_HTX l <
            WOTS_HIT_K * htDigitRadix l * ((N_HTX l / 2 ^ 72 + 1) * 2 ^ 72) :=
          Nat.mul_lt_mul_of_pos_left hN_lt (Nat.mul_pos (by decide) (htDigitRadix_pos l))
        have h3 : WOTS_HIT_K * htDigitRadix l * 2 ^ 72 < (N_HTX l / 2 ^ 72) * 2 ^ 72 :=
          Nat.mul_lt_mul_of_pos_right hkhLtT (pow_pos (by decide : 0 < 2) 72)
        calc WOTS_HIT_K * htDigitRadix l * N_HTX l
            < WOTS_HIT_K * htDigitRadix l * ((N_HTX l / 2 ^ 72 + 1) * 2 ^ 72) := h2
          _ = WOTS_HIT_K * htDigitRadix l * (N_HTX l / 2 ^ 72) * 2 ^ 72 + WOTS_HIT_K * htDigitRadix l * 2 ^ 72 := by ring
          _ < WOTS_HIT_K * htDigitRadix l * (N_HTX l / 2 ^ 72) * 2 ^ 72 + (N_HTX l / 2 ^ 72) * 2 ^ 72 := Nat.add_lt_add_left h3 _
          _ = (WOTS_HIT_K * htDigitRadix l + 1) * (N_HTX l / 2 ^ 72) * 2 ^ 72 := by ring
      omega
    have := (Nat.div_lt_iff_lt_mul hTpos).mpr hlt_top
    omega
  · intro hle
    set qe := x / 2 ^ 72 / (N_HTX l / 2 ^ 72)
    have hprod_lt : qe * N_HTX l < x + N_HTX l := by
      have h1 : qe * (N_HTX l / 2 ^ 72) * 2 ^ 72 ≤ x := by
        have ha : qe * (N_HTX l / 2 ^ 72) ≤ x / 2 ^ 72 := Nat.div_mul_le_self _ _
        have hb : x / 2 ^ 72 * 2 ^ 72 ≤ x := Nat.div_mul_le_self _ _
        exact le_trans (Nat.mul_le_mul_right _ ha) hb
      have h2 : qe * 2 ^ 72 < N_HTX l := by
        have h3 : qe * 2 ^ 72 ≤ WOTS_HIT_K * htDigitRadix l * 2 ^ 72 := Nat.mul_le_mul_right _ hle
        have h4 : WOTS_HIT_K * htDigitRadix l * 2 ^ 72 < N_HTX l / 2 ^ 72 * 2 ^ 72 :=
          Nat.mul_lt_mul_of_pos_right hkhLtT (pow_pos (by decide : 0 < 2) 72)
        exact lt_of_le_of_lt h3 (lt_of_lt_of_le h4 hN_ge)
      have h3 : qe * N_HTX l ≤ qe * ((N_HTX l / 2 ^ 72 + 1) * 2 ^ 72) :=
        Nat.mul_le_mul_left _ (le_of_lt hN_lt)
      have h4 : qe * ((N_HTX l / 2 ^ 72 + 1) * 2 ^ 72) = qe * (N_HTX l / 2 ^ 72) * 2 ^ 72 + qe * 2 ^ 72 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
      exact lt_of_le_of_lt (h4 ▸ h3) (Nat.add_lt_add_of_le_of_lt h1 h2)
    have hqEst_le : qe ≤ x / N_HTX l + 1 := by
      by_contra hgt
      have hge2 : x / N_HTX l + 2 ≤ qe := by omega
      have h1 : (x / N_HTX l + 2) * N_HTX l ≤ qe * N_HTX l := Nat.mul_le_mul_right _ hge2
      have h2 : x < (x / N_HTX l + 1) * N_HTX l := by
        have hd := Nat.div_add_mod x (N_HTX l)
        have hm := Nat.mod_lt x hNpos
        rw [Nat.mul_comm] at hd
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 : (x / N_HTX l + 2) * N_HTX l = (x / N_HTX l + 1) * N_HTX l + N_HTX l := by
        rw [show x / N_HTX l + 2 = (x / N_HTX l + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have h136 : x / 2 ^ 72 / (N_HTX l / 2 ^ 72) * N_HTX l < 2 ^ 136 := by
      have hcap : WOTS_HIT_K * htDigitRadix l * N_HTX l < 2 ^ 136 := hwCap_lt l
      have : x / 2 ^ 72 / (N_HTX l / 2 ^ 72) * N_HTX l ≤ WOTS_HIT_K * htDigitRadix l * N_HTX l :=
        Nat.mul_le_mul_right _ hle
      omega
    exact ⟨by omega, h136⟩

private theorem chc_fail_finish {image : Image} {base : Word}
    (hcode : CodeAt image base checkHwotsCarryCode)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) chcBlkFail)
    (hretFail : checkHwotsCarryCode[50]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 49)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc chcSymFail chcIndepFail hsubFail s hpc trivial
  set s2 := chcSymFail.res.st.toState s
    (chcSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 49) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved chcPresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil chcMemNilFail s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 50) := by
    simp only [s2, SymState.toState_pc, chcSymFail.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 49)) 4#64
  have hstRet := Steps.of_ret hcode 50 hretFail s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hst.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, chcSymFail.res, RegFile.get, E.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩


private theorem accessValid_htParam (l off : Nat) (hl : l < 4) (hoff : off < 128) (hal : off % 8 = 0) :
    accessValid (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 off) 8 = true := by
  have h : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 off).toNat = 0x2c00 + 128 * l + off := by
    rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 by rfl, bv_ofNat_add, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)]
  exact accessValid_of_nat _ 8 (by rw [h]; unfold MEMORY_BYTES; omega) (by rw [h]; omega)

private theorem chc_ok_finish {image : Image} {base : Word}
    (hcode : CodeAt image base checkHwotsCarryCode)
    (hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) chcBlkOk)
    (hretOk : checkHwotsCarryCode[48]? = some 0x00008067#32)
    (l q : Nat) (hl : l < 4) (hq : q < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 45))
    (hx5 : s.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 q)
    (hht : HtRankParamsAt s) :
    ∃ t : MachineState,
      Steps image s 4 7 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 1#64 ∧
      t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x12 = BitVec.ofNat 64 (q % htDigitRadix l) ∧
      t.getReg .x13 = s.getReg .x13 ∧
      RegsPreserved [.x7, .x10, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hTmem : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 112#64) =
      BitVec.ofNat 64 (htDigitRadix l) := (hht l hl).2.2.2.2
  have hobl : chcSymOk.res.obligs s := by
    simp only [Result.obligs, chcSymOk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5, true_and, and_true]
    exact accessValid_htParam l 112 hl (by decide) (by decide)
  have hst := symRun_reloc chcSymOk chcIndepOk hsubOk s hpc hobl
  set s2 := chcSymOk.res.st.toState s
    (chcSymOk.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 45) - 0x1000#64))
  have hregs2 : RegsPreserved [.x7, .x10, .x12] s s2 := SymState.regsPreserved chcPresOk s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil chcMemNilOk s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 48) := by
    simp only [s2, SymState.toState_pc, chcSymOk.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 45)) 12#64
  have hstRet := Steps.of_ret hcode 48 hretOk s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  have hrem : rv64_remu (BitVec.ofNat 64 q) (BitVec.ofNat 64 (htDigitRadix l)) =
      BitVec.ofNat 64 (q % htDigitRadix l) :=
    rv64_remu_ofNat q (htDigitRadix l) hq (htDigitRadix_pos l) (nHtx_bounds l hl).2.2.2.2.2
  refine ⟨t, Steps.of_eq (hst.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, chcSymOk.res, RegFile.get, E.eval],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; exact hregs2 .x11 (by decide),
    by dsimp only [t]; rw [MachineState.getReg_setPC]
       simp only [s2, SymState.toState_getReg, chcSymOk.res, RegFile.get, E.eval, BinOp.eval,
         Addr.eval, hx5, hx17, hTmem, hrem],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; exact hregs2 .x13 (by decide),
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

/-- 3-word unsigned comparison `(a4, a5, a6)` vs `(a1, a3, t3)` starting at word 26 (assuming `a6 ≥ t3`). -/
private theorem chc_cmp_tail {image : Image} {base : Word}
    (hsub26 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) chcBlkC26)
    (hsub27 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) chcBlkC27)
    (hsub28 : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) chcBlkC28)
    (hsub29 : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) chcBlkC29)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 26))
    (hge2 : (s.getReg .x28).toNat ≤ (s.getReg .x16).toNat) :
    let x := (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128
    let p := (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128
    ∃ (k : Nat) (t : MachineState),
      k ≤ 4 ∧ Steps image s k k t ∧
      t.pc = (if x < p then base + BitVec.ofNat 64 (4 * 30) else base + BitVec.ofNat 64 (4 * 40)) ∧
      RegsPreserved [] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  dsimp only
  have ha4 := (s.getReg .x14).isLt; have ha5 := (s.getReg .x15).isLt
  have ha1 := (s.getReg .x11).isLt; have ha3 := (s.getReg .x13).isLt
  -- Step 26: bne a6, t3, chc_ge
  have hst26 := symRun_reloc chcSymC26 chcIndepC26 hsub26 s hpc trivial
  set s1 := chcSymC26.res.st.toState s
    (chcSymC26.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have hreg1 : RegsPreserved [] s s1 := SymState.regsPreserved chcPresC26 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil chcMemNilC26 s _
  by_cases hhi_ne : s.getReg .x16 ≠ s.getReg .x28
  · have hhi_gt : (s.getReg .x28).toNat < (s.getReg .x16).toNat := by
      have : (s.getReg .x16).toNat ≠ (s.getReg .x28).toNat := fun h => hhi_ne (BitVec.eq_of_toNat_eq h)
      omega
    have hnotlt : ¬ ((s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 <
        (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128) := by omega
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 40) := by
      simp only [s1, SymState.toState_pc, chcSymC26.res, E.eval, BinOp.eval, CmpOp.eval,
        bne_iff_ne.mpr hhi_ne, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 56#64
    exact ⟨1, s1, by decide, hst26, by rw [if_neg hnotlt, hpc1], hreg1, hmem1⟩
  · push Not at hhi_ne
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 27) := by
      simp only [s1, SymState.toState_pc, chcSymC26.res, E.eval, BinOp.eval, CmpOp.eval,
        hhi_ne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 4#64
    -- Step 27: bltu a5, a3, chc_sub1
    have hst27 := symRun_reloc chcSymC27 chcIndepC27 hsub27 s1 hpc1 trivial
    set s2 := chcSymC27.res.st.toState s1
      (chcSymC27.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
    have hreg2 : RegsPreserved [] s s2 :=
      hreg1.trans (SymState.regsPreserved chcPresC27 s1 _) (fun _ h => h) (by simp)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil chcMemNilC27 s1 _ a).trans (hmem1 a)
    have hs1_15 : s1.getReg .x15 = s.getReg .x15 := hreg1 .x15 (by simp)
    have hs1_13 : s1.getReg .x13 = s.getReg .x13 := hreg1 .x13 (by simp)
    by_cases hmid_lt : (s.getReg .x15).toNat < (s.getReg .x13).toNat
    · have hlt : (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 <
          (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128 := by
        rw [hhi_ne]; omega
      have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 30) := by
        simp only [s2, SymState.toState_pc, chcSymC27.res, E.eval, BinOp.eval, CmpOp.eval,
          hs1_15, hs1_13, bv_ult_eq, hmid_lt, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 12#64
      exact ⟨2, s2, by decide, hst26.trans hst27, by rw [if_pos hlt, hpc2], hreg2, hmem2⟩
    · have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 28) := by
        simp only [s2, SymState.toState_pc, chcSymC27.res, E.eval, BinOp.eval, CmpOp.eval,
          hs1_15, hs1_13, bv_ult_eq, hmid_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 4#64
      -- Step 28: bne a5, a3, chc_ge
      have hst28 := symRun_reloc chcSymC28 chcIndepC28 hsub28 s2 hpc2 trivial
      set s3 := chcSymC28.res.st.toState s2
        (chcSymC28.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 28) - 0x1000#64))
      have hreg3 : RegsPreserved [] s s3 :=
        hreg2.trans (SymState.regsPreserved chcPresC28 s2 _) (fun _ h => h) (by simp)
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil chcMemNilC28 s2 _ a).trans (hmem2 a)
      have hs2_15 : s2.getReg .x15 = s.getReg .x15 := hreg2 .x15 (by simp)
      have hs2_13 : s2.getReg .x13 = s.getReg .x13 := hreg2 .x13 (by simp)
      by_cases hmid_ne : s.getReg .x15 ≠ s.getReg .x13
      · have hmid_gt : (s.getReg .x13).toNat < (s.getReg .x15).toNat := by
          have : (s.getReg .x15).toNat ≠ (s.getReg .x13).toNat := fun h => hmid_ne (BitVec.eq_of_toNat_eq h)
          omega
        have hnotlt : ¬ ((s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 <
            (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128) := by
          rw [hhi_ne]; omega
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 40) := by
          simp only [s3, SymState.toState_pc, chcSymC28.res, E.eval, BinOp.eval, CmpOp.eval,
            hs2_15, hs2_13, bne_iff_ne.mpr hmid_ne, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) 48#64
        exact ⟨3, s3, by decide, (hst26.trans hst27).trans hst28, by rw [if_neg hnotlt, hpc3], hreg3, hmem3⟩
      · push Not at hmid_ne
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 29) := by
          simp only [s3, SymState.toState_pc, chcSymC28.res, E.eval, BinOp.eval, CmpOp.eval,
            hs2_15, hs2_13, hmid_ne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) 4#64
        -- Step 29: bgeu a4, a1, chc_ge
        have hst29 := symRun_reloc chcSymC29 chcIndepC29 hsub29 s3 hpc3 trivial
        set s4 := chcSymC29.res.st.toState s3
          (chcSymC29.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
        have hreg4 : RegsPreserved [] s s4 :=
          hreg3.trans (SymState.regsPreserved chcPresC29 s3 _) (fun _ h => h) (by simp)
        have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
          (SymState.memEq_of_nil chcMemNilC29 s3 _ a).trans (hmem3 a)
        have hs3_14 : s3.getReg .x14 = s.getReg .x14 := hreg3 .x14 (by simp)
        have hs3_11 : s3.getReg .x11 = s.getReg .x11 := hreg3 .x11 (by simp)
        by_cases hlo_lt : (s.getReg .x14).toNat < (s.getReg .x11).toNat
        · have hlt : (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 <
              (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128 := by
            rw [hhi_ne, hmid_ne]; omega
          have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 30) := by
            simp only [s4, SymState.toState_pc, chcSymC29.res, E.eval, BinOp.eval, CmpOp.eval,
              hs3_14, hs3_11, bv_ult_eq, hlo_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) 4#64
          exact ⟨4, s4, by decide, ((hst26.trans hst27).trans hst28).trans hst29,
            by rw [if_pos hlt, hpc4], hreg4, hmem4⟩
        · have hnotlt : ¬ ((s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 <
              (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128) := by
            rw [hhi_ne, hmid_ne]; omega
          have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 40) := by
            simp only [s4, SymState.toState_pc, chcSymC29.res, E.eval, BinOp.eval, CmpOp.eval,
              hs3_14, hs3_11, bv_ult_eq, hlo_lt, decide_false, Bool.not_false, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) 44#64
          exact ⟨4, s4, by decide, ((hst26.trans hst27).trans hst28).trans hst29,
            by rw [if_neg hnotlt, hpc4], hreg4, hmem4⟩


/-- Words 16..24 (`9` steps, `21` cycles): compute exact 136-bit product `(a1, a3, t3) = qEst * N_HTX l`. -/
private theorem chc_mul136 {image : Image} {base : Word}
    (hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) chcBlk2)
    (l qEst : Nat) (hl : l < 4) (hqEst64 : qEst < 2 ^ 64) (hP136 : qEst * N_HTX l < 2 ^ 136)
    (s3 : MachineState) (hpc : s3.pc = base + BitVec.ofNat 64 (4 * 16))
    (hx5 : s3.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hx17 : s3.getReg .x17 = BitVec.ofNat 64 qEst)
    (hht : HtRankParamsAt s3) :
    ∃ s4 : MachineState,
      Steps image s3 9 21 s4 ∧
      s4.pc = base + BitVec.ofNat 64 (4 * 25) ∧
      (s4.getReg .x11).toNat + (s4.getReg .x13).toNat * 2 ^ 64 + (s4.getReg .x28).toNat * 2 ^ 128 = qEst * N_HTX l ∧
      s4.getReg .x30 = BitVec.ofNat 64 (N_HTX l) ∧
      s4.getReg .x31 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
      RegsPreserved [.x7, .x11, .x13, .x28, .x30, .x31] s3 s4 ∧
      (∀ a, s4.getMem a = s3.getMem a) := by
  have hN112 : N_HTX l < 2 ^ 112 := (nHtx_bounds l hl).1
  have hhtl := hht l hl
  have hmem_Nlo : s3.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 32#64) = BitVec.ofNat 64 (N_HTX l) := hhtl.1
  have hmem_Nhi : s3.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) := hhtl.2.1
  have hobl2 : chcSym2.res.obligs s3 := by
    simp only [Result.obligs, chcSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5, true_and, and_true]
    exact ⟨accessValid_htParam l 40 hl (by decide) (by decide),
           accessValid_htParam l 32 hl (by decide) (by decide)⟩
  have hst2 := symRun_reloc chcSym2 chcIndep2 hsub2 s3 hpc hobl2
  set s4 := chcSym2.res.st.toState s3
    (chcSym2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
  have hreg4 : RegsPreserved [.x7, .x11, .x13, .x28, .x30, .x31] s3 s4 :=
    SymState.regsPreserved chcPres2 s3 _
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil chcMemNil2 s3 _
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 25) := by
    simp only [s4, SymState.toState_pc, chcSym2.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 36#64
  have hNlo_eq : (BitVec.ofNat 64 (N_HTX l)).toNat = N_HTX l % 2 ^ 64 := BitVec.toNat_ofNat _ _
  have hNhi_eq : (BitVec.ofNat 64 (N_HTX l / 2 ^ 64)).toNat = N_HTX l / 2 ^ 64 :=
    bv_ofNat_toNat_of_lt (by omega)
  have hProd : (s4.getReg .x11).toNat + (s4.getReg .x13).toNat * 2 ^ 64 + (s4.getReg .x28).toNat * 2 ^ 128 =
      qEst * N_HTX l := by
    simp only [s4, SymState.toState_getReg, chcSym2.res, RegFile.get, E.eval, BinOp.eval,
      CmpOp.eval, Addr.eval, hx5, hx17, hmem_Nlo, hmem_Nhi]
    set wQ : Word := BitVec.ofNat 64 qEst
    set wL : Word := BitVec.ofNat 64 (N_HTX l)
    set wH : Word := BitVec.ofNat 64 (N_HTX l / 2 ^ 64)
    have hQ : wQ.toNat = qEst := bv_ofNat_toNat_of_lt hqEst64
    have hL : wL.toNat = N_HTX l % 2 ^ 64 := hNlo_eq
    have hH : wH.toNat = N_HTX l / 2 ^ 64 := hNhi_eq
    have h1 : (wQ * wL).toNat = (qEst * (N_HTX l % 2 ^ 64)) % 2 ^ 64 := by rw [BitVec.toNat_mul, hQ, hL]
    have h2 : (rv64_mulhu wQ wL).toNat = (qEst * (N_HTX l % 2 ^ 64)) / 2 ^ 64 := by rw [rv64_mulhu_toNat, hQ, hL]
    have h3 : (wQ * wH).toNat = (qEst * (N_HTX l / 2 ^ 64)) % 2 ^ 64 := by rw [BitVec.toNat_mul, hQ, hH]
    have h4 : (rv64_mulhu wQ wH).toNat = (qEst * (N_HTX l / 2 ^ 64)) / 2 ^ 64 := by rw [rv64_mulhu_toNat, hQ, hH]
    have hNsplit : N_HTX l = N_HTX l % 2 ^ 64 + (N_HTX l / 2 ^ 64) * 2 ^ 64 := by omega
    have hPsplit : qEst * N_HTX l = qEst * (N_HTX l % 2 ^ 64) + qEst * (N_HTX l / 2 ^ 64) * 2 ^ 64 := by
      conv_lhs => rw [hNsplit, Nat.mul_add, ← Nat.mul_assoc]
    have hadd := add128_eq (a0 := wQ * wH) (a1 := rv64_mulhu wQ wH) (b0 := rv64_mulhu wQ wL) (b1 := 0#64) (by
      have h0 : (0#64 : Word).toNat = 0 := bv0_toNat
      rw [h0, h2, h3, h4]
      have hbd : qEst * (N_HTX l % 2 ^ 64) / 2 ^ 64 + qEst * (N_HTX l / 2 ^ 64) < 2 ^ 72 := by omega
      have hdm : qEst * (N_HTX l / 2 ^ 64) % 2 ^ 64 + qEst * (N_HTX l / 2 ^ 64) / 2 ^ 64 * 2 ^ 64 =
          qEst * (N_HTX l / 2 ^ 64) := Nat.mod_add_div' _ _
      omega)
    have h0 : (0#64 : Word).toNat = 0 := bv0_toNat
    simp only [BitVec.add_zero] at hadd
    rw [h0, Nat.zero_mul, Nat.add_zero] at hadd
    have hdm1 : qEst * (N_HTX l % 2 ^ 64) % 2 ^ 64 + qEst * (N_HTX l % 2 ^ 64) / 2 ^ 64 * 2 ^ 64 =
        qEst * (N_HTX l % 2 ^ 64) := Nat.mod_add_div' _ _
    have hdm2 : qEst * (N_HTX l / 2 ^ 64) % 2 ^ 64 + qEst * (N_HTX l / 2 ^ 64) / 2 ^ 64 * 2 ^ 64 =
        qEst * (N_HTX l / 2 ^ 64) := Nat.mod_add_div' _ _
    change (wQ * wL).toNat + (wQ * wH + rv64_mulhu wQ wL).toNat * 2 ^ 64 +
          (rv64_mulhu wQ wH + (if BitVec.ult (wQ * wH + rv64_mulhu wQ wL) (rv64_mulhu wQ wL) then 1#64 else 0#64)).toNat * 2 ^ 128 = _
    calc (wQ * wL).toNat + (wQ * wH + rv64_mulhu wQ wL).toNat * 2 ^ 64 +
          (rv64_mulhu wQ wH + (if BitVec.ult (wQ * wH + rv64_mulhu wQ wL) (rv64_mulhu wQ wL) then 1#64 else 0#64)).toNat * 2 ^ 128
        = (wQ * wL).toNat + ((wQ * wH + rv64_mulhu wQ wL).toNat +
            (rv64_mulhu wQ wH + (if BitVec.ult (wQ * wH + rv64_mulhu wQ wL) (rv64_mulhu wQ wL) then 1#64 else 0#64)).toNat * 2 ^ 64) * 2 ^ 64 := by ring
      _ = (wQ * wL).toNat + ((wQ * wH).toNat + (rv64_mulhu wQ wH).toNat * 2 ^ 64 + (rv64_mulhu wQ wL).toNat) * 2 ^ 64 := by rw [hadd]
      _ = (qEst * (N_HTX l % 2 ^ 64) % 2 ^ 64 + qEst * (N_HTX l % 2 ^ 64) / 2 ^ 64 * 2 ^ 64) +
          (qEst * (N_HTX l / 2 ^ 64) % 2 ^ 64 + qEst * (N_HTX l / 2 ^ 64) / 2 ^ 64 * 2 ^ 64) * 2 ^ 64 := by rw [h1, h2, h3, h4]; ring
      _ = qEst * N_HTX l := by rw [hdm1, hdm2, ← hPsplit]
  exact ⟨s4, Steps.of_eq hst2 rfl rfl, hpc4, hProd,
    by simp only [s4, SymState.toState_getReg, chcSym2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx5, hmem_Nlo],
    by simp only [s4, SymState.toState_getReg, chcSym2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx5, hmem_Nhi],
    hreg4, hmem4⟩

/-- Full 3-word unsigned comparison `(a4, a5, a6)` vs `(a1, a3, t3)` starting at word 25. -/
private theorem chc_cmp_full {image : Image} {base : Word}
    (hsub25 : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) chcBlkC25)
    (hsub26 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) chcBlkC26)
    (hsub27 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) chcBlkC27)
    (hsub28 : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) chcBlkC28)
    (hsub29 : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) chcBlkC29)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 25)) :
    let x := (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128
    let p := (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128
    ∃ (k : Nat) (t : MachineState),
      1 ≤ k ∧ k ≤ 5 ∧ Steps image s k k t ∧
      t.pc = (if x < p then base + BitVec.ofNat 64 (4 * 30) else base + BitVec.ofNat 64 (4 * 40)) ∧
      RegsPreserved [] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  dsimp only
  have ha4 := (s.getReg .x14).isLt; have ha5 := (s.getReg .x15).isLt
  have hst25 := symRun_reloc chcSymC25 chcIndepC25 hsub25 s hpc trivial
  set s1 := chcSymC25.res.st.toState s
    (chcSymC25.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
  have hreg1 : RegsPreserved [] s s1 := SymState.regsPreserved chcPresC25 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil chcMemNilC25 s _
  by_cases hlt2 : (s.getReg .x16).toNat < (s.getReg .x28).toNat
  · have hlt : (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 <
        (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128 := by omega
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 30) := by
      simp only [s1, SymState.toState_pc, chcSymC25.res, E.eval, BinOp.eval, CmpOp.eval,
        bv_ult_eq, hlt2, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) 20#64
    exact ⟨1, s1, by decide, by decide, hst25, by rw [if_pos hlt, hpc1], hreg1, hmem1⟩
  · have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 26) := by
      simp only [s1, SymState.toState_pc, chcSymC25.res, E.eval, BinOp.eval, CmpOp.eval,
        bv_ult_eq, hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) 4#64
    obtain ⟨k, t, hk, hst, htpc, hrt, hmt⟩ :=
      chc_cmp_tail hsub26 hsub27 hsub28 hsub29 s1 hpc1
        (by rw [hreg1 .x28 (by simp), hreg1 .x16 (by simp)]; omega)
    have hrx : (s1.getReg .x14).toNat + (s1.getReg .x15).toNat * 2 ^ 64 + (s1.getReg .x16).toNat * 2 ^ 128 =
        (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 := by
      rw [hreg1 .x14 (by simp), hreg1 .x15 (by simp), hreg1 .x16 (by simp)]
    have hrp : (s1.getReg .x11).toNat + (s1.getReg .x13).toNat * 2 ^ 64 + (s1.getReg .x28).toNat * 2 ^ 128 =
        (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128 := by
      rw [hreg1 .x11 (by simp), hreg1 .x13 (by simp), hreg1 .x28 (by simp)]
    rw [hrx, hrp] at htpc
    exact ⟨1 + k, t, by omega, by omega, hst25.trans hst, htpc,
      hreg1.trans hrt (fun _ h => h) (by simp), fun a => (hmt a).trans (hmem1 a)⟩

/-- Words 0..15 (`16` steps, `19` cycles): load `HOUT[0..17)` and compute `qEst = (x / 2^72) / (N / 2^72)`. -/
private theorem chc_setup_qest {image : Image} {base : Word}
    (hcode : CodeAt image base checkHwotsCarryCode)
    (hsub0 : CodeAt image base chcBlk0)
    (hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) chcBlk1)
    (l : Nat) (hl : l < 4) (ans : BitVec 256) (s : MachineState)
    (hpc : s.pc = base) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l)
    (hht : HtRankParamsAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    let qEst := (hwX ans / 2 ^ 72) / (N_HTX l / 2 ^ 72)
    ∃ s3 : MachineState,
      Steps image s 16 19 s3 ∧
      s3.pc = (if WOTS_HIT_K * htDigitRadix l < qEst
        then base + BitVec.ofNat 64 (4 * 49) else base + BitVec.ofNat 64 (4 * 16)) ∧
      s3.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) ∧
      s3.getReg .x14 = ans.extractLsb' 0 64 ∧
      s3.getReg .x15 = ans.extractLsb' 64 64 ∧
      s3.getReg .x16 = (ans.extractLsb' 128 8).zeroExtend 64 ∧
      s3.getReg .x17 = BitVec.ofNat 64 qEst ∧
      s3.getReg .x29 = BitVec.ofNat 64 (WOTS_HIT_K * htDigitRadix l) ∧
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17, .x28, .x29] s s3 ∧
      (∀ a, s3.getMem a = s.getMem a) := by
  dsimp only
  have hlbu_code : checkHwotsCarryCode[8]? = some 0x01034803#32 := rfl
  obtain ⟨_, hTpos, hTlt64, _, hkh25, _⟩ := nHtx_bounds l hl
  have hhtl := hht l hl
  have hmem_Ntop := hhtl.2.2.1
  have hmem_KHT := hhtl.2.2.2.1
  have hshl7 : BitVec.ofNat 64 l <<< ((7#64 : Word).toNat % 64) + 0x2c00#64 =
      ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    rw [show (7#64 : Word).toNat % 64 = 7 from rfl, bv_ofNat_shl, show l * 2 ^ 7 = 128 * l by omega,
        BitVec.add_comm]; rfl
  have hobl0 : chcSym0.res.obligs s := by simp [Result.obligs, chcSym0.res, Oblig.all]
  have hst0 := symRun_reloc chcSym0 chcIndep0 hsub0 s hpc hobl0
  set s1 := chcSym0.res.st.toState s (chcSym0.res.pc.eval s + (base - 0x1000#64))
  have hreg1 : RegsPreserved [.x5, .x6, .x14, .x15] s s1 := SymState.regsPreserved chcPres0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil chcMemNil0 s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 8) := by
    simp only [s1, SymState.toState_pc, chcSym0.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc0 base 32#64
  have hs1_x5 : s1.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    simp only [s1, SymState.toState_getReg, chcSym0.res, RegFile.get, E.eval, BinOp.eval, ha0]
    exact hshl7
  have hs1_x6 : s1.getReg .x6 = ADDR_HOUT := by
    simp [s1, chcSym0.res, RegFile.get, E.eval, BinOp.eval, ADDR_HOUT]
  have hs1_x14 : s1.getReg .x14 = ans.extractLsb' 0 64 := by
    simp only [s1, SymState.toState_getReg, chcSym0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; exact hm0
  have hs1_x15 : s1.getReg .x15 = ans.extractLsb' 64 64 := by
    simp only [s1, SymState.toState_getReg, chcSym0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; exact hm1
  have hf_lbu : fetch image s1 = some (.base (.LBU .x16 .x6 16#12)) := by
    rw [CodeAt.fetch_at hcode 8 _ hlbu_code s1 hs1_pc, decode_lbu_x16_x6_16]
  have haddr_lbu : s1.getReg .x6 + signExtend12 16#12 = ADDR_HOUT + 16#64 := by rw [hs1_x6]; rfl
  have hst_lbu := Steps.of_lbu hf_lbu (by rw [haddr_lbu]; decide)
  set s2 := (s1.setReg .x16 ((s1.getByte (s1.getReg .x6 + signExtend12 16#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have hreg2 : RegsPreserved [.x5, .x6, .x14, .x15, .x16] s s2 :=
    hreg1.trans ((setReg_regsPreserved (clob := [.x16]) (by decide) s1 _).trans
      (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (by decide) (by decide)
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem1 a
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 9) := by
    change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_x5 : s2.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_x5]
  have hs2_x14 : s2.getReg .x14 = ans.extractLsb' 0 64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_x14]
  have hs2_x15 : s2.getReg .x15 = ans.extractLsb' 64 64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_x15]
  have hs2_x16 : s2.getReg .x16 = (ans.extractLsb' 128 8).zeroExtend 64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_lbu]
    have hm2_s1 : s1.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 := by rw [hmem1]; exact hm2
    rw [getByte_hout16 s1 ans hm2_s1]
  have hobl1 : chcSym1.res.obligs s2 := by
    simp only [Result.obligs, chcSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs2_x5, true_and, and_true]
    exact ⟨accessValid_htParam l 56 hl (by decide) (by decide),
           accessValid_htParam l 48 hl (by decide) (by decide)⟩
  have hst1 := symRun_reloc chcSym1 chcIndep1 hsub1 s2 hs2_pc hobl1
  set s3 := chcSym1.res.st.toState s2
    (chcSym1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
  have hreg3 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17, .x28, .x29] s s3 :=
    hreg2.trans (SymState.regsPreserved chcPres1 s2 _) (by decide) (by decide)
  have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil chcMemNil1 s2 _ a).trans (hmem2 a)
  have hxtop64 : hwX ans / 2 ^ 72 < 2 ^ 64 := by have := hwX_lt ans; omega
  have hqEst64 : (hwX ans / 2 ^ 72) / (N_HTX l / 2 ^ 72) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxtop64
  have hkh64 : WOTS_HIT_K * htDigitRadix l < 2 ^ 64 := lt_trans hkh25 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
  have hdiv_qEst : rv64_divu (BitVec.ofNat 64 (hwX ans / 2 ^ 72)) (BitVec.ofNat 64 (N_HTX l / 2 ^ 72)) =
      BitVec.ofNat 64 ((hwX ans / 2 ^ 72) / (N_HTX l / 2 ^ 72)) :=
    rv64_divu_ofNat _ _ hxtop64 hTpos hTlt64
  have hs2_mNtop : s2.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 48#64) =
      BitVec.ofNat 64 (N_HTX l / 2 ^ 72) := by rw [hmem2]; exact hmem_Ntop
  have hs2_mKHT : s2.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 56#64) =
      BitVec.ofNat 64 (WOTS_HIT_K * htDigitRadix l) := by rw [hmem2]; exact hmem_KHT
  have hult_kh : BitVec.ult (BitVec.ofNat 64 (WOTS_HIT_K * htDigitRadix l))
      (BitVec.ofNat 64 ((hwX ans / 2 ^ 72) / (N_HTX l / 2 ^ 72))) =
      decide (WOTS_HIT_K * htDigitRadix l < (hwX ans / 2 ^ 72) / (N_HTX l / 2 ^ 72)) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt hkh64, bv_ofNat_toNat_of_lt hqEst64]
  have hs3_pc : s3.pc = (if WOTS_HIT_K * htDigitRadix l < (hwX ans / 2 ^ 72) / (N_HTX l / 2 ^ 72)
      then base + BitVec.ofNat 64 (4 * 49) else base + BitVec.ofNat 64 (4 * 16)) := by
    by_cases h : WOTS_HIT_K * htDigitRadix l < (hwX ans / 2 ^ 72) / (N_HTX l / 2 ^ 72)
    · simp only [s3, SymState.toState_pc, chcSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hs2_x5, hs2_x15, hs2_x16, hs2_mNtop, hs2_mKHT, hwots_top64_word, hdiv_qEst, hult_kh,
        h, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 160#64
    · simp only [s3, SymState.toState_pc, chcSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hs2_x5, hs2_x15, hs2_x16, hs2_mNtop, hs2_mKHT, hwots_top64_word, hdiv_qEst, hult_kh,
        h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 28#64
  refine ⟨s3, Steps.of_eq ((hst0.trans hst_lbu).trans hst1)
      rfl rfl,
    hs3_pc,
    (SymState.regsPreserved chcPres1 s2 _ .x5 (by decide)).trans hs2_x5,
    (SymState.regsPreserved chcPres1 s2 _ .x14 (by decide)).trans hs2_x14,
    (SymState.regsPreserved chcPres1 s2 _ .x15 (by decide)).trans hs2_x15,
    (SymState.regsPreserved chcPres1 s2 _ .x16 (by decide)).trans hs2_x16,
    by simp only [s3, SymState.toState_getReg, chcSym1.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, hs2_x5, hs2_x15, hs2_x16, hs2_mNtop, hwots_top64_word, hdiv_qEst],
    by simp only [s3, SymState.toState_getReg, chcSym1.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, hs2_x5, hs2_mKHT],
    hreg3, hmem3⟩

/-- Words 30..39 (`10` steps, `10` cycles): `chc_sub1` adjusts `a7 := q` and computes `rank = x - P + N`. -/
private theorem chc_sub1_step {image : Image} {base : Word}
    (hsubSub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) chcBlkSub1)
    (l x qEst : Nat) (hl : l < 4) (hqEst_eq : qEst = x / N_HTX l + 1) (hqEst64 : qEst < 2 ^ 64)
    (s5 : MachineState) (hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 30))
    (hx17 : s5.getReg .x17 = BitVec.ofNat 64 qEst)
    (hx30 : s5.getReg .x30 = BitVec.ofNat 64 (N_HTX l))
    (hx31 : s5.getReg .x31 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64))
    (hx : (s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 + (s5.getReg .x16).toNat * 2 ^ 128 = x)
    (hP : (s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + (s5.getReg .x28).toNat * 2 ^ 128 = qEst * N_HTX l) :
    ∃ s6 : MachineState,
      Steps image s5 10 10 s6 ∧
      s6.pc = base + BitVec.ofNat 64 (4 * 45) ∧
      s6.getReg .x17 = BitVec.ofNat 64 (x / N_HTX l) ∧
      s6.getReg .x11 = BitVec.ofNat 64 (x % N_HTX l % 2 ^ 64) ∧
      s6.getReg .x13 = BitVec.ofNat 64 (x % N_HTX l / 2 ^ 64) ∧
      RegsPreserved [.x7, .x11, .x13, .x17] s5 s6 ∧
      (∀ a, s6.getMem a = s5.getMem a) := by
  have hNpos : 0 < N_HTX l := nHtx_pos l
  have hN112 : N_HTX l < 2 ^ 112 := (nHtx_bounds l hl).1
  have hst := symRun_reloc chcSymSub1 chcIndepSub1 hsubSub1 s5 hpc5 trivial
  set s6 := chcSymSub1.res.st.toState s5
    (chcSymSub1.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
  have hreg6 : RegsPreserved [.x7, .x11, .x13, .x17] s5 s6 := SymState.regsPreserved chcPresSub1 s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil chcMemNilSub1 s5 _
  have hpc6 : s6.pc = base + BitVec.ofNat 64 (4 * 45) := by
    simp only [s6, SymState.toState_pc, chcSymSub1.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 60#64
  have hs6_x17 : s6.getReg .x17 = BitVec.ofNat 64 (x / N_HTX l) := by
    simp only [s6, SymState.toState_getReg, chcSymSub1.res, RegFile.get, E.eval, BinOp.eval, hx17, hqEst_eq]
    exact bv_ofNat_add_neg1 (by omega)
  have hrem_lt : x % N_HTX l < 2 ^ 128 :=
    lt_trans (lt_trans (Nat.mod_lt x hNpos) hN112) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
  have hNlo_eq : (BitVec.ofNat 64 (N_HTX l)).toNat = N_HTX l % 2 ^ 64 := BitVec.toNat_ofNat _ _
  have hNhi_eq : (BitVec.ofNat 64 (N_HTX l / 2 ^ 64)).toNat = N_HTX l / 2 ^ 64 :=
    bv_ofNat_toNat_of_lt (by omega)
  have hmod128 : ((s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 +
      ((s5.getReg .x30).toNat + (s5.getReg .x31).toNat * 2 ^ 64)) % 2 ^ 128 =
      ((s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + x % N_HTX l) % 2 ^ 128 := by
    have h3 : (s5.getReg .x30).toNat + (s5.getReg .x31).toNat * 2 ^ 64 = N_HTX l := by
      rw [hx30, hx31, hNlo_eq, hNhi_eq]; omega
    have h4 : x + N_HTX l = qEst * N_HTX l + x % N_HTX l := by
      rw [hqEst_eq, Nat.add_mul, Nat.one_mul]; have hd := Nat.div_add_mod x (N_HTX l)
      rw [Nat.mul_comm] at hd; conv_lhs => rw [← hd]
      exact Nat.add_right_comm _ _ _
    have h5 : (x + N_HTX l) % 2 ^ 128 =
        ((s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 + N_HTX l) % 2 ^ 128 := by
      rw [← hx]
      have : (s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 + (s5.getReg .x16).toNat * 2 ^ 128 + N_HTX l =
          ((s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 + N_HTX l) + (s5.getReg .x16).toNat * 2 ^ 128 :=
        Nat.add_right_comm _ _ _
      rw [this, Nat.add_mul_mod_self_right]
    have h6 : (qEst * N_HTX l + x % N_HTX l) % 2 ^ 128 =
        ((s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + x % N_HTX l) % 2 ^ 128 := by
      rw [← hP]
      have : (s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + (s5.getReg .x28).toNat * 2 ^ 128 + x % N_HTX l =
          ((s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + x % N_HTX l) + (s5.getReg .x28).toNat * 2 ^ 128 :=
        Nat.add_right_comm _ _ _
      rw [this, Nat.add_mul_mod_self_right]
    rw [h3]; exact h5.symm.trans ((congrArg (· % 2 ^ 128) h4).trans h6)
  have hs6_rank : (s6.getReg .x11).toNat + (s6.getReg .x13).toNat * 2 ^ 64 = x % N_HTX l := by
    have hsub := sub128_add128_eq (a0 := s5.getReg .x14) (a1 := s5.getReg .x15)
      (p0 := s5.getReg .x11) (p1 := s5.getReg .x13)
      (n0 := s5.getReg .x30) (n1 := s5.getReg .x31) (x % N_HTX l) hrem_lt hmod128
    simp only [s6, SymState.toState_getReg, chcSymSub1.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
    exact hsub
  have hlo : s6.getReg .x11 = BitVec.ofNat 64 (x % N_HTX l % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (pow_pos (by decide : 0 < 2) 64)), ← hs6_rank,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (s6.getReg .x11).isLt]
  have hhi : s6.getReg .x13 = BitVec.ofNat 64 (x % N_HTX l / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    have hlt64 : x % N_HTX l / 2 ^ 64 < 2 ^ 64 := by
      rw [← hs6_rank, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) 64),
          Nat.div_eq_of_lt (s6.getReg .x11).isLt, Nat.zero_add]
      exact (s6.getReg .x13).isLt
    rw [bv_ofNat_toNat_of_lt hlt64, ← hs6_rank, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) 64),
        Nat.div_eq_of_lt (s6.getReg .x11).isLt, Nat.zero_add]
  exact ⟨s6, Steps.of_eq hst rfl rfl,
    hpc6, hs6_x17, hlo, hhi, hreg6, hmem6⟩

/-- Words 40..44: `chc_ge` checks `a7 < KH_T` (1 cyc -> fail at 49, or 5 cyc -> `rank = x - P` at 45). -/
private theorem chc_ge_step {image : Image} {base : Word}
    (hsubGe0 : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) chcBlkGe0)
    (hsubGe1 : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) chcBlkGe1)
    (l x qEst : Nat) (hl : l < 4) (hqEst_eq : qEst = x / N_HTX l) (hqEst64 : qEst < 2 ^ 64)
    (s5 : MachineState) (hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 40))
    (hx17 : s5.getReg .x17 = BitVec.ofNat 64 qEst)
    (hx29 : s5.getReg .x29 = BitVec.ofNat 64 (WOTS_HIT_K * htDigitRadix l))
    (hx : (s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 + (s5.getReg .x16).toNat * 2 ^ 128 = x)
    (hP : (s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + (s5.getReg .x28).toNat * 2 ^ 128 = qEst * N_HTX l) :
    ∃ s7 : MachineState,
      Steps image s5 (if qEst < WOTS_HIT_K * htDigitRadix l then 5 else 1)
        (if qEst < WOTS_HIT_K * htDigitRadix l then 5 else 1) s7 ∧
      s7.pc = (if qEst < WOTS_HIT_K * htDigitRadix l
        then base + BitVec.ofNat 64 (4 * 45) else base + BitVec.ofNat 64 (4 * 49)) ∧
      (qEst < WOTS_HIT_K * htDigitRadix l →
        s7.getReg .x11 = BitVec.ofNat 64 (x % N_HTX l % 2 ^ 64) ∧
        s7.getReg .x13 = BitVec.ofNat 64 (x % N_HTX l / 2 ^ 64)) ∧
      RegsPreserved [.x7, .x11, .x13] s5 s7 ∧
      (∀ a, s7.getMem a = s5.getMem a) := by
  have hNpos : 0 < N_HTX l := nHtx_pos l
  obtain ⟨hN112, _, _, _, hkh25, _⟩ := nHtx_bounds l hl
  have hkh64 : WOTS_HIT_K * htDigitRadix l < 2 ^ 64 := lt_trans hkh25 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
  have hstGe0 := symRun_reloc chcSymGe0 chcIndepGe0 hsubGe0 s5 hpc5 trivial
  set s6 := chcSymGe0.res.st.toState s5
    (chcSymGe0.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 40) - 0x1000#64))
  have hreg6 : RegsPreserved [] s5 s6 := SymState.regsPreserved chcPresGe0 s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil chcMemNilGe0 s5 _
  have hult_ge : BitVec.ult (BitVec.ofNat 64 qEst) (BitVec.ofNat 64 (WOTS_HIT_K * htDigitRadix l)) =
      decide (qEst < WOTS_HIT_K * htDigitRadix l) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt hqEst64, bv_ofNat_toNat_of_lt hkh64]
  by_cases hqlt : qEst < WOTS_HIT_K * htDigitRadix l
  · have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 41) := by
      simp only [s6, SymState.toState_pc, chcSymGe0.res, E.eval, BinOp.eval, CmpOp.eval,
        hx17, hx29, hult_ge, hqlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 40)) 4#64
    have hstGe1 := symRun_reloc chcSymGe1 chcIndepGe1 hsubGe1 s6 hs6_pc trivial
    set s7 := chcSymGe1.res.st.toState s6
      (chcSymGe1.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 41) - 0x1000#64))
    have hreg7 : RegsPreserved [.x7, .x11, .x13] s5 s7 :=
      hreg6.trans (SymState.regsPreserved chcPresGe1 s6 _) (by simp) (fun _ h => h)
    have hmem7 : ∀ a, s7.getMem a = s5.getMem a := fun a =>
      (SymState.memEq_of_nil chcMemNilGe1 s6 _ a).trans (hmem6 a)
    have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 45) := by
      simp only [s7, SymState.toState_pc, chcSymGe1.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 41)) 16#64
    have hrem_lt : x % N_HTX l < 2 ^ 128 :=
      lt_trans (lt_trans (Nat.mod_lt x hNpos) hN112) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
    have h1 : (s6.getReg .x14).toNat + (s6.getReg .x15).toNat * 2 ^ 64 + (s6.getReg .x16).toNat * 2 ^ 128 = x := by
      rw [hreg6 .x14 (by simp), hreg6 .x15 (by simp), hreg6 .x16 (by simp)]; exact hx
    have h2 : (s6.getReg .x11).toNat + (s6.getReg .x13).toNat * 2 ^ 64 + (s6.getReg .x28).toNat * 2 ^ 128 = qEst * N_HTX l := by
      rw [hreg6 .x11 (by simp), hreg6 .x13 (by simp), hreg6 .x28 (by simp)]; exact hP
    have hmod_ge : ((s6.getReg .x14).toNat + (s6.getReg .x15).toNat * 2 ^ 64) % 2 ^ 128 =
        ((s6.getReg .x11).toNat + (s6.getReg .x13).toNat * 2 ^ 64 + x % N_HTX l) % 2 ^ 128 := by
      have hA : x % 2 ^ 128 = ((s6.getReg .x14).toNat + (s6.getReg .x15).toNat * 2 ^ 64) % 2 ^ 128 := by
        rw [← h1, Nat.add_mul_mod_self_right]
      have hB : (qEst * N_HTX l + x % N_HTX l) % 2 ^ 128 =
          ((s6.getReg .x11).toNat + (s6.getReg .x13).toNat * 2 ^ 64 + x % N_HTX l) % 2 ^ 128 := by
        rw [← h2]
        have : (s6.getReg .x11).toNat + (s6.getReg .x13).toNat * 2 ^ 64 + (s6.getReg .x28).toNat * 2 ^ 128 + x % N_HTX l =
            ((s6.getReg .x11).toNat + (s6.getReg .x13).toNat * 2 ^ 64 + x % N_HTX l) + (s6.getReg .x28).toNat * 2 ^ 128 :=
          Nat.add_right_comm _ _ _
        rw [this, Nat.add_mul_mod_self_right]
      have hx_eq : x = qEst * N_HTX l + x % N_HTX l := by
        rw [hqEst_eq]; have hdm := Nat.div_add_mod x (N_HTX l); rw [Nat.mul_comm] at hdm; exact hdm.symm
      exact hA.symm.trans ((congrArg (· % 2 ^ 128) hx_eq).trans hB)
    have hs7_rank : (s7.getReg .x11).toNat + (s7.getReg .x13).toNat * 2 ^ 64 = x % N_HTX l := by
      simp only [s7, SymState.toState_getReg, chcSymGe1.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
      exact sub128_mod_eq (x % N_HTX l) hrem_lt hmod_ge
    have hlo : s7.getReg .x11 = BitVec.ofNat 64 (x % N_HTX l % 2 ^ 64) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (pow_pos (by decide : 0 < 2) 64)), ← hs7_rank,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (s7.getReg .x11).isLt]
    have hhi : s7.getReg .x13 = BitVec.ofNat 64 (x % N_HTX l / 2 ^ 64) := by
      apply BitVec.eq_of_toNat_eq
      have hlt64 : x % N_HTX l / 2 ^ 64 < 2 ^ 64 := by
        rw [← hs7_rank, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) 64),
            Nat.div_eq_of_lt (s7.getReg .x11).isLt, Nat.zero_add]
        exact (s7.getReg .x13).isLt
      rw [bv_ofNat_toNat_of_lt hlt64, ← hs7_rank, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) 64),
          Nat.div_eq_of_lt (s7.getReg .x11).isLt, Nat.zero_add]
    refine ⟨s7, Steps.of_eq (hstGe0.trans hstGe1) (by rw [if_pos hqlt]; rfl)
        (by rw [if_pos hqlt]; rfl),
      by rw [if_pos hqlt, hs7_pc], fun _ => ⟨hlo, hhi⟩, hreg7, hmem7⟩
  · have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 49) := by
      simp only [s6, SymState.toState_pc, chcSymGe0.res, E.eval, BinOp.eval, CmpOp.eval,
        hx17, hx29, hult_ge, hqlt, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 40)) 36#64
    refine ⟨s6, Steps.of_eq hstGe0 (by rw [if_neg hqlt]; rfl) (by rw [if_neg hqlt]; rfl),
      by rw [if_neg hqlt, hs6_pc], fun h => absurd h hqlt,
      hreg6.mono (by simp), hmem6⟩

/-- Verified relocatable RV64IM specification for `check_hwots_carry` (`51` words, zero memory writes,
    tight cycle bounds: `≤ 62` cycles on accept, `≤ 48` cycles on reject):
    matches `Carry1.decodePairC l ans` bit-for-bit.
    Returns `a0 = 1/0`, and on accept `a1 = rank % 2^64`, `a2 = carry`, `a3 = rank / 2^64`
    with `rank = hwX ans % N_HTX l < N_HTX l` and `carry = (hwX ans / N_HTX l) % htDigitRadix l < htDigitRadix l`. -/
theorem checkHwotsCarry_spec {image : Image} {base : Word}
    (hcode : CodeAt image base checkHwotsCarryCode)
    (l : Nat) (hl : l < 4) (ans : BitVec 256) (s : MachineState)
    (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l)
    (hht : HtRankParamsAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ (if hwotsCarryOk l ans then 44 else 33) ∧
      c ≤ (if hwotsCarryOk l ans then 62 else 48) ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if hwotsCarryOk l ans then 1#64 else 0#64) ∧
      (hwotsCarryOk l ans →
        let rank := hwX ans % N_HTX l
        let carry := (hwX ans / N_HTX l) % htDigitRadix l
        t.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 carry ∧
        t.getReg .x13 = BitVec.ofNat 64 (rank / 2 ^ 64)) ∧
      RegsPreserved checkHwotsCarryClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hretOk   : checkHwotsCarryCode[48]? = some 0x00008067#32 := rfl
  have hretFail : checkHwotsCarryCode[50]? = some 0x00008067#32 := rfl
  have hsub0    : CodeAt image base chcBlk0 := by simpa [chcBlk0] using CodeAt.sub hcode 0 8 (by decide)
  have hsub1    : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) chcBlk1 := CodeAt.sub hcode 9 7 (by decide)
  have hsub2    : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) chcBlk2 := CodeAt.sub hcode 16 9 (by decide)
  have hsub25   : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) chcBlkC25 := CodeAt.sub hcode 25 1 (by decide)
  have hsub26   : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) chcBlkC26 := CodeAt.sub hcode 26 1 (by decide)
  have hsub27   : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) chcBlkC27 := CodeAt.sub hcode 27 1 (by decide)
  have hsub28   : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) chcBlkC28 := CodeAt.sub hcode 28 1 (by decide)
  have hsub29   : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) chcBlkC29 := CodeAt.sub hcode 29 1 (by decide)
  have hsubSub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) chcBlkSub1 := CodeAt.sub hcode 30 10 (by decide)
  have hsubGe0  : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) chcBlkGe0 := CodeAt.sub hcode 40 1 (by decide)
  have hsubGe1  : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) chcBlkGe1 := CodeAt.sub hcode 41 4 (by decide)
  have hsubOk   : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) chcBlkOk := CodeAt.sub hcode 45 3 (by decide)
  have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) chcBlkFail := CodeAt.sub hcode 49 1 (by decide)
  set x := hwX ans
  set qEst := (x / 2 ^ 72) / (N_HTX l / 2 ^ 72)
  have hx136 : x < 2 ^ 136 := hwX_lt ans
  have hNpos : 0 < N_HTX l := nHtx_pos l
  have hqEst64 : qEst < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hqProps := q_est_props (x := x) hl hx136
  -- 1. Words 0..15
  obtain ⟨s3, hst01, hs3_pc, hs3_x5, hs3_x14, hs3_x15, hs3_x16, hs3_x17, hs3_x29, hreg3, hmem3⟩ :=
    chc_setup_qest hcode hsub0 hsub1 l hl ans s hpc ha0 hht hm0 hm1 hm2
  by_cases hgt : WOTS_HIT_K * htDigitRadix l < qEst
  · have hnotOk : ¬ hwotsCarryOk l ans := fun hok => by have := hqProps.2.1 hok; omega
    rw [if_pos hgt] at hs3_pc
    obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := chc_fail_finish hcode hsubFail hretFail s3 hs3_pc
    exact ⟨18, 21, t, by simp [hnotOk], by simp [hnotOk], hst01.trans hstF,
      htpc.trans (congrArg (· &&& ~~~1#64) (hreg3 .x1 (by decide))),
      by simp [htx10, hnotOk], fun h => absurd h hnotOk,
      hreg3.trans hrf (by decide) (by decide), fun a => (hmf a).trans (hmem3 a)⟩
  · have hqEst_le : qEst ≤ WOTS_HIT_K * htDigitRadix l := by omega
    obtain ⟨hqCase, hP136⟩ := hqProps.2.2 hqEst_le
    change qEst = x / N_HTX l ∨ qEst = x / N_HTX l + 1 at hqCase
    change qEst * N_HTX l < 2 ^ 136 at hP136
    rw [if_neg hgt] at hs3_pc
    -- 2. Words 16..24 (mul136) + words 25..29 (cmp)
    have hht3 : HtRankParamsAt s3 := by intro l' hl'; have := hht l' hl'; simpa [hmem3] using this
    obtain ⟨s4, hst2, hpc4, hProd, hs4_x30, hs4_x31, hreg2', hmem2'⟩ :=
      chc_mul136 hsub2 l qEst hl hqEst64 hP136 s3 hs3_pc hs3_x5 hs3_x17 hht3
    have hreg4 : RegsPreserved checkHwotsCarryClob s s4 := hreg3.trans hreg2' (by decide) (by decide)
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => (hmem2' a).trans (hmem3 a)
    have hx_s4 : (s4.getReg .x14).toNat + (s4.getReg .x15).toNat * 2 ^ 64 + (s4.getReg .x16).toNat * 2 ^ 128 = x := by
      rw [(hreg2' .x14 (by decide)).trans hs3_x14, (hreg2' .x15 (by decide)).trans hs3_x15,
          (hreg2' .x16 (by decide)).trans hs3_x16, bv_zeroExtend8_toNat]
      exact (hwX_decomp ans).symm
    obtain ⟨kc, s5, _, hkc, hstc, hpc5, hrc, hmc⟩ :=
      chc_cmp_full hsub25 hsub26 hsub27 hsub28 hsub29 s4 hpc4
    rw [hx_s4, hProd] at hpc5
    have hreg5 : RegsPreserved checkHwotsCarryClob s s5 := hreg4.trans hrc (fun _ h => h) (by simp)
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => (hmc a).trans (hmem4 a)
    have hs5_x5 : s5.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) :=
      (hrc .x5 (by simp)).trans ((hreg2' .x5 (by decide)).trans hs3_x5)
    have hs5_x17 : s5.getReg .x17 = BitVec.ofNat 64 qEst :=
      (hrc .x17 (by simp)).trans ((hreg2' .x17 (by decide)).trans hs3_x17)
    have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 (WOTS_HIT_K * htDigitRadix l) :=
      (hrc .x29 (by simp)).trans ((hreg2' .x29 (by decide)).trans hs3_x29)
    have hs5_x30 : s5.getReg .x30 = BitVec.ofNat 64 (N_HTX l) := (hrc .x30 (by simp)).trans hs4_x30
    have hs5_x31 : s5.getReg .x31 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) := (hrc .x31 (by simp)).trans hs4_x31
    have hx_s5 : (s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 + (s5.getReg .x16).toNat * 2 ^ 128 = x := by
      rw [hrc .x14 (by simp), hrc .x15 (by simp), hrc .x16 (by simp)]; exact hx_s4
    have hP_s5 : (s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + (s5.getReg .x28).toNat * 2 ^ 128 = qEst * N_HTX l := by
      rw [hrc .x11 (by simp), hrc .x13 (by simp), hrc .x28 (by simp)]; exact hProd
    by_cases hxltP : x < qEst * N_HTX l
    · -- 3a. chc_sub1: qEst = q + 1 -> ACCEPT
      have hqEst_eq : qEst = x / N_HTX l + 1 := by
        rcases hqCase with h0 | h1
        · exfalso; rw [h0] at hxltP; exact not_lt.mpr (Nat.div_mul_le_self x (N_HTX l)) hxltP
        · exact h1
      have hok : hwotsCarryOk l ans := by
        unfold hwotsCarryOk
        have hd := Nat.div_add_mod x (N_HTX l); have hm := Nat.mod_lt x hNpos
        have hle1 : (x / N_HTX l + 1) * N_HTX l ≤ WOTS_HIT_K * htDigitRadix l * N_HTX l :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_comm] at hd; rw [Nat.add_mul, Nat.one_mul] at hle1
        have hlt := Nat.add_lt_add_left hm (x / N_HTX l * N_HTX l); rw [hd] at hlt
        exact lt_of_lt_of_le hlt hle1
      rw [if_pos hxltP] at hpc5
      obtain ⟨s6, hstSub1, hs6_pc, hs6_x17, hs6_x11, hs6_x13, hreg6', hmem6'⟩ :=
        chc_sub1_step hsubSub1 l x qEst hl hqEst_eq hqEst64 s5 hpc5 hs5_x17 hs5_x30 hs5_x31 hx_s5 hP_s5
      have hreg6 : RegsPreserved checkHwotsCarryClob s s6 := hreg5.trans hreg6' (fun _ h => h) (by decide)
      have hmem6 : ∀ a, s6.getMem a = s.getMem a := fun a => (hmem6' a).trans (hmem5 a)
      have hht6 : HtRankParamsAt s6 := by intro l' hl'; have := hht l' hl'; simpa [hmem6] using this
      obtain ⟨t, hstOk, htpc, htx10, htx11, htx12, htx13, hrok, hmok⟩ :=
        chc_ok_finish hcode hsubOk hretOk l (x / N_HTX l) hl (Nat.lt_of_le_of_lt (by omega : x / N_HTX l ≤ qEst) hqEst64) s6 hs6_pc
          ((hreg6' .x5 (by decide)).trans hs5_x5) hs6_x17 hht6
      exact ⟨16 + 9 + kc + 10 + 4, 19 + 21 + kc + 10 + 7, t,
        by rw [if_pos hok]; omega, by rw [if_pos hok]; omega,
        (((hst01.trans hst2).trans hstc).trans hstSub1).trans hstOk,
        htpc.trans (congrArg (· &&& ~~~1#64) (hreg6 .x1 (by decide))),
        by simp [htx10, hok],
        fun _ => ⟨htx11.trans hs6_x11, htx12, htx13.trans hs6_x13⟩,
        hreg6.trans hrok (fun _ h => h) (by decide),
        fun a => (hmok a).trans (hmem6 a)⟩
    · -- 3b. chc_ge: qEst = q
      have hqEst_eq : qEst = x / N_HTX l := by
        rcases hqCase with h0 | h1
        · exact h0
        · exfalso; rw [h1, Nat.add_mul, Nat.one_mul] at hxltP
          have hd := Nat.div_add_mod x (N_HTX l); have hm := Nat.mod_lt x hNpos
          rw [Nat.mul_comm] at hd; have hlt := Nat.add_lt_add_left hm (x / N_HTX l * N_HTX l); rw [hd] at hlt; exact hxltP hlt
      rw [if_neg hxltP] at hpc5
      obtain ⟨s7, hstGe, hs7_pc, hs7_rank, hreg7', hmem7'⟩ :=
        chc_ge_step hsubGe0 hsubGe1 l x qEst hl hqEst_eq hqEst64 s5 hpc5 hs5_x17 hs5_x29 hx_s5 hP_s5
      have hreg7 : RegsPreserved checkHwotsCarryClob s s7 := hreg5.trans hreg7' (fun _ h => h) (by decide)
      have hmem7 : ∀ a, s7.getMem a = s.getMem a := fun a => (hmem7' a).trans (hmem5 a)
      by_cases hqlt : qEst < WOTS_HIT_K * htDigitRadix l
      · have hok : hwotsCarryOk l ans := by
          unfold hwotsCarryOk
          have hd := Nat.div_add_mod x (N_HTX l); have hm := Nat.mod_lt x hNpos
          have hle1 : (x / N_HTX l + 1) * N_HTX l ≤ WOTS_HIT_K * htDigitRadix l * N_HTX l :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.mul_comm] at hd; rw [Nat.add_mul, Nat.one_mul] at hle1
          have hlt := Nat.add_lt_add_left hm (x / N_HTX l * N_HTX l); rw [hd] at hlt
          exact lt_of_lt_of_le hlt hle1
        rw [if_pos hqlt] at hstGe hs7_pc
        obtain ⟨hs7_x11, hs7_x13⟩ := hs7_rank hqlt
        have hht7 : HtRankParamsAt s7 := by intro l' hl'; have := hht l' hl'; simpa [hmem7] using this
        obtain ⟨t, hstOk, htpc, htx10, htx11, htx12, htx13, hrok, hmok⟩ :=
          chc_ok_finish hcode hsubOk hretOk l (x / N_HTX l) hl (Nat.lt_of_le_of_lt (by omega : x / N_HTX l ≤ qEst) hqEst64) s7 hs7_pc
            ((hreg7' .x5 (by decide)).trans hs5_x5)
            ((hreg7' .x17 (by decide)).trans (hs5_x17.trans (by rw [hqEst_eq]))) hht7
        exact ⟨16 + 9 + kc + 5 + 4, 19 + 21 + kc + 5 + 7, t,
          by rw [if_pos hok]; omega, by rw [if_pos hok]; omega,
          (((hst01.trans hst2).trans hstc).trans hstGe).trans hstOk,
          htpc.trans (congrArg (· &&& ~~~1#64) (hreg7 .x1 (by decide))),
          by simp [htx10, hok],
          fun _ => ⟨htx11.trans hs7_x11, htx12, htx13.trans hs7_x13⟩,
          hreg7.trans hrok (fun _ h => h) (by decide),
          fun a => (hmok a).trans (hmem7 a)⟩
      · have hnotOk : ¬ hwotsCarryOk l ans := by
          unfold hwotsCarryOk
          have h1 : WOTS_HIT_K * htDigitRadix l * N_HTX l ≤ qEst * N_HTX l := Nat.mul_le_mul_right _ (by omega)
          exact not_lt.mpr (le_trans h1 (not_lt.mp hxltP))
        rw [if_neg hqlt] at hstGe hs7_pc
        obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := chc_fail_finish hcode hsubFail hretFail s7 hs7_pc
        exact ⟨16 + 9 + kc + 1 + 2, 19 + 21 + kc + 1 + 2, t,
          by rw [if_neg hnotOk]; omega, by rw [if_neg hnotOk]; omega,
          (((hst01.trans hst2).trans hstc).trans hstGe).trans hstF,
          htpc.trans (congrArg (· &&& ~~~1#64) (hreg7 .x1 (by decide))),
          by simp [htx10, hnotOk], fun h => absurd h hnotOk,
          hreg7.trans hrf (fun _ h => h) (by decide),
          fun a => (hmf a).trans (hmem7 a)⟩


/-! ============================================================================
    SECTION 2: `WotsDpTableAt` and `wots_build_dp` (`136` words)
    ============================================================================ -/

/-- WOTS MitM group parameters: `g = 0` for layers 0,1 (`H=10, w=65, b=63, V=521`),
    `g = 1` for layers 2,3 (`H=11, w=43, b=41, V=402`). -/
def wotsGrpH (g : Nat) : Nat := if g = 0 then 10 else 11
def wotsGrpW (g : Nat) : Nat := if g = 0 then 65 else 43
def wotsGrpB (g : Nat) : Nat := if g = 0 then 63 else 41
def wotsGrpV (g : Nat) : Nat := if g = 0 then 521 else 402
def wotsGrpDpBase (g : Nat) : Nat := if g = 0 then 0x40000 else 0x50000
def wotsGrpDpPad (g : Nat) : Nat := if g = 0 then 520 else 344
def wotsGrpDpPtr (g : Nat) : Nat := wotsGrpDpBase g + wotsGrpDpPad g
def wotsGrpStride (g : Nat) : Nat := if g = 0 then 5120 else 4096
def wotsGrpPrefBase (g : Nat) : Nat := if g = 0 then 0x4e000 else 0x5c000
def wotsGrpNHalf (g : Nat) : Nat := if g = 0 then 261 else 202
def wotsGrpQMax (g : Nat) : Nat := if g = 0 then 524 else 404
def wotsGrpEnd (g : Nat) : Nat := if g = 0 then 0x4f060 else 0x5ccb0
def wotsGrpOfLayer (l : Nat) : Nat := if l < 2 then 0 else 1

/-- Stack pointer invariant for WOTS routines (`wots_build_dp`, `unrank_half1`, `wots_unrank`). -/
def SpWotsOk (sp : Word) : Prop :=
  0x200000 ≤ sp.toNat ∧ sp.toNat ≤ SEL_LO ∧ sp.toNat % 8 = 0

/-- Memory ranges written by `wots_build_dp(g)` (disjoint between `g = 0` and `g = 1`!). -/
def wotsBuildDpMem (g : Nat) (sp : Word) : List (Nat × Nat) :=
  [(wotsGrpDpBase g, wotsGrpEnd g), (sp.toNat - 48, sp.toNat)]

/-- Registers clobbered by `wots_build_dp` (preserves `sp, ra, s0..s11`). -/
def wotsBuildDpClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Initial zeroed DP/PREF region predicate for group `g`. -/
def WotsDpZeroed (g : Nat) (s : MachineState) : Prop :=
  ∀ a : Word, wotsGrpDpBase g ≤ a.toNat → a.toNat < wotsGrpEnd g → a.toNat % 8 = 0 →
    s.getMem a = 0#64

/-- Memory invariant established by `wots_build_dp(g)` and consumed by `unrank_half0`,
    `unrank_half1`, and `wots_unrank`. -/
def WotsDpTableAt (g : Nat) (s : MachineState) : Prop :=
  (∀ i ≤ wotsGrpH g, ∀ u < wotsGrpQMax g,
    s.getMem (BitVec.ofNat 64 (wotsGrpDpPtr g + i * wotsGrpStride g + 8 * u)) =
      BitVec.ofNat 64 (dpCnt (wotsGrpW g) (wotsGrpB g) i 0 u)) ∧
  (∀ i ≤ wotsGrpH g, ∀ neg, 1 ≤ neg → neg ≤ wotsGrpW g →
    s.getMem (BitVec.ofNat 64 (wotsGrpDpPtr g + i * wotsGrpStride g - 8 * neg)) = 0#64) ∧
  (∀ k ≤ wotsGrpNHalf g,
    let p := mitmPref (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) (wotsGrpV g) k
    s.getMem (BitVec.ofNat 64 (wotsGrpPrefBase g + 16 * k)) = BitVec.ofNat 64 (p % 2 ^ 64) ∧
    s.getMem (BitVec.ofNat 64 (wotsGrpPrefBase g + 16 * k + 8)) = BitVec.ofNat 64 (p / 2 ^ 64))

theorem WotsDpTableAt.of_getMem_eq {g : Nat} {s t : MachineState}
    (ht : WotsDpTableAt g s)
    (heq : ∀ a : Word, wotsGrpDpBase g ≤ a.toNat → a.toNat < wotsGrpEnd g → t.getMem a = s.getMem a) :
    WotsDpTableAt g t := by
  obtain ⟨hdp, hpad, hpref⟩ := ht
  have hdp_in : ∀ i ≤ wotsGrpH g, ∀ u < wotsGrpQMax g,
      wotsGrpDpBase g ≤ (BitVec.ofNat 64 (wotsGrpDpPtr g + i * wotsGrpStride g + 8 * u)).toNat ∧
      (BitVec.ofNat 64 (wotsGrpDpPtr g + i * wotsGrpStride g + 8 * u)).toNat < wotsGrpEnd g := by
    intro i hi u hu
    rw [BitVec.toNat_ofNat]
    by_cases hg : g = 0 <;> simp only [wotsGrpDpBase, wotsGrpDpPtr, wotsGrpDpPad, wotsGrpStride,
      wotsGrpH, wotsGrpQMax, wotsGrpEnd, hg, ↓reduceIte] at hi hu ⊢ <;>
      rw [Nat.mod_eq_of_lt (by omega)] <;> omega
  have hpad_in : ∀ i ≤ wotsGrpH g, ∀ neg, 1 ≤ neg → neg ≤ wotsGrpW g →
      wotsGrpDpBase g ≤ (BitVec.ofNat 64 (wotsGrpDpPtr g + i * wotsGrpStride g - 8 * neg)).toNat ∧
      (BitVec.ofNat 64 (wotsGrpDpPtr g + i * wotsGrpStride g - 8 * neg)).toNat < wotsGrpEnd g := by
    intro i hi neg hn1 hn2
    rw [BitVec.toNat_ofNat]
    by_cases hg : g = 0 <;> simp only [wotsGrpDpBase, wotsGrpDpPtr, wotsGrpDpPad, wotsGrpStride,
      wotsGrpH, wotsGrpW, wotsGrpEnd, hg, ↓reduceIte] at hi hn2 ⊢ <;>
      rw [Nat.mod_eq_of_lt (by omega)] <;> omega
  have hpref_in : ∀ k ≤ wotsGrpNHalf g,
      (wotsGrpDpBase g ≤ (BitVec.ofNat 64 (wotsGrpPrefBase g + 16 * k)).toNat ∧
       (BitVec.ofNat 64 (wotsGrpPrefBase g + 16 * k)).toNat < wotsGrpEnd g) ∧
      (wotsGrpDpBase g ≤ (BitVec.ofNat 64 (wotsGrpPrefBase g + 16 * k + 8)).toNat ∧
       (BitVec.ofNat 64 (wotsGrpPrefBase g + 16 * k + 8)).toNat < wotsGrpEnd g) := by
    intro k hk
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    by_cases hg : g = 0 <;> simp only [wotsGrpDpBase, wotsGrpPrefBase, wotsGrpNHalf,
      wotsGrpEnd, hg, ↓reduceIte] at hk ⊢ <;>
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] <;> omega
  refine ⟨fun i hi u hu => ?_, fun i hi neg hn1 hn2 => ?_, fun k hk => ?_⟩
  · have ⟨h1, h2⟩ := hdp_in i hi u hu; rw [heq _ h1 h2]; exact hdp i hi u hu
  · have ⟨h1, h2⟩ := hpad_in i hi neg hn1 hn2; rw [heq _ h1 h2]; exact hpad i hi neg hn1 hn2
  · have ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hpref_in k hk
    rw [heq _ h1 h2, heq _ h3 h4]; exact hpref k hk

theorem WotsDpTableAt.of_memEqOutside {g : Nat} {rs : List (Nat × Nat)} {s t : MachineState}
    (ht : WotsDpTableAt g s) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, r.2 ≤ wotsGrpDpBase g ∨ wotsGrpEnd g ≤ r.1) :
    WotsDpTableAt g t :=
  ht.of_getMem_eq fun a h1 h2 => hm a (by
    intro r hr; have := hdisj r hr; omega)

/-! ### Pure `dpCnt` / sliding-window / bound lemmas -/

private theorem bv_ofNat_sub_nat {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have h1 : BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b = BitVec.ofNat 64 a := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [← h1]; simp

private theorem dpCnt_zero_above (w b : Nat) : ∀ i s, (w - 1) * i < s → dpCnt w b i 0 s = 0 := by
  intro i
  induction i with
  | zero =>
    intro s hs; simp [dpCnt]; omega
  | succ i ih =>
    intro s hs
    simp only [dpCnt]
    apply Finset.sum_eq_zero; intro d hd
    have hdw : d < w := Finset.mem_range.mp hd
    by_cases hds : d ≤ s
    · by_cases hdb : d = b
      · simp [hds, hdb]
      · simp only [hds, hdb, ↓reduceIte]
        apply ih
        have : (w - 1) * (i + 1) = (w - 1) * i + (w - 1) := by ring
        omega
    · simp [hds]

private theorem dpCnt_le_pow (w b : Nat) (hb : b < w) : ∀ i s, dpCnt w b i 0 s ≤ (w - 1) ^ i := by
  intro i
  induction i with
  | zero =>
    intro s; unfold dpCnt; split <;> simp
  | succ i ih =>
    intro s
    simp only [dpCnt]
    have hle : ∑ d ∈ Finset.range w,
        (if d ≤ s then if d = b then 0 else dpCnt w b i 0 (s - d) else 0) ≤
        ∑ d ∈ Finset.range w, (if d = b then 0 else (w - 1) ^ i) := by
      apply Finset.sum_le_sum; intro d _
      by_cases hdb : d = b
      · simp [hdb]
      · by_cases hds : d ≤ s
        · simp only [hds, hdb, ↓reduceIte]; exact ih (s - d)
        · simp [hds, hdb]
    have hsum : ∑ d ∈ Finset.range w, (if d = b then 0 else (w - 1) ^ i) = (w - 1) ^ (i + 1) := by
      have hfl : (∑ d ∈ Finset.range w, if d = b then 0 else (w - 1) ^ i) =
          ∑ d ∈ Finset.range w, if ¬ d = b then (w - 1) ^ i else 0 :=
        Finset.sum_congr rfl fun d _ => by by_cases h : d = b <;> simp [h]
      rw [hfl, ← Finset.sum_filter]
      have hcard : ((Finset.range w).filter (fun d => ¬ d = b)).card = w - 1 := by
        have h1 : (Finset.range w).filter (fun d => ¬ d = b) = (Finset.range w).erase b := by
          ext x; simp [and_comm]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_range.mpr hb), Finset.card_range]
      rw [Finset.sum_const, hcard, smul_eq_mul, pow_succ, Nat.mul_comm]
    exact le_trans hle (le_of_eq hsum)

private theorem dpCnt_one_val (w b u : Nat) (_hb : b < w) :
    dpCnt w b 1 0 u = if u < w ∧ u ≠ b then 1 else 0 := by
  simp only [dpCnt, ↓reduceIte, and_true]
  have hterm : ∀ d ∈ Finset.range w,
      (if d ≤ u then if d = b then 0 else if u - d = 0 then 1 else 0 else 0) =
      if d = u ∧ u ≠ b then 1 else 0 := by
    intro d _; split_ifs <;> omega
  rw [Finset.sum_congr rfl hterm]
  by_cases hu : u < w ∧ u ≠ b
  · rw [if_pos hu, Finset.sum_eq_single u]
    · simp [hu.2]
    · intro d _ hdu; simp [hdu]
    · intro hnu; exact absurd (Finset.mem_range.mpr hu.1) hnu
  · rw [if_neg hu]
    apply Finset.sum_eq_zero; intro d hd
    have hdw : d < w := Finset.mem_range.mp hd
    split_ifs with h
    · exact absurd ⟨by omega, h.2⟩ hu
    · rfl

private theorem grp_dpCnt_lt_2_62 (g : Nat) (i : Nat) (hi : i ≤ wotsGrpH g) (s : Nat) :
    dpCnt (wotsGrpW g) (wotsGrpB g) i 0 s < 2 ^ 62 := by
  have hb : wotsGrpB g < wotsGrpW g := by by_cases hg : g = 0 <;> simp [wotsGrpB, wotsGrpW, hg]
  have h1 := dpCnt_le_pow (wotsGrpW g) (wotsGrpB g) hb i s
  by_cases hg : g = 0
  · simp only [wotsGrpH, wotsGrpW, hg, ↓reduceIte] at hi h1 ⊢
    have h2 : 64 ^ i ≤ 64 ^ 10 := Nat.pow_le_pow_right (by decide : 0 < 64) hi
    have h3 : 64 ^ 10 < 2 ^ 62 := by
      have : (64 : Nat) ^ 10 = (2 ^ 6) ^ 10 := rfl
      rw [this, ← pow_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 60 < 62)
    exact lt_of_le_of_lt (le_trans h1 h2) h3
  · simp only [wotsGrpH, wotsGrpW, hg, ↓reduceIte] at hi h1 ⊢
    have h2 : 42 ^ i ≤ 42 ^ 11 := Nat.pow_le_pow_right (by decide : 0 < 42) hi
    have h3 : 42 ^ 11 < 2 ^ 62 := by
      have : 42 ^ 11 ≤ 64 ^ 10 := by decide
      have h60 : (64 : Nat) ^ 10 = 2 ^ 60 := by
        change (2 ^ 6) ^ 10 = 2 ^ 60; rw [← pow_mul]
      have h62 : 2 ^ 60 < 2 ^ 62 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
      omega
    exact lt_of_le_of_lt (le_trans h1 h2) h3

private theorem grp_sumB_lt_2_63 (g : Nat) (s : Nat) :
    dpCnt (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) 0 s +
      dp1H (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) s < 2 ^ 63 := by
  have hb : wotsGrpB g < wotsGrpW g := by by_cases hg : g = 0 <;> simp [wotsGrpB, wotsGrpW, hg]
  have h0 := dpCnt_le_pow (wotsGrpW g) (wotsGrpB g) hb (wotsGrpH g) s
  have h1 : dp1H (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) s ≤
      wotsGrpH g * (wotsGrpW g - 1) ^ (wotsGrpH g - 1) := by
    unfold dp1H
    split_ifs
    · exact Nat.mul_le_mul_left _ (dpCnt_le_pow _ _ hb _ _)
    · exact Nat.zero_le _
  by_cases hg : g = 0
  · simp only [wotsGrpH, wotsGrpW, hg, ↓reduceIte] at h0 h1 ⊢
    have hbound : 64 ^ 10 + 10 * 64 ^ 9 < 2 ^ 63 := by
      have h9 : (64 : Nat) ^ 9 = 2 ^ 54 := by change (2 ^ 6) ^ 9 = 2 ^ 54; rw [← pow_mul]
      have h10 : (64 : Nat) ^ 10 = 64 * 64 ^ 9 := by rw [pow_succ, Nat.mul_comm]
      have h63 : (2 : Nat) ^ 63 = 512 * 2 ^ 54 := by
        have : 2 ^ 63 = 2 ^ 9 * 2 ^ 54 := by rw [← pow_add]
        exact this
      rw [h10, h9, h63]; omega
    omega
  · simp only [wotsGrpH, wotsGrpW, hg, ↓reduceIte] at h0 h1 ⊢
    have hbound : 42 ^ 11 + 11 * 42 ^ 10 < 2 ^ 63 := by
      have h53 : 42 ^ 11 + 11 * 42 ^ 10 < 64 ^ 10 := by decide
      have h60 : (64 : Nat) ^ 10 = 2 ^ 60 := by change (2 ^ 6) ^ 10 = 2 ^ 60; rw [← pow_mul]
      have h63 : 2 ^ 60 < 2 ^ 63 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
      omega
    omega

private theorem grp_mitmPref_lt_2_128 (g : Nat) (k : Nat) (hk : k ≤ wotsGrpV g + 1) :
    mitmPref (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) (wotsGrpV g) k < 2 ^ 128 := by
  have hmono : ∀ a b, a ≤ b →
      mitmPref (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) (wotsGrpV g) a ≤
      mitmPref (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) (wotsGrpV g) b := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      rw [ha]
    | succ b ih =>
      by_cases h : a ≤ b
      · exact le_trans (ih h) (by rw [mitmPref]; omega)
      · have ha : a = b + 1 := by omega
        rw [ha]
  have hle := hmono k (wotsGrpV g + 1) hk
  by_cases hg : g = 0
  · have htot : mitmPref (wotsGrpW 0) (wotsGrpB 0) (wotsGrpH 0) (wotsGrpV 0) (wotsGrpV 0 + 1) = N_HTX 0 :=
      mitmPref_total 0
    simp only [hg] at hle ⊢
    have hN : N_HTX 0 < 2 ^ 128 := by
      have h1 : N_HTX 0 < 2 ^ 112 := (nHtx_bounds 0 (by omega)).1
      exact lt_trans h1 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 112 < 128))
    omega
  · have hg1 : wotsGrpW g = wotsGrpW 1 ∧ wotsGrpB g = wotsGrpB 1 ∧
        wotsGrpH g = wotsGrpH 1 ∧ wotsGrpV g = wotsGrpV 1 := by
      simp [wotsGrpW, wotsGrpB, wotsGrpH, wotsGrpV, hg]
    have htot : mitmPref (wotsGrpW 1) (wotsGrpB 1) (wotsGrpH 1) (wotsGrpV 1) (wotsGrpV 1 + 1) = N_HTX 2 :=
      mitmPref_total 2
    rw [hg1.1, hg1.2.1, hg1.2.2.1, hg1.2.2.2] at hle ⊢
    have hN : N_HTX 2 < 2 ^ 128 := by
      have h1 : N_HTX 2 < 2 ^ 112 := (nHtx_bounds 2 (by omega)).1
      exact lt_trans h1 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 112 < 128))
    omega

/-- Zero-padded `dp0[i][k - off]`. -/
private def dp0At (w b i k off : Nat) : Nat :=
  if off ≤ k then dpCnt w b i 0 (k - off) else 0

/-- Sliding window sum `∑_{d=0}^{w-1} dp0[i][k - d]` (zero-padded for `k < d`). -/
private def dp0Win (w b i k : Nat) : Nat :=
  ∑ d ∈ Finset.range w, if d ≤ k then dpCnt w b i 0 (k - d) else 0

private theorem dp0Win_zero (w b i : Nat) (hw : 0 < w) :
    dp0Win w b i 0 = dpCnt w b i 0 0 := by
  unfold dp0Win
  rw [Finset.sum_eq_single 0]
  · simp
  · intro d _ hd; simp [show ¬ d ≤ 0 by omega]
  · intro h0; exact absurd (Finset.mem_range.mpr hw) h0

private theorem dp0At_le_dp0Win (w b i k d : Nat) (hd : d < w) :
    dp0At w b i k d ≤ dp0Win w b i k := by
  unfold dp0At dp0Win
  exact Finset.single_le_sum (f := fun x => if x ≤ k then dpCnt w b i 0 (k - x) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hd)

private theorem dp0Win_succ_add (w b i k : Nat) (hw : 0 < w) :
    dp0Win w b i (k + 1) + dp0At w b i (k + 1) w = dp0Win w b i k + dpCnt w b i 0 (k + 1) := by
  unfold dp0Win dp0At
  have h1 : ∑ d ∈ Finset.range w, (if d ≤ k + 1 then dpCnt w b i 0 (k + 1 - d) else 0) =
      dpCnt w b i 0 (k + 1) +
      ∑ d ∈ Finset.range (w - 1), (if d ≤ k then dpCnt w b i 0 (k - d) else 0) := by
    cases w with
    | zero => omega
    | succ w' =>
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro d _
      by_cases hdk : d ≤ k
      · simp [hdk, show d + 1 ≤ k + 1 by omega]
      · simp [hdk, show ¬ d + 1 ≤ k + 1 by omega]
  have h2 : ∑ d ∈ Finset.range w, (if d ≤ k then dpCnt w b i 0 (k - d) else 0) =
      (∑ d ∈ Finset.range (w - 1), (if d ≤ k then dpCnt w b i 0 (k - d) else 0)) +
      (if w ≤ k + 1 then dpCnt w b i 0 (k + 1 - w) else 0) := by
    cases w with
    | zero => omega
    | succ w' =>
      rw [Finset.sum_range_succ]
      congr 1
      by_cases h : w' ≤ k
      · simp [h, show w' + 1 ≤ k + 1 by omega]
      · simp [h, show ¬ w' + 1 ≤ k + 1 by omega]
  rw [h1, h2]; omega

private theorem dpCnt_succ_zero_add (w b i k : Nat) (hb : b < w) :
    dpCnt w b (i + 1) 0 k + dp0At w b i k b = dp0Win w b i k := by
  unfold dp0At dp0Win
  simp only [dpCnt, ↓reduceIte]
  have hmem : b ∈ Finset.range w := Finset.mem_range.mpr hb
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase (Finset.range w) (fun d => if d ≤ k then dpCnt w b i 0 (k - d) else 0) hmem]
  have h0 : (if b ≤ k then if b = b then 0 else dpCnt w b i 0 (k - b) else 0) = 0 := by simp
  rw [h0, Nat.zero_add, Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl; intro d hd
  have hne : d ≠ b := (Finset.mem_erase.mp hd).1
  simp [hne]

private theorem dp0Win_step_bv (w b i k : Nat) (hw : 2 ≤ w) (hb : b = w - 2) :
    let prevWin := if k = 0 then 0 else dp0Win w b i (k - 1)
    BitVec.ofNat 64 prevWin + BitVec.ofNat 64 (dpCnt w b i 0 k) - BitVec.ofNat 64 (dp0At w b i k w) =
      BitVec.ofNat 64 (dp0Win w b i k) ∧
    BitVec.ofNat 64 (dp0Win w b i k) - BitVec.ofNat 64 (dp0At w b i k b) =
      BitVec.ofNat 64 (dpCnt w b (i + 1) 0 k) := by
  have hbw : b < w := by omega
  have h2 : BitVec.ofNat 64 (dp0Win w b i k) - BitVec.ofNat 64 (dp0At w b i k b) =
      BitVec.ofNat 64 (dpCnt w b (i + 1) 0 k) := by
    have hadd := dpCnt_succ_zero_add w b i k hbw
    rw [bv_ofNat_sub_nat (by omega : dp0At w b i k b ≤ dp0Win w b i k)]
    congr 1; omega
  refine ⟨?_, h2⟩
  cases k with
  | zero =>
    simp only [↓reduceIte, dp0At, show ¬ w ≤ 0 by omega, dp0Win_zero w b i (by omega)]
    rw [← BitVec.ofNat_add, Nat.zero_add, bv_ofNat_sub_nat (Nat.zero_le _), Nat.sub_zero]
  | succ k' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hadd := dp0Win_succ_add w b i k' (by omega)
    rw [← BitVec.ofNat_add, bv_ofNat_sub_nat (by omega)]
    congr 1; omega

/-! ### Cycle/step accounting helpers for `wots_build_dp` -/

private def wbdRowSteps (w V i : Nat) : Nat :=
  let lim := min ((w - 1) * i) V
  let qIters := (lim + 4) / 4
  3 + (if (w - 1) * i < V then 0 else 1) + 10 + 28 * qIters + 3

private def wbdRowCycles (w V i : Nat) : Nat :=
  let lim := min ((w - 1) * i) V
  let qIters := (lim + 4) / 4
  6 + (if (w - 1) * i < V then 0 else 1) + 10 + 28 * qIters + 3

private def wbdRowsSteps (w V : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 => wbdRowSteps w V i + wbdRowsSteps w V (i + 1) n

private def wbdRowsCycles (w V : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 => wbdRowCycles w V i + wbdRowsCycles w V (i + 1) n

private def wbdPrefSteps (b : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | sA, n + 1 => (if sA < b then 22 else 29) + wbdPrefSteps b (sA + 1) n

private def wbdPrefCycles (b : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | sA, n + 1 => (if sA < b then 31 else 47) + wbdPrefCycles b (sA + 1) n

/-- Tight proved cycle bound for `wots_build_dp(g)`: `34,955` for `g = 0`, `28,011` for `g = 1`
    (combined `62,966`; both equal the measured, deterministic counts). -/
def wotsBuildDpMaxCycles (g : Nat) : Nat := if g = 0 then 34955 else 28011
def wotsBuildDpMaxSteps (g : Nat) : Nat := if g = 0 then 31997 else 25667

theorem wotsBuildDp_combined_cycles_le :
    wotsBuildDpMaxCycles 0 + wotsBuildDpMaxCycles 1 ≤ 64000 := by decide

theorem wotsBuildDp_combined_cycles_eq :
    wotsBuildDpMaxCycles 0 + wotsBuildDpMaxCycles 1 = 62966 := by decide

/-! ### Symbolic blocks for `wots_build_dp` -/

private def wbdBlkProl      : List (BitVec 32) := (wotsBuildDpCode.drop 0).take 8
private def wbdBlkG0        : List (BitVec 32) := (wotsBuildDpCode.drop 8).take 9
private def wbdBlkG1        : List (BitVec 32) := (wotsBuildDpCode.drop 17).take 7
private def wbdBlkInit0     : List (BitVec 32) := (wotsBuildDpCode.drop 24).take 4
private def wbdBlkR1        : List (BitVec 32) := (wotsBuildDpCode.drop 28).take 4
private def wbdBlkAfterR1   : List (BitVec 32) := (wotsBuildDpCode.drop 32).take 10
private def wbdBlkRowPre    : List (BitVec 32) := (wotsBuildDpCode.drop 42).take 3
private def wbdBlkRowCap    : List (BitVec 32) := (wotsBuildDpCode.drop 45).take 1
private def wbdBlkRowSetup  : List (BitVec 32) := (wotsBuildDpCode.drop 46).take 10
private def wbdBlkCell0     : List (BitVec 32) := (wotsBuildDpCode.drop 56).take 6
private def wbdBlkCell1     : List (BitVec 32) := (wotsBuildDpCode.drop 62).take 6
private def wbdBlkCell2     : List (BitVec 32) := (wotsBuildDpCode.drop 68).take 6
private def wbdBlkCell3     : List (BitVec 32) := (wotsBuildDpCode.drop 74).take 10
private def wbdBlkRowPost   : List (BitVec 32) := (wotsBuildDpCode.drop 84).take 3
private def wbdBlkPrefSetup : List (BitVec 32) := (wotsBuildDpCode.drop 87).take 12
private def wbdBlkPrefA     : List (BitVec 32) := (wotsBuildDpCode.drop 99).take 13
private def wbdBlkPrefB     : List (BitVec 32) := (wotsBuildDpCode.drop 112).take 7
private def wbdBlkPrefEnd   : List (BitVec 32) := (wotsBuildDpCode.drop 119).take 9
private def wbdBlkEpil      : List (BitVec 32) := (wotsBuildDpCode.drop 128).take 7

shrincs_block wbdSymProl      := symRun {} wbdBlkProl 0x1000#64 12
shrincs_block wbdSymG0        := symRun {} wbdBlkG0 0x1000#64 12
shrincs_block wbdSymG1        := symRun {} wbdBlkG1 0x1000#64 12
shrincs_block wbdSymInit0     := symRun {} wbdBlkInit0 0x1000#64 8
shrincs_block wbdSymR1        := symRun {} wbdBlkR1 0x1000#64 8
shrincs_block wbdSymAfterR1   := symRun {} wbdBlkAfterR1 0x1000#64 14
shrincs_block wbdSymRowPre    := symRun {} wbdBlkRowPre 0x1000#64 8
shrincs_block wbdSymRowCap    := symRun {} wbdBlkRowCap 0x1000#64 4
shrincs_block wbdSymRowSetup  := symRun {} wbdBlkRowSetup 0x1000#64 14
shrincs_block wbdSymCell0     := symRun {} wbdBlkCell0 0x1000#64 10
shrincs_block wbdSymCell1     := symRun {} wbdBlkCell1 0x1000#64 10
shrincs_block wbdSymCell2     := symRun {} wbdBlkCell2 0x1000#64 10
shrincs_block wbdSymCell3     := symRun {} wbdBlkCell3 0x1000#64 14
shrincs_block wbdSymRowPost   := symRun {} wbdBlkRowPost 0x1000#64 8
shrincs_block wbdSymPrefSetup := symRun {} wbdBlkPrefSetup 0x1000#64 16
shrincs_block wbdSymPrefA     := symRun {} wbdBlkPrefA 0x1000#64 18
shrincs_block wbdSymPrefB     := symRun {} wbdBlkPrefB 0x1000#64 12
shrincs_block wbdSymPrefEnd   := symRun {} wbdBlkPrefEnd 0x1000#64 14
shrincs_block wbdSymEpil      := symRun {} wbdBlkEpil 0x1000#64 12

private theorem wbdIndepProl      : allPcIndep wbdBlkProl = true := rfl
private theorem wbdIndepG0        : allPcIndep wbdBlkG0 = true := rfl
private theorem wbdIndepG1        : allPcIndep wbdBlkG1 = true := rfl
private theorem wbdIndepInit0     : allPcIndep wbdBlkInit0 = true := rfl
private theorem wbdIndepR1        : allPcIndep wbdBlkR1 = true := rfl
private theorem wbdIndepAfterR1   : allPcIndep wbdBlkAfterR1 = true := rfl
private theorem wbdIndepRowPre    : allPcIndep wbdBlkRowPre = true := rfl
private theorem wbdIndepRowCap    : allPcIndep wbdBlkRowCap = true := rfl
private theorem wbdIndepRowSetup  : allPcIndep wbdBlkRowSetup = true := rfl
private theorem wbdIndepCell0     : allPcIndep wbdBlkCell0 = true := rfl
private theorem wbdIndepCell1     : allPcIndep wbdBlkCell1 = true := rfl
private theorem wbdIndepCell2     : allPcIndep wbdBlkCell2 = true := rfl
private theorem wbdIndepCell3     : allPcIndep wbdBlkCell3 = true := rfl
private theorem wbdIndepRowPost   : allPcIndep wbdBlkRowPost = true := rfl
private theorem wbdIndepPrefSetup : allPcIndep wbdBlkPrefSetup = true := rfl
private theorem wbdIndepPrefA     : allPcIndep wbdBlkPrefA = true := rfl
private theorem wbdIndepPrefB     : allPcIndep wbdBlkPrefB = true := rfl
private theorem wbdIndepPrefEnd   : allPcIndep wbdBlkPrefEnd = true := rfl
private theorem wbdIndepEpil      : allPcIndep wbdBlkEpil = true := rfl

private theorem wbdPresProl      : regFilePreserved [.x2] wbdSymProl.res.st.regs = true := rfl
private theorem wbdPresG0        : regFilePreserved [.x8, .x9, .x18, .x19, .x20, .x21] wbdSymG0.res.st.regs = true := rfl
private theorem wbdPresG1        : regFilePreserved [.x8, .x9, .x18, .x19, .x20, .x21] wbdSymG1.res.st.regs = true := rfl
private theorem wbdPresInit0     : regFilePreserved [.x6, .x7, .x28] wbdSymInit0.res.st.regs = true := rfl
private theorem wbdPresR1        : regFilePreserved [.x7, .x28] wbdSymR1.res.st.regs = true := rfl
private theorem wbdPresAfterR1   : regFilePreserved [.x7, .x15, .x16, .x17, .x28, .x31] wbdSymAfterR1.res.st.regs = true := rfl
private theorem wbdPresRowPre    : regFilePreserved [.x5] wbdSymRowPre.res.st.regs = true := rfl
private theorem wbdPresRowCap    : regFilePreserved [.x5] wbdSymRowCap.res.st.regs = true := rfl
private theorem wbdPresRowSetup  : regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x29, .x30] wbdSymRowSetup.res.st.regs = true := rfl
private theorem wbdPresCell0     : regFilePreserved [.x5, .x7, .x10, .x29] wbdSymCell0.res.st.regs = true := rfl
private theorem wbdPresCell1     : regFilePreserved [.x5, .x10, .x28, .x30] wbdSymCell1.res.st.regs = true := rfl
private theorem wbdPresCell2     : regFilePreserved [.x5, .x7, .x10, .x29] wbdSymCell2.res.st.regs = true := rfl
private theorem wbdPresCell3     : regFilePreserved [.x5, .x6, .x10, .x11, .x13, .x28, .x30] wbdSymCell3.res.st.regs = true := rfl
private theorem wbdPresRowPost   : regFilePreserved [.x15, .x16] wbdSymRowPost.res.st.regs = true := rfl
private theorem wbdPresPrefSetup : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] wbdSymPrefSetup.res.st.regs = true := rfl
private theorem wbdPresPrefA     : regFilePreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31] wbdSymPrefA.res.st.regs = true := rfl
private theorem wbdPresPrefB     : regFilePreserved [.x10, .x11, .x14, .x15, .x16, .x31] wbdSymPrefB.res.st.regs = true := rfl
private theorem wbdPresPrefEnd   : regFilePreserved [.x5, .x6, .x7, .x28, .x29, .x30] wbdSymPrefEnd.res.st.regs = true := rfl
private theorem wbdPresEpil      : regFilePreserved [.x2, .x8, .x9, .x18, .x19, .x20, .x21] wbdSymEpil.res.st.regs = true := rfl

private theorem wbdMemNilG0        : wbdSymG0.res.st.mem = [] := rfl
private theorem wbdMemNilG1        : wbdSymG1.res.st.mem = [] := rfl
private theorem wbdMemNilRowPre    : wbdSymRowPre.res.st.mem = [] := rfl
private theorem wbdMemNilRowCap    : wbdSymRowCap.res.st.mem = [] := rfl
private theorem wbdMemNilRowSetup  : wbdSymRowSetup.res.st.mem = [] := rfl
private theorem wbdMemNilRowPost   : wbdSymRowPost.res.st.mem = [] := rfl
private theorem wbdMemNilPrefSetup : wbdSymPrefSetup.res.st.mem = [] := rfl
private theorem wbdMemNilPrefA     : wbdSymPrefA.res.st.mem = [] := rfl
private theorem wbdMemNilPrefB     : wbdSymPrefB.res.st.mem = [] := rfl
private theorem wbdMemNilEpil      : wbdSymEpil.res.st.mem = [] := rfl

private theorem accessValid_wbdAddr (n : Nat) (hhi : n + 8 ≤ 0x60000) (hal : n % 8 = 0) :
    accessValid (BitVec.ofNat 64 n) 8 = true := by
  apply accessValid_of_nat _ 8
  · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; exact hal

private theorem accessValid_spSlot {sp : Word} (hsp : SpWotsOk sp) {k : Nat} (hk : k ≤ 96)
    (hk8 : k % 8 = 0) :
    accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
  obtain ⟨h1, h2, h3⟩ := hsp
  have hsub : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
    rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; omega
  apply accessValid_of_nat _ 8
  · rw [hsub]; unfold SEL_LO at h2; unfold MEMORY_BYTES; omega
  · rw [hsub]; omega

private theorem wbd_r1_loop {image : Image} {base : Word}
    (hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) wbdBlkR1)
    (g : Nat) (ptr0 : Nat) (hptr0 : ptr0 = wotsGrpDpPtr g + wotsGrpStride g) :
    ∀ n j (s : MachineState),
      n + j = wotsGrpW g → 0 < n →
      s.pc = base + BitVec.ofNat 64 (4 * 28) →
      s.getReg .x6 = 1#64 →
      s.getReg .x7 = BitVec.ofNat 64 (ptr0 + 8 * j) →
      s.getReg .x28 = BitVec.ofNat 64 n →
      ∃ t, Steps image s (4 * n) (4 * n) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 32) ∧
        RegsPreserved [.x7, .x28] s t ∧
        MemEqOutside [(ptr0 + 8 * j, ptr0 + 8 * (j + n))] s t ∧
        (∀ u, j ≤ u → u < j + n → t.getMem (BitVec.ofNat 64 (ptr0 + 8 * u)) = 1#64) := by
  intro n
  induction n with
  | zero => intro _ _ _ h0; omega
  | succ n ih =>
    intro j s hnj _ hpc hx6 hx7 hx28
    have hptr_b : 0x40000 ≤ ptr0 ∧ ptr0 + 8 * wotsGrpW g ≤ 0x60000 ∧ ptr0 % 8 = 0 := by
      subst hptr0; by_cases hg : g = 0 <;> simp [wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad, wotsGrpStride, wotsGrpW, hg]
    have hobl : wbdSymR1.res.obligs s := by
      simp only [Result.obligs, wbdSymR1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx7, BitVec.add_zero, and_true, true_and]
      exact accessValid_wbdAddr (ptr0 + 8 * j) (by omega) (by omega)
    have hst := symRun_reloc wbdSymR1 wbdIndepR1 hsub s hpc hobl
    set s1 := wbdSymR1.res.st.toState s
      (wbdSymR1.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 28) - 0x1000#64))
    have hs1_reg : RegsPreserved [.x7, .x28] s s1 := SymState.regsPreserved wbdPresR1 s _
    have hs1_x6 : s1.getReg .x6 = 1#64 := (hs1_reg .x6 (by decide)).trans hx6
    have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 (ptr0 + 8 * (j + 1)) := by
      simp only [s1, SymState.toState_getReg, wbdSymR1.res, RegFile.get, E.eval, BinOp.eval, hx7]
      rw [← BitVec.ofNat_add, show ptr0 + 8 * j + 8 = ptr0 + 8 * (j + 1) by omega]
    have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 n := by
      simp only [s1, SymState.toState_getReg, wbdSymR1.res, RegFile.get, E.eval, BinOp.eval, hx28]
      rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg,
        bv_ofNat_sub_nat (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]
    have hs1_mem_out : MemEqOutside [(ptr0 + 8 * j, ptr0 + 8 * (j + 1))] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      simp only [wbdSymR1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hx7, BitVec.add_zero]
      intro heq; subst heq
      have h1 := ha (ptr0 + 8 * j, ptr0 + 8 * (j + 1)) (by simp)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
    have hs1_wr : s1.getMem (BitVec.ofNat 64 (ptr0 + 8 * j)) = 1#64 := by
      simp only [s1, SymState.toState_getMem, wbdSymR1.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx7, hx6, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
    have hpc_eval : wbdSymR1.res.pc.eval s =
        if BitVec.ofNat 64 n != 0#64 then 0x1000#64 else 0x1010#64 := by
      have hx28' : s.getReg .x28 + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
        simpa [s1, SymState.toState_getReg, wbdSymR1.res, RegFile.get, E.eval, BinOp.eval] using hs1_x28
      simp only [wbdSymR1.res, E.eval, BinOp.eval, CmpOp.eval, hx28']
    cases n with
    | zero =>
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 32) := by
        simp only [s1, SymState.toState_pc, hpc_eval, bne_self_eq_false, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) 16#64
      exact ⟨s1, Steps.of_eq hst rfl rfl, hpc1, hs1_reg, hs1_mem_out,
        fun u hu1 hu2 => by
          have huj : u = j := by omega
          subst huj; exact hs1_wr⟩
    | succ n' =>
      have hne0 : (BitVec.ofNat 64 (n' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv0_toNat] at this; omega
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 28) := by
        simp only [s1, SymState.toState_pc, hpc_eval, hne0, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) 0#64
      obtain ⟨t, hst2, htpc, htreg, htmem, htwr⟩ := ih (j + 1) s1 (by omega) (by omega) hpc1 hs1_x6 hs1_x7 hs1_x28
      refine ⟨t, Steps.of_eq (hst.trans hst2)
        (by change 4 + 4 * (n' + 1) = 4 * (n' + 2); omega)
        (by change 4 + 4 * (n' + 1) = 4 * (n' + 2); omega),
        htpc, hs1_reg.trans htreg (fun _ h => h) (fun _ h => h), ?_, ?_⟩
      · intro a ha
        have h1 := ha (ptr0 + 8 * j, ptr0 + 8 * (j + (n' + 2))) (by simp)
        rw [htmem a (by intro r hr; simp at hr; subst hr; omega),
            hs1_mem_out a (by intro r hr; simp at hr; subst hr; omega)]
      · intro u hu1 hu2
        by_cases huj : u = j
        · subst huj
          rw [htmem (BitVec.ofNat 64 (ptr0 + 8 * u)) (by
            intro r hr; simp at hr; subst hr
            rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          exact hs1_wr
        · exact htwr u (by omega) (by omega)

/-- One 4× unrolled iteration of `wbd_cell` (words `56..83`, 28 steps = 28 cycles),
    abstracting each of the 4 sub-blocks behind opaque existential states for fast elaboration. -/
private theorem wbd_cell_one {image : Image} {base : Word}
    (hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 56)) wbdBlkCell0)
    (hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 62)) wbdBlkCell1)
    (hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 68)) wbdBlkCell2)
    (hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 74)) wbdBlkCell3)
    (g i qIters m prevPtr curPtr : Nat)
    (hi1 : 2 ≤ i) (hi2 : i ≤ wotsGrpH g)
    (hqIters : 4 * qIters ≤ wotsGrpQMax g) (hm : m < qIters)
    (hprevPtr : prevPtr = wotsGrpDpPtr g + (i - 1) * wotsGrpStride g)
    (hcurPtr : curPtr = wotsGrpDpPtr g + i * wotsGrpStride g)
    (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 56))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (curPtr + 32 * m))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (curPtr + 32 * qIters))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (prevPtr + 32 * m))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (prevPtr + 32 * m - 8 * wotsGrpB g))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (if m = 0 then 0 else dp0Win (wotsGrpW g) (wotsGrpB g) (i - 1) (4 * m - 1)))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (dp0At (wotsGrpW g) (wotsGrpB g) (i - 1) (4 * m) (wotsGrpW g)))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (dp0At (wotsGrpW g) (wotsGrpB g) (i - 1) (4 * m + 1) (wotsGrpW g)))
    (hprev : ∀ u < wotsGrpQMax g, s.getMem (BitVec.ofNat 64 (prevPtr + 8 * u)) =
      BitVec.ofNat 64 (dpCnt (wotsGrpW g) (wotsGrpB g) (i - 1) 0 u))
    (hpad : ∀ neg, 1 ≤ neg → neg ≤ wotsGrpW g →
      s.getMem (BitVec.ofNat 64 (prevPtr - 8 * neg)) = 0#64) :
    ∃ s1, Steps image s 28 28 s1 ∧
      s1.pc = (if m + 1 < qIters then base + BitVec.ofNat 64 (4 * 56) else base + BitVec.ofNat 64 (4 * 84)) ∧
      s1.getReg .x11 = BitVec.ofNat 64 (curPtr + 32 * (m + 1)) ∧
      s1.getReg .x12 = BitVec.ofNat 64 (curPtr + 32 * qIters) ∧
      s1.getReg .x13 = BitVec.ofNat 64 (prevPtr + 32 * (m + 1)) ∧
      s1.getReg .x6 = BitVec.ofNat 64 (prevPtr + 32 * (m + 1) - 8 * wotsGrpB g) ∧
      s1.getReg .x10 = BitVec.ofNat 64 (dp0Win (wotsGrpW g) (wotsGrpB g) (i - 1) (4 * (m + 1) - 1)) ∧
      s1.getReg .x29 = BitVec.ofNat 64 (dp0At (wotsGrpW g) (wotsGrpB g) (i - 1) (4 * (m + 1)) (wotsGrpW g)) ∧
      s1.getReg .x30 = BitVec.ofNat 64 (dp0At (wotsGrpW g) (wotsGrpB g) (i - 1) (4 * (m + 1) + 1) (wotsGrpW g)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x13, .x28, .x29, .x30] s s1 ∧
      MemEqOutside [(curPtr + 32 * m, curPtr + 32 * (m + 1))] s s1 ∧
      (∀ off < 4, s1.getMem (BitVec.ofNat 64 (curPtr + 8 * (4 * m + off))) =
        BitVec.ofNat 64 (dpCnt (wotsGrpW g) (wotsGrpB g) i 0 (4 * m + off))) := by
  set w := wotsGrpW g
  set b := wotsGrpB g
  have hwb : 2 ≤ w ∧ b = w - 2 := by
    by_cases hg : g = 0 <;> simp [w, b, wotsGrpW, wotsGrpB, hg]
  have hgeom : 0x40000 ≤ prevPtr - 8 * w ∧ prevPtr + 8 * wotsGrpQMax g ≤ curPtr ∧
      curPtr + 8 * wotsGrpQMax g ≤ 0x60000 ∧ prevPtr % 8 = 0 ∧ curPtr % 8 = 0 ∧ 8 * b ≤ prevPtr := by
    subst hprevPtr hcurPtr
    by_cases hg : g = 0 <;> simp only [wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad, wotsGrpStride,
      wotsGrpQMax, wotsGrpH, wotsGrpW, wotsGrpB, w, b, hg, ↓reduceIte] at hi1 hi2 ⊢ <;> omega
  have hi_succ : i - 1 + 1 = i := by omega
  have hstep0 := dp0Win_step_bv w b (i - 1) (4 * m) hwb.1 hwb.2
  have hstep1 := dp0Win_step_bv w b (i - 1) (4 * m + 1) hwb.1 hwb.2
  have hstep2 := dp0Win_step_bv w b (i - 1) (4 * m + 2) hwb.1 hwb.2
  have hstep3 := dp0Win_step_bv w b (i - 1) (4 * m + 3) hwb.1 hwb.2
  rw [hi_succ] at hstep0 hstep1 hstep2 hstep3
  have hprev0 : (if 4 * m = 0 then 0 else dp0Win w b (i - 1) (4 * m - 1)) =
      (if m = 0 then 0 else dp0Win w b (i - 1) (4 * m - 1)) := by
    by_cases hm0 : m = 0 <;> simp [hm0]
  rw [hprev0] at hstep0
  have hsh2 : dp0At w b (i - 1) (4 * m + 2) w = dp0At w b (i - 1) (4 * m) b := by
    unfold dp0At; by_cases h : b ≤ 4 * m
    · rw [if_pos (by omega), if_pos h, show 4 * m + 2 - w = 4 * m - b by omega]
    · rw [if_neg (by omega), if_neg h]
  have hsh3 : dp0At w b (i - 1) (4 * m + 3) w = dp0At w b (i - 1) (4 * m + 1) b := by
    unfold dp0At; by_cases h : b ≤ 4 * m + 1
    · rw [if_pos (by omega), if_pos h, show 4 * m + 3 - w = 4 * m + 1 - b by omega]
    · rw [if_neg (by omega), if_neg h]
  have hsh4 : dp0At w b (i - 1) (4 * (m + 1)) w = dp0At w b (i - 1) (4 * m + 2) b := by
    unfold dp0At; by_cases h : b ≤ 4 * m + 2
    · rw [if_pos (by omega), if_pos h, show 4 * (m + 1) - w = 4 * m + 2 - b by omega]
    · rw [if_neg (by omega), if_neg h]
  have hsh5 : dp0At w b (i - 1) (4 * (m + 1) + 1) w = dp0At w b (i - 1) (4 * m + 3) b := by
    unfold dp0At; by_cases h : b ≤ 4 * m + 3
    · rw [if_pos (by omega), if_pos h, show 4 * (m + 1) + 1 - w = 4 * m + 3 - b by omega]
    · rw [if_neg (by omega), if_neg h]
  have hread_p : ∀ off < 4,
      s.getMem (BitVec.ofNat 64 (prevPtr + 32 * m) + BitVec.ofNat 64 (8 * off)) =
        BitVec.ofNat 64 (dpCnt w b (i - 1) 0 (4 * m + off)) := by
    intro off hoff
    rw [← BitVec.ofNat_add, show prevPtr + 32 * m + 8 * off = prevPtr + 8 * (4 * m + off) by omega]
    exact hprev (4 * m + off) (by omega)
  have hread_pb : ∀ off < 4,
      s.getMem (BitVec.ofNat 64 (prevPtr + 32 * m - 8 * b) + BitVec.ofNat 64 (8 * off)) =
        BitVec.ofNat 64 (dp0At w b (i - 1) (4 * m + off) b) := by
    intro off hoff
    rw [← BitVec.ofNat_add]; unfold dp0At
    by_cases hle : b ≤ 4 * m + off
    · rw [if_pos hle, show prevPtr + 32 * m - 8 * b + 8 * off = prevPtr + 8 * (4 * m + off - b) by omega]
      exact hprev (4 * m + off - b) (by omega)
    · rw [if_neg hle, show prevPtr + 32 * m - 8 * b + 8 * off = prevPtr - 8 * (b - (4 * m + off)) by omega]
      exact hpad (b - (4 * m + off)) (by omega) (by omega)
  -- Sub-block 0 -> opaque c1
  obtain ⟨c1, hst0, hc1_pc, hc1_reg, hc1_x10, hc1_x7, hc1_mem_out, hc1_wr0⟩ :
      ∃ c1, Steps image s 6 6 c1 ∧
        c1.pc = base + BitVec.ofNat 64 (4 * 62) ∧
        RegsPreserved [.x5, .x7, .x10, .x29] s c1 ∧
        c1.getReg .x10 = BitVec.ofNat 64 (dp0Win w b (i - 1) (4 * m)) ∧
        c1.getReg .x7 = BitVec.ofNat 64 (dp0At w b (i - 1) (4 * m) b) ∧
        MemEqOutside [(curPtr + 32 * m, curPtr + 32 * m + 8)] s c1 ∧
        c1.getMem (BitVec.ofNat 64 (curPtr + 8 * (4 * m))) = BitVec.ofNat 64 (dpCnt w b i 0 (4 * m)) := by
    have hobl0 : wbdSymCell0.res.obligs s := by
      simp only [Result.obligs, wbdSymCell0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx13, hx6, hx11, BitVec.add_zero, and_true, true_and]
      exact ⟨accessValid_wbdAddr (curPtr + 32 * m) (by omega) (by omega),
             accessValid_wbdAddr (prevPtr + 32 * m - 8 * b) (by omega) (by omega),
             accessValid_wbdAddr (prevPtr + 32 * m) (by omega) (by omega)⟩
    have hst := symRun_reloc wbdSymCell0 wbdIndepCell0 hsub0 s hpc hobl0
    refine ⟨_, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved wbdPresCell0 s _, ?_, ?_, ?_, ?_⟩
    · simp only [SymState.toState_pc, wbdSymCell0.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 56)) 24#64
    · simp only [SymState.toState_getReg, wbdSymCell0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hx10, hx13, hx29, BitVec.add_zero]
      have hp0 := hread_p 0 (by omega); simp only [Nat.mul_zero, BitVec.add_zero, Nat.add_zero] at hp0; rw [hp0]; exact hstep0.1
    · simp only [SymState.toState_getReg, wbdSymCell0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hx6, BitVec.add_zero]
      have hpb0 := hread_pb 0 (by omega); simp only [Nat.mul_zero, BitVec.add_zero, Nat.add_zero] at hpb0; exact hpb0
    · apply SymState.memEqOutside s _
      intro kv hkv a ha
      simp only [wbdSymCell0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hx11, BitVec.add_zero]
      intro heq; subst heq
      have h1 := ha (curPtr + 32 * m, curPtr + 32 * m + 8) (by simp)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
    · rw [show curPtr + 8 * (4 * m) = curPtr + 32 * m by omega]
      simp only [SymState.toState_getMem, wbdSymCell0.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx10, hx11, hx13, hx6, hx29, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
      have hp0 := hread_p 0 (by omega); simp only [Nat.mul_zero, BitVec.add_zero, Nat.add_zero] at hp0
      have hpb0 := hread_pb 0 (by omega); simp only [Nat.mul_zero, BitVec.add_zero, Nat.add_zero] at hpb0
      rw [hp0, hpb0, hstep0.1]; exact hstep0.2
  have hc1_x11 : c1.getReg .x11 = BitVec.ofNat 64 (curPtr + 32 * m) := (hc1_reg .x11 (by decide)).trans hx11
  have hc1_x13 : c1.getReg .x13 = BitVec.ofNat 64 (prevPtr + 32 * m) := (hc1_reg .x13 (by decide)).trans hx13
  have hc1_x6  : c1.getReg .x6  = BitVec.ofNat 64 (prevPtr + 32 * m - 8 * b) := (hc1_reg .x6 (by decide)).trans hx6
  have hc1_x30 : c1.getReg .x30 = BitVec.ofNat 64 (dp0At w b (i - 1) (4 * m + 1) w) := (hc1_reg .x30 (by decide)).trans hx30
  have hc1_p1 : c1.getMem (BitVec.ofNat 64 (prevPtr + 32 * m) + 8#64) =
      BitVec.ofNat 64 (dpCnt w b (i - 1) 0 (4 * m + 1)) := by
    rw [hc1_mem_out _ (by intro r hr; simp at hr; subst hr
                          rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hread_p 1 (by omega)
  have hc1_pb1 : c1.getMem (BitVec.ofNat 64 (prevPtr + 32 * m - 8 * b) + 8#64) =
      BitVec.ofNat 64 (dp0At w b (i - 1) (4 * m + 1) b) := by
    rw [hc1_mem_out _ (by intro r hr; simp at hr; subst hr
                          rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hread_pb 1 (by omega)
  -- Sub-block 1 -> opaque c2
  obtain ⟨c2, hst1, hc2_pc, hc2_reg', hc2_x10, hc2_x28, hc2_mem_out, hc2_wr1⟩ :
      ∃ c2, Steps image c1 6 6 c2 ∧
        c2.pc = base + BitVec.ofNat 64 (4 * 68) ∧
        RegsPreserved [.x5, .x10, .x28, .x30] c1 c2 ∧
        c2.getReg .x10 = BitVec.ofNat 64 (dp0Win w b (i - 1) (4 * m + 1)) ∧
        c2.getReg .x28 = BitVec.ofNat 64 (dp0At w b (i - 1) (4 * m + 1) b) ∧
        MemEqOutside [(curPtr + 32 * m + 8, curPtr + 32 * m + 16)] c1 c2 ∧
        c2.getMem (BitVec.ofNat 64 (curPtr + 8 * (4 * m + 1))) = BitVec.ofNat 64 (dpCnt w b i 0 (4 * m + 1)) := by
    have hobl1 : wbdSymCell1.res.obligs c1 := by
      simp only [Result.obligs, wbdSymCell1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hc1_x13, hc1_x6, hc1_x11, ← BitVec.ofNat_add, and_true, true_and]
      exact ⟨accessValid_wbdAddr (curPtr + 32 * m + 8) (by omega) (by omega),
             accessValid_wbdAddr (prevPtr + 32 * m - 8 * b + 8) (by omega) (by omega),
             accessValid_wbdAddr (prevPtr + 32 * m + 8) (by omega) (by omega)⟩
    have hst := symRun_reloc wbdSymCell1 wbdIndepCell1 hsub1 c1 hc1_pc hobl1
    refine ⟨_, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved wbdPresCell1 c1 _, ?_, ?_, ?_, ?_⟩
    · simp only [SymState.toState_pc, wbdSymCell1.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 62)) 24#64
    · simp only [SymState.toState_getReg, wbdSymCell1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hc1_x10, hc1_x13, hc1_x30, hc1_p1]
      simpa using hstep1.1
    · simp only [SymState.toState_getReg, wbdSymCell1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hc1_x6, hc1_pb1]
    · apply SymState.memEqOutside c1 _
      intro kv hkv a ha
      simp only [wbdSymCell1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hc1_x11, ← BitVec.ofNat_add]
      intro heq; subst heq
      have h1 := ha (curPtr + 32 * m + 8, curPtr + 32 * m + 16) (by simp)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
    · rw [show curPtr + 8 * (4 * m + 1) = curPtr + 32 * m + 8 by omega]
      simp only [SymState.toState_getMem, wbdSymCell1.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hc1_x10, hc1_x11, hc1_x13, hc1_x6, hc1_x30, hc1_p1, hc1_pb1]
      rw [← BitVec.ofNat_add]; simp only [beq_self_eq_true, ↓reduceIte]
      have h1 := hstep1.1; simp only [show 4 * m + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel] at h1
      rw [h1]; exact hstep1.2
  have hc2_x11 : c2.getReg .x11 = BitVec.ofNat 64 (curPtr + 32 * m) := (hc2_reg' .x11 (by decide)).trans hc1_x11
  have hc2_x13 : c2.getReg .x13 = BitVec.ofNat 64 (prevPtr + 32 * m) := (hc2_reg' .x13 (by decide)).trans hc1_x13
  have hc2_x6  : c2.getReg .x6  = BitVec.ofNat 64 (prevPtr + 32 * m - 8 * b) := (hc2_reg' .x6 (by decide)).trans hc1_x6
  have hc2_x7  : c2.getReg .x7  = BitVec.ofNat 64 (dp0At w b (i - 1) (4 * m + 2) w) :=
    (hc2_reg' .x7 (by decide)).trans (hc1_x7.trans (by rw [hsh2]))
  have hc2_p2 : c2.getMem (BitVec.ofNat 64 (prevPtr + 32 * m) + 16#64) =
      BitVec.ofNat 64 (dpCnt w b (i - 1) 0 (4 * m + 2)) := by
    rw [hc2_mem_out _ (by intro r hr; simp at hr; subst hr
                          rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega),
        hc1_mem_out _ (by intro r hr; simp at hr; subst hr
                          rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hread_p 2 (by omega)
  have hc2_pb2 : c2.getMem (BitVec.ofNat 64 (prevPtr + 32 * m - 8 * b) + 16#64) =
      BitVec.ofNat 64 (dp0At w b (i - 1) (4 * m + 2) b) := by
    rw [hc2_mem_out _ (by intro r hr; simp at hr; subst hr
                          rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega),
        hc1_mem_out _ (by intro r hr; simp at hr; subst hr
                          rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hread_pb 2 (by omega)
  -- Sub-block 2 -> opaque c3
  obtain ⟨c3, hst2, hc3_pc, hc3_reg', hc3_x10, hc3_x29, hc3_mem_out, hc3_wr2⟩ :
      ∃ c3, Steps image c2 6 6 c3 ∧
        c3.pc = base + BitVec.ofNat 64 (4 * 74) ∧
        RegsPreserved [.x5, .x7, .x10, .x29] c2 c3 ∧
        c3.getReg .x10 = BitVec.ofNat 64 (dp0Win w b (i - 1) (4 * m + 2)) ∧
        c3.getReg .x29 = BitVec.ofNat 64 (dp0At w b (i - 1) (4 * (m + 1)) w) ∧
        MemEqOutside [(curPtr + 32 * m + 16, curPtr + 32 * m + 24)] c2 c3 ∧
        c3.getMem (BitVec.ofNat 64 (curPtr + 8 * (4 * m + 2))) = BitVec.ofNat 64 (dpCnt w b i 0 (4 * m + 2)) := by
    have hobl2 : wbdSymCell2.res.obligs c2 := by
      simp only [Result.obligs, wbdSymCell2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hc2_x13, hc2_x6, hc2_x11, ← BitVec.ofNat_add, and_true, true_and]
      exact ⟨accessValid_wbdAddr (curPtr + 32 * m + 16) (by omega) (by omega),
             accessValid_wbdAddr (prevPtr + 32 * m - 8 * b + 16) (by omega) (by omega),
             accessValid_wbdAddr (prevPtr + 32 * m + 16) (by omega) (by omega)⟩
    have hst := symRun_reloc wbdSymCell2 wbdIndepCell2 hsub2 c2 hc2_pc hobl2
    refine ⟨_, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved wbdPresCell2 c2 _, ?_, ?_, ?_, ?_⟩
    · simp only [SymState.toState_pc, wbdSymCell2.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 68)) 24#64
    · simp only [SymState.toState_getReg, wbdSymCell2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hc2_x10, hc2_x13, hc2_x7, hc2_p2]
      have h2 := hstep2.1; simp only [show 4 * m + 2 ≠ 0 by omega, ↓reduceIte,
        show 4 * m + 2 - 1 = 4 * m + 1 by omega] at h2
      exact h2
    · simp only [SymState.toState_getReg, wbdSymCell2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hc2_x6, hc2_pb2, hsh4]
    · apply SymState.memEqOutside c2 _
      intro kv hkv a ha
      simp only [wbdSymCell2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hc2_x11, ← BitVec.ofNat_add]
      intro heq; subst heq
      have h1 := ha (curPtr + 32 * m + 16, curPtr + 32 * m + 24) (by simp)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
    · rw [show curPtr + 8 * (4 * m + 2) = curPtr + 32 * m + 16 by omega]
      simp only [SymState.toState_getMem, wbdSymCell2.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hc2_x10, hc2_x11, hc2_x13, hc2_x6, hc2_x7, hc2_p2, hc2_pb2]
      rw [← BitVec.ofNat_add]; simp only [beq_self_eq_true, ↓reduceIte]
      have h2 := hstep2.1; simp only [show 4 * m + 2 ≠ 0 by omega, ↓reduceIte,
        show 4 * m + 2 - 1 = 4 * m + 1 by omega] at h2
      rw [h2]; exact hstep2.2
  have hc3_x11 : c3.getReg .x11 = BitVec.ofNat 64 (curPtr + 32 * m) := (hc3_reg' .x11 (by decide)).trans hc2_x11
  have hc3_x12 : c3.getReg .x12 = BitVec.ofNat 64 (curPtr + 32 * qIters) :=
    (hc3_reg' .x12 (by decide)).trans ((hc2_reg' .x12 (by decide)).trans ((hc1_reg .x12 (by decide)).trans hx12))
  have hc3_x13 : c3.getReg .x13 = BitVec.ofNat 64 (prevPtr + 32 * m) := (hc3_reg' .x13 (by decide)).trans hc2_x13
  have hc3_x6  : c3.getReg .x6  = BitVec.ofNat 64 (prevPtr + 32 * m - 8 * b) := (hc3_reg' .x6 (by decide)).trans hc2_x6
  have hc3_x28 : c3.getReg .x28 = BitVec.ofNat 64 (dp0At w b (i - 1) (4 * m + 3) w) :=
    (hc3_reg' .x28 (by decide)).trans (hc2_x28.trans (by rw [hsh3]))
  have hc3_p3 : c3.getMem (BitVec.ofNat 64 (prevPtr + 32 * m) + 24#64) =
      BitVec.ofNat 64 (dpCnt w b (i - 1) 0 (4 * m + 3)) := by
    rw [hc3_mem_out _ (by intro r hr; simp at hr; subst hr
                          rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega),
        hc2_mem_out _ (by intro r hr; simp at hr; subst hr
                          rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega),
        hc1_mem_out _ (by intro r hr; simp at hr; subst hr
                          rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hread_p 3 (by omega)
  have hc3_pb3 : c3.getMem (BitVec.ofNat 64 (prevPtr + 32 * m - 8 * b) + 24#64) =
      BitVec.ofNat 64 (dp0At w b (i - 1) (4 * m + 3) b) := by
    rw [hc3_mem_out _ (by intro r hr; simp at hr; subst hr
                          rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega),
        hc2_mem_out _ (by intro r hr; simp at hr; subst hr
                          rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega),
        hc1_mem_out _ (by intro r hr; simp at hr; subst hr
                          rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hread_pb 3 (by omega)
  -- Sub-block 3 -> opaque s1
  have hobl3 : wbdSymCell3.res.obligs c3 := by
    simp only [Result.obligs, wbdSymCell3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hc3_x13, hc3_x6, hc3_x11, ← BitVec.ofNat_add, and_true, true_and]
    exact ⟨accessValid_wbdAddr (curPtr + 32 * m + 24) (by omega) (by omega),
           accessValid_wbdAddr (prevPtr + 32 * m - 8 * b + 24) (by omega) (by omega),
           accessValid_wbdAddr (prevPtr + 32 * m + 24) (by omega) (by omega)⟩
  have hst3 := symRun_reloc wbdSymCell3 wbdIndepCell3 hsub3 c3 hc3_pc hobl3
  set s1 := wbdSymCell3.res.st.toState c3
    (wbdSymCell3.res.pc.eval c3 + (base + BitVec.ofNat 64 (4 * 74) - 0x1000#64))
  have hs1_reg3 : RegsPreserved [.x5, .x6, .x10, .x11, .x13, .x28, .x30] c3 s1 :=
    SymState.regsPreserved wbdPresCell3 c3 _
  have hs1_reg : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x13, .x28, .x29, .x30] s s1 := by
    intro r hr
    have h0 : r ∉ ([.x5, .x7, .x10, .x29] : List Reg) := by cases r <;> first | exact absurd hr (by decide) | decide
    have h1 : r ∉ ([.x5, .x10, .x28, .x30] : List Reg) := by cases r <;> first | exact absurd hr (by decide) | decide
    have h3 : r ∉ ([.x5, .x6, .x10, .x11, .x13, .x28, .x30] : List Reg) := by cases r <;> first | exact absurd hr (by decide) | decide
    exact (hs1_reg3 r h3).trans ((hc3_reg' r h0).trans ((hc2_reg' r h1).trans (hc1_reg r h0)))
  have hs1_mem_out3 : MemEqOutside [(curPtr + 32 * m + 24, curPtr + 32 * (m + 1))] c3 s1 := by
    apply SymState.memEqOutside c3 _
    intro kv hkv a ha
    simp only [wbdSymCell3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hc3_x11, ← BitVec.ofNat_add]
    intro heq; subst heq
    have h1 := ha (curPtr + 32 * m + 24, curPtr + 32 * (m + 1)) (by simp)
    rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
  have hs1_mem_out : MemEqOutside [(curPtr + 32 * m, curPtr + 32 * (m + 1))] s s1 := by
    intro a ha
    have h1 := ha (curPtr + 32 * m, curPtr + 32 * (m + 1)) (by simp)
    rw [hs1_mem_out3 a (by intro r hr; simp at hr; subst hr; omega),
        hc3_mem_out a (by intro r hr; simp at hr; subst hr; omega),
        hc2_mem_out a (by intro r hr; simp at hr; subst hr; omega),
        hc1_mem_out a (by intro r hr; simp at hr; subst hr; omega)]
  have hs1_wr3 : s1.getMem (BitVec.ofNat 64 (curPtr + 8 * (4 * m + 3))) =
      BitVec.ofNat 64 (dpCnt w b i 0 (4 * m + 3)) := by
    rw [show curPtr + 8 * (4 * m + 3) = curPtr + 32 * m + 24 by omega]
    simp only [s1, SymState.toState_getMem, wbdSymCell3.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hc3_x10, hc3_x11, hc3_x13, hc3_x6, hc3_x28, hc3_p3, hc3_pb3]
    rw [← BitVec.ofNat_add]; simp only [beq_self_eq_true, ↓reduceIte]
    have h3 := hstep3.1; simp only [show 4 * m + 3 ≠ 0 by omega, ↓reduceIte,
      show 4 * m + 3 - 1 = 4 * m + 2 by omega] at h3
    rw [h3]; exact hstep3.2
  have hult_iff : BitVec.ult (c3.getReg .x11 + 32#64) (c3.getReg .x12) = decide (m + 1 < qIters) := by
    rw [hc3_x11, hc3_x12, ← BitVec.ofNat_add, bv_ult_eq,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h : m + 1 < qIters <;> simp [h] <;> omega
  have hs1_pc : s1.pc = if m + 1 < qIters then base + BitVec.ofNat 64 (4 * 56) else base + BitVec.ofNat 64 (4 * 84) := by
    simp only [s1, SymState.toState_pc, wbdSymCell3.res, E.eval, BinOp.eval, CmpOp.eval, hult_iff]
    by_cases h : m + 1 < qIters
    · simp only [h, decide_true, ↓reduceIte]
      have h1 : (0x0fb8#64 : Word) = 0x1000#64 + (-72#64) := by decide
      rw [h1]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 74)) (-72#64)
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 74)) 40#64
  refine ⟨s1, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl, hs1_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hs1_reg, hs1_mem_out, ?_⟩
  · simp only [s1, SymState.toState_getReg, wbdSymCell3.res, RegFile.get, E.eval, BinOp.eval, hc3_x11]
    rw [← BitVec.ofNat_add, show curPtr + 32 * m + 32 = curPtr + 32 * (m + 1) by omega]
  · exact (hs1_reg3 .x12 (by decide)).trans hc3_x12
  · simp only [s1, SymState.toState_getReg, wbdSymCell3.res, RegFile.get, E.eval, BinOp.eval, hc3_x13]
    rw [← BitVec.ofNat_add, show prevPtr + 32 * m + 32 = prevPtr + 32 * (m + 1) by omega]
  · simp only [s1, SymState.toState_getReg, wbdSymCell3.res, RegFile.get, E.eval, BinOp.eval, hc3_x6]
    rw [← BitVec.ofNat_add, show prevPtr + 32 * m - 8 * b + 32 = prevPtr + 32 * (m + 1) - 8 * b by omega]
  · rw [show 4 * (m + 1) - 1 = 4 * m + 3 by omega]
    simp only [s1, SymState.toState_getReg, wbdSymCell3.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hc3_x10, hc3_x13, hc3_x28, hc3_p3]
    have h3 := hstep3.1; simp only [show 4 * m + 3 ≠ 0 by omega, ↓reduceIte,
      show 4 * m + 3 - 1 = 4 * m + 2 by omega] at h3
    exact h3
  · exact (hs1_reg3 .x29 (by decide)).trans hc3_x29
  · simp only [s1, SymState.toState_getReg, wbdSymCell3.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hc3_x6, hc3_pb3, hsh5]
  · intro off hoff
    rcases (by omega : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3) with rfl | rfl | rfl | rfl
    · rw [hs1_mem_out3 _ (by intro r hr; simp at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          hc3_mem_out _ (by intro r hr; simp at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          hc2_mem_out _ (by intro r hr; simp at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      simpa using hc1_wr0
    · rw [hs1_mem_out3 _ (by intro r hr; simp at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          hc3_mem_out _ (by intro r hr; simp at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hc2_wr1
    · rw [hs1_mem_out3 _ (by intro r hr; simp at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hc3_wr2
    · exact hs1_wr3

private theorem wbd_cell_loop {image : Image} {base : Word}
    (hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 56)) wbdBlkCell0)
    (hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 62)) wbdBlkCell1)
    (hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 68)) wbdBlkCell2)
    (hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 74)) wbdBlkCell3)
    (g : Nat) (i : Nat) (hi1 : 2 ≤ i) (hi2 : i ≤ wotsGrpH g)
    (qIters : Nat) (hqIters : 4 * qIters ≤ wotsGrpQMax g)
    (prevPtr curPtr : Nat)
    (hprevPtr : prevPtr = wotsGrpDpPtr g + (i - 1) * wotsGrpStride g)
    (hcurPtr : curPtr = wotsGrpDpPtr g + i * wotsGrpStride g) :
    ∀ rem m (s : MachineState),
      rem + m = qIters → 0 < rem →
      s.pc = base + BitVec.ofNat 64 (4 * 56) →
      s.getReg .x11 = BitVec.ofNat 64 (curPtr + 32 * m) →
      s.getReg .x12 = BitVec.ofNat 64 (curPtr + 32 * qIters) →
      s.getReg .x13 = BitVec.ofNat 64 (prevPtr + 32 * m) →
      s.getReg .x6 = BitVec.ofNat 64 (prevPtr + 32 * m - 8 * wotsGrpB g) →
      s.getReg .x10 = BitVec.ofNat 64 (if m = 0 then 0 else dp0Win (wotsGrpW g) (wotsGrpB g) (i - 1) (4 * m - 1)) →
      s.getReg .x29 = BitVec.ofNat 64 (dp0At (wotsGrpW g) (wotsGrpB g) (i - 1) (4 * m) (wotsGrpW g)) →
      s.getReg .x30 = BitVec.ofNat 64 (dp0At (wotsGrpW g) (wotsGrpB g) (i - 1) (4 * m + 1) (wotsGrpW g)) →
      (∀ u < wotsGrpQMax g, s.getMem (BitVec.ofNat 64 (prevPtr + 8 * u)) =
        BitVec.ofNat 64 (dpCnt (wotsGrpW g) (wotsGrpB g) (i - 1) 0 u)) →
      (∀ neg, 1 ≤ neg → neg ≤ wotsGrpW g →
        s.getMem (BitVec.ofNat 64 (prevPtr - 8 * neg)) = 0#64) →
      ∃ t, Steps image s (28 * rem) (28 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 84) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x13, .x28, .x29, .x30] s t ∧
        MemEqOutside [(curPtr + 32 * m, curPtr + 32 * qIters)] s t ∧
        (∀ u, 4 * m ≤ u → u < 4 * qIters →
          t.getMem (BitVec.ofNat 64 (curPtr + 8 * u)) =
            BitVec.ofNat 64 (dpCnt (wotsGrpW g) (wotsGrpB g) i 0 u)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h0; omega
  | succ rem ih =>
    intro m s hrm _ hpc hx11 hx12 hx13 hx6 hx10 hx29 hx30 hprev hpad
    have hgeom : prevPtr + 8 * wotsGrpQMax g ≤ curPtr ∧ curPtr + 8 * wotsGrpQMax g ≤ 0x60000 := by
      subst hprevPtr hcurPtr
      by_cases hg : g = 0 <;> simp only [wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad, wotsGrpStride,
        wotsGrpQMax, wotsGrpH, hg, ↓reduceIte] at hi1 hi2 ⊢ <;> omega
    obtain ⟨s1, hst1, hs1_pc, hs1_x11, hs1_x12, hs1_x13, hs1_x6, hs1_x10, hs1_x29, hs1_x30,
        hs1_reg, hs1_mem_out, hs1_wr⟩ :=
      wbd_cell_one hsub0 hsub1 hsub2 hsub3 g i qIters m prevPtr curPtr hi1 hi2 hqIters (by omega)
        hprevPtr hcurPtr s hpc hx11 hx12 hx13 hx6 hx10 hx29 hx30 hprev hpad
    cases rem with
    | zero =>
      have hqm : qIters = m + 1 := by omega
      rw [if_neg (by omega)] at hs1_pc
      refine ⟨s1, by simpa using hst1, hs1_pc, hs1_reg, by simpa [hqm] using hs1_mem_out, ?_⟩
      intro u hu1 hu2
      have := hs1_wr (u - 4 * m) (by omega)
      simpa [show 4 * m + (u - 4 * m) = u by omega] using this
    | succ rem' =>
      rw [if_pos (by omega)] at hs1_pc
      have hprev1 : ∀ u < wotsGrpQMax g, s1.getMem (BitVec.ofNat 64 (prevPtr + 8 * u)) =
          BitVec.ofNat 64 (dpCnt (wotsGrpW g) (wotsGrpB g) (i - 1) 0 u) := by
        intro u hu
        rw [hs1_mem_out _ (by intro r hr; simp at hr; subst hr
                              rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact hprev u hu
      have hpad1 : ∀ neg, 1 ≤ neg → neg ≤ wotsGrpW g → s1.getMem (BitVec.ofNat 64 (prevPtr - 8 * neg)) = 0#64 := by
        intro neg hn1 hn2
        rw [hs1_mem_out _ (by intro r hr; simp at hr; subst hr
                              rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact hpad neg hn1 hn2
      obtain ⟨t, hst2, htpc, htreg, htmem, htwr⟩ := ih (m + 1) s1 (by omega) (by omega) hs1_pc
        hs1_x11 hs1_x12 hs1_x13 hs1_x6 (by simpa using hs1_x10) hs1_x29 hs1_x30 hprev1 hpad1
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega),
        htpc, hs1_reg.trans htreg (fun _ h => h) (fun _ h => h), ?_, ?_⟩
      · intro a ha
        have h1 := ha (curPtr + 32 * m, curPtr + 32 * qIters) (by simp)
        rw [htmem a (by intro r hr; simp at hr; subst hr; omega),
            hs1_mem_out a (by intro r hr; simp at hr; subst hr; omega)]
      · intro u hu1 hu2
        by_cases hlt : u < 4 * (m + 1)
        · rw [htmem (BitVec.ofNat 64 (curPtr + 8 * u)) (by
            intro r hr; simp at hr; subst hr
            rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          have := hs1_wr (u - 4 * m) (by omega)
          simpa [show 4 * m + (u - 4 * m) = u by omega] using this
        · exact htwr u (by omega) hu2

/-- Outer row loop (`wbd_row`, words `42..86`) computing rows `i .. H` of `dp0`. -/
private theorem wbd_rows_loop {image : Image} {base : Word}
    (hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) wbdBlkRowPre)
    (hsubCap : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) wbdBlkRowCap)
    (hsubSet : CodeAt image (base + BitVec.ofNat 64 (4 * 46)) wbdBlkRowSetup)
    (hsubC0 : CodeAt image (base + BitVec.ofNat 64 (4 * 56)) wbdBlkCell0)
    (hsubC1 : CodeAt image (base + BitVec.ofNat 64 (4 * 62)) wbdBlkCell1)
    (hsubC2 : CodeAt image (base + BitVec.ofNat 64 (4 * 68)) wbdBlkCell2)
    (hsubC3 : CodeAt image (base + BitVec.ofNat 64 (4 * 74)) wbdBlkCell3)
    (hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 84)) wbdBlkRowPost)
    (g : Nat) :
    ∀ rem i (s : MachineState),
      2 ≤ i → i + rem = wotsGrpH g + 1 → 0 < rem →
      s.pc = base + BitVec.ofNat 64 (4 * 42) →
      s.getReg .x8 = BitVec.ofNat 64 (wotsGrpH g) →
      s.getReg .x9 = BitVec.ofNat 64 (wotsGrpW g) →
      s.getReg .x18 = BitVec.ofNat 64 (wotsGrpV g) →
      s.getReg .x19 = BitVec.ofNat 64 (wotsGrpDpPtr g) →
      s.getReg .x20 = BitVec.ofNat 64 (wotsGrpStride g) →
      s.getReg .x15 = BitVec.ofNat 64 i →
      s.getReg .x16 = BitVec.ofNat 64 (wotsGrpDpPtr g + (i - 1) * wotsGrpStride g) →
      s.getReg .x17 = BitVec.ofNat 64 (8 * wotsGrpB g) →
      s.getReg .x31 = BitVec.ofNat 64 (wotsGrpH g + 1) →
      (∀ r < i, ∀ u < wotsGrpQMax g,
        s.getMem (BitVec.ofNat 64 (wotsGrpDpPtr g + r * wotsGrpStride g + 8 * u)) =
          BitVec.ofNat 64 (dpCnt (wotsGrpW g) (wotsGrpB g) r 0 u)) →
      (∀ r ≤ wotsGrpH g, ∀ neg, 1 ≤ neg → neg ≤ wotsGrpW g →
        s.getMem (BitVec.ofNat 64 (wotsGrpDpPtr g + r * wotsGrpStride g - 8 * neg)) = 0#64) →
      (∀ r, i ≤ r → r ≤ wotsGrpH g → ∀ u < wotsGrpQMax g,
        s.getMem (BitVec.ofNat 64 (wotsGrpDpPtr g + r * wotsGrpStride g + 8 * u)) = 0#64) →
      ∃ t, Steps image s (wbdRowsSteps (wotsGrpW g) (wotsGrpV g) i rem)
          (wbdRowsCycles (wotsGrpW g) (wotsGrpV g) i rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 87) ∧
        t.getReg .x16 = BitVec.ofNat 64 (wotsGrpDpPtr g + wotsGrpH g * wotsGrpStride g) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29, .x30] s t ∧
        MemEqOutside [(wotsGrpDpPtr g + i * wotsGrpStride g, wotsGrpDpBase g + (wotsGrpH g + 1) * wotsGrpStride g)] s t ∧
        (∀ r ≤ wotsGrpH g, ∀ u < wotsGrpQMax g,
          t.getMem (BitVec.ofNat 64 (wotsGrpDpPtr g + r * wotsGrpStride g + 8 * u)) =
            BitVec.ofNat 64 (dpCnt (wotsGrpW g) (wotsGrpB g) r 0 u)) ∧
        (∀ r ≤ wotsGrpH g, ∀ neg, 1 ≤ neg → neg ≤ wotsGrpW g →
          t.getMem (BitVec.ofNat 64 (wotsGrpDpPtr g + r * wotsGrpStride g - 8 * neg)) = 0#64) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h0; omega
  | succ rem ih =>
    intro i s hi2 hrem _ hpc hx8 hx9 hx18 hx19 hx20 hx15 hx16 hx17 hx31 hdone hpad hzero
    set H := wotsGrpH g; set w := wotsGrpW g; set b := wotsGrpB g; set V := wotsGrpV g
    set dpPtr := wotsGrpDpPtr g; set stride := wotsGrpStride g; set qMax := wotsGrpQMax g
    have hpar : H ≤ 11 ∧ w ≤ 65 ∧ 2 ≤ w ∧ b = w - 2 ∧ V ≤ 528 ∧
        0x40000 ≤ dpPtr - 8 * w ∧ dpPtr ≤ 0x51000 ∧ stride ≤ 5120 ∧ (H + 1) * stride ≤ 0x10000 ∧
        wotsGrpDpBase g + (H + 1) * stride ≤ 0x60000 ∧ dpPtr = wotsGrpDpBase g + 8 * w ∧
        8 * qMax + 8 * w ≤ stride ∧ qMax = ((V + 4) / 4) * 4 := by
      by_cases hg : g = 0 <;> simp only [H, w, b, V, dpPtr, stride, qMax, wotsGrpH, wotsGrpW, wotsGrpB,
        wotsGrpV, wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad, wotsGrpStride, wotsGrpQMax, hg, ↓reduceIte] <;> decide
    have hi1_le : (i - 1) * stride ≤ (H + 1) * stride := Nat.mul_le_mul_right _ (by omega)
    have hi_le : i * stride ≤ (H + 1) * stride := Nat.mul_le_mul_right _ (by omega)
    -- Phase 1: wbdBlkRowPre (+ optional wbdBlkRowCap) -> opaque s2
    obtain ⟨s2, hst2, hs2_pc, hs2_t0, hreg2, hmem2⟩ :
        ∃ s2, Steps image s (3 + if (w - 1) * i < V then 0 else 1)
            (6 + if (w - 1) * i < V then 0 else 1) s2 ∧
          s2.pc = base + BitVec.ofNat 64 (4 * 46) ∧
          s2.getReg .x5 = BitVec.ofNat 64 (min ((w - 1) * i) V) ∧
          RegsPreserved [.x5] s s2 ∧ (∀ a, s2.getMem a = s.getMem a) := by
      have hstPre := symRun_reloc wbdSymRowPre wbdIndepRowPre hsubPre s hpc trivial
      set s1 := wbdSymRowPre.res.st.toState s
        (wbdSymRowPre.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
      have hs1_t0 : s1.getReg .x5 = BitVec.ofNat 64 ((w - 1) * i) := by
        simp only [s1, SymState.toState_getReg, wbdSymRowPre.res, RegFile.get, E.eval, BinOp.eval, hx9, hx15]
        rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg,
          bv_ofNat_sub_nat (by omega : 1 ≤ w), ← BitVec.ofNat_mul]
      have hslt_iff : BitVec.slt (BitVec.ofNat 64 ((w - 1) * i)) (BitVec.ofNat 64 V) =
          decide ((w - 1) * i < V) := by
        rw [BitVec.slt_eq_decide]
        have hwi_lt : (w - 1) * i < 1000 := by
          have : (w - 1) * i ≤ 64 * 11 := Nat.mul_le_mul (by omega) (by omega); omega
        have h1 : (BitVec.ofNat 64 ((w - 1) * i)).toInt = (((w - 1) * i : Nat) : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega), if_pos (by omega)]
        have h2 : (BitVec.ofNat 64 V).toInt = (V : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega), if_pos (by omega)]
        rw [h1, h2]; by_cases h : (w - 1) * i < V <;> simp [h] <;> omega
      have hmul_eq : (s.getReg .x9 + 0xffffffffffffffff#64) * s.getReg .x15 = BitVec.ofNat 64 ((w - 1) * i) := by
        simpa [s1, SymState.toState_getReg, wbdSymRowPre.res, RegFile.get, E.eval, BinOp.eval] using hs1_t0
      have hs1_reg : RegsPreserved [.x5] s s1 := SymState.regsPreserved wbdPresRowPre s _
      have hs1_mem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wbdMemNilRowPre s _
      by_cases hlt : (w - 1) * i < V
      · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 46) := by
          simp only [s1, SymState.toState_pc, wbdSymRowPre.res, E.eval, BinOp.eval, CmpOp.eval,
            hmul_eq, hx18, hslt_iff, hlt, decide_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 42)) 16#64
        exact ⟨s1, Steps.of_eq hstPre (by change 3 = 3 + _; simp [hlt]) (by change 6 = 6 + _; simp [hlt]), hs1_pc,
          by rw [hs1_t0, Nat.min_eq_left (by omega)], hs1_reg, hs1_mem⟩
      · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 45) := by
          simp only [s1, SymState.toState_pc, wbdSymRowPre.res, E.eval, BinOp.eval, CmpOp.eval,
            hmul_eq, hx18, hslt_iff, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 42)) 12#64
        have hstCap := symRun_reloc wbdSymRowCap wbdIndepRowCap hsubCap s1 hs1_pc trivial
        set s2 := wbdSymRowCap.res.st.toState s1
          (wbdSymRowCap.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 45) - 0x1000#64))
        have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 46) := by
          simp only [s2, SymState.toState_pc, wbdSymRowCap.res, E.eval, BinOp.eval, CmpOp.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 45)) 4#64
        have hs2_t0 : s2.getReg .x5 = BitVec.ofNat 64 (min ((w - 1) * i) V) := by
          simp only [s2, SymState.toState_getReg, wbdSymRowCap.res, RegFile.get, E.eval, BinOp.eval,
            hs1_reg .x18 (by decide), hx18, BitVec.add_zero]
          rw [Nat.min_eq_right (by omega)]
        exact ⟨s2, Steps.of_eq (hstPre.trans hstCap) (by change 3 + 1 = 3 + _; simp [hlt]) (by change 6 + 1 = 6 + _; simp [hlt]), hs2_pc, hs2_t0,
          hs1_reg.trans (SymState.regsPreserved wbdPresRowCap s1 _) (fun _ h => h) (fun _ h => h),
          fun a => (SymState.memEq_of_nil wbdMemNilRowCap s1 _ a).trans (hs1_mem a)⟩
    set lim := min ((w - 1) * i) V
    set qIters := (lim + 4) / 4
    have hqIters_pos : 0 < qIters := by omega
    have hqIters_le : 4 * qIters ≤ qMax := by omega
    have hlim_lt : lim < 4 * qIters := by omega
    -- Phase 2: wbdBlkRowSetup -> opaque s3
    obtain ⟨s3, hstSet, hs3_pc, hs3_x11, hs3_x12, hs3_x13, hs3_x6, hs3_x10, hs3_x29, hs3_x30, hs3_reg, hs3_mem⟩ :
        ∃ s3, Steps image s2 10 10 s3 ∧
          s3.pc = base + BitVec.ofNat 64 (4 * 56) ∧
          s3.getReg .x11 = BitVec.ofNat 64 (dpPtr + i * stride + 32 * 0) ∧
          s3.getReg .x12 = BitVec.ofNat 64 (dpPtr + i * stride + 32 * qIters) ∧
          s3.getReg .x13 = BitVec.ofNat 64 (dpPtr + (i - 1) * stride + 32 * 0) ∧
          s3.getReg .x6 = BitVec.ofNat 64 (dpPtr + (i - 1) * stride + 32 * 0 - 8 * b) ∧
          s3.getReg .x10 = BitVec.ofNat 64 0 ∧
          s3.getReg .x29 = BitVec.ofNat 64 (dp0At w b (i - 1) 0 w) ∧
          s3.getReg .x30 = BitVec.ofNat 64 (dp0At w b (i - 1) 1 w) ∧
          RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x29, .x30] s2 s3 ∧
          (∀ a, s3.getMem a = s.getMem a) := by
      have hlim_le : lim ≤ V := Nat.min_le_right _ _
      have handi : ((BitVec.ofNat 64 lim + 4#64) &&& 0xfffffffffffffffc#64) <<< ((3#64 : Word).toNat % 64) =
          BitVec.ofNat 64 (32 * qIters) := by
        have h3mod : (3#64 : Word).toNat % 64 = 3 := by decide
        rw [h3mod]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_add,
          bv_ofNat_toNat_of_lt (by omega), show (4#64 : Word).toNat = 4 by decide,
          bv_ofNat_toNat_of_lt (by omega)]
        have hmask : (lim + 4) &&& (0xfffffffffffffffc#64 : Word).toNat = 4 * qIters := by
          have hlt : lim + 4 < 2 ^ 10 := by omega
          have hlo : (0xfffffffffffffffc#64 : Word).toNat = 2 ^ 64 - 4 := by decide
          rw [hlo]
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and]
          by_cases hk : k < 2
          · have hbit : (2 ^ 64 - 4).testBit k = false := by
              rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide
            have hbit2 : (4 * qIters).testBit k = false := by
              rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.mul_comm, Nat.testBit_mul_two_pow]
              simp [show ¬ 2 ≤ k by omega]
            rw [hbit, Bool.and_false, hbit2]
          · by_cases hk64 : k < 64
            · have hbit : (2 ^ 64 - 4).testBit k = true := by
                have hsub : 2 ^ 64 - 4 = 4 * (2 ^ 62 - 1) := by decide
                rw [hsub, show (4 : Nat) = 2 ^ 2 from rfl, Nat.mul_comm, Nat.testBit_mul_two_pow,
                  decide_eq_true (by omega : 2 ≤ k), Bool.true_and, Nat.testBit_two_pow_sub_one]
                exact decide_eq_true (by omega)
              rw [hbit, Bool.and_true, show (4 : Nat) = 2 ^ 2 from rfl, Nat.mul_comm,
                Nat.testBit_mul_two_pow, decide_eq_true (by omega : 2 ≤ k), Bool.true_and]
              show (lim + 4).testBit k = ((lim + 4) / 2 ^ 2).testBit (k - 2)
              rw [Nat.testBit_div_two_pow, show k - 2 + 2 = k by omega]
            · have hzero1 : (lim + 4).testBit k = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
              have hzero2 : (4 * qIters).testBit k = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 4 * qIters < 2 ^ 10)
                  (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
              rw [hzero1, Bool.false_and, hzero2]
        rw [Nat.mod_eq_of_lt (by omega : lim + 4 < 2 ^ 64)]
        have hlo2 : (18446744073709551612 : Nat) = (0xfffffffffffffffc#64 : Word).toNat := by decide
        rw [hlo2, hmask, show (4 * qIters) <<< 3 = 32 * qIters by rw [Nat.shiftLeft_eq]; ring,
          Nat.mod_eq_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      have hst := symRun_reloc wbdSymRowSetup wbdIndepRowSetup hsubSet s2 hs2_pc trivial
      have hs2_x16 : s2.getReg .x16 = BitVec.ofNat 64 (dpPtr + (i - 1) * stride) := (hreg2 .x16 (by decide)).trans hx16
      have hs2_x20 : s2.getReg .x20 = BitVec.ofNat 64 stride := (hreg2 .x20 (by decide)).trans hx20
      have hs2_x17 : s2.getReg .x17 = BitVec.ofNat 64 (8 * b) := (hreg2 .x17 (by decide)).trans hx17
      have hist : (i - 1) * stride + stride = i * stride := by
        cases i with | zero => omega | succ i' => simp [Nat.add_mul]
      refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        SymState.regsPreserved wbdPresRowSetup s2 _,
        fun a => (SymState.memEq_of_nil wbdMemNilRowSetup s2 _ a).trans (hmem2 a)⟩
      · simp only [SymState.toState_pc, wbdSymRowSetup.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 46)) 40#64
      · simp only [SymState.toState_getReg, wbdSymRowSetup.res, RegFile.get, E.eval, BinOp.eval, hs2_x16, hs2_x20]
        rw [← BitVec.ofNat_add]; congr 1; omega
      · simp only [SymState.toState_getReg, wbdSymRowSetup.res, RegFile.get, E.eval, BinOp.eval,
          hs2_t0, handi, hs2_x16, hs2_x20]
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
      · simp only [SymState.toState_getReg, wbdSymRowSetup.res, RegFile.get, E.eval, BinOp.eval,
          BitVec.add_zero, hs2_x16]; simp
      · simp only [SymState.toState_getReg, wbdSymRowSetup.res, RegFile.get, E.eval, BinOp.eval,
          BitVec.add_zero, hs2_x16, hs2_x17]
        rw [bv_ofNat_sub_nat (by omega)]; simp
      · simp [SymState.toState_getReg, wbdSymRowSetup.res, RegFile.get, E.eval]
      · have h0 : dp0At w b (i - 1) 0 w = 0 := by unfold dp0At; rw [if_neg (by omega)]
        rw [h0]; simp [SymState.toState_getReg, wbdSymRowSetup.res, RegFile.get, E.eval]
      · have h0 : dp0At w b (i - 1) 1 w = 0 := by unfold dp0At; rw [if_neg (by omega)]
        rw [h0]; simp [SymState.toState_getReg, wbdSymRowSetup.res, RegFile.get, E.eval]
    -- Phase 3: wbd_cell_loop -> opaque s4
    obtain ⟨s4, hstCell, hs4_pc, hreg4', hmem4', hwr4⟩ :=
      wbd_cell_loop hsubC0 hsubC1 hsubC2 hsubC3 g i hi2 (by omega) qIters hqIters_le
        (dpPtr + (i - 1) * stride) (dpPtr + i * stride) rfl rfl
        qIters 0 s3 (by omega) hqIters_pos hs3_pc hs3_x11 hs3_x12 hs3_x13 hs3_x6
        (by simpa using hs3_x10) (by simpa using hs3_x29) (by simpa using hs3_x30)
        (fun u hu => by rw [hs3_mem]; exact hdone (i - 1) (by omega) u hu)
        (fun neg hn1 hn2 => by rw [hs3_mem]; exact hpad (i - 1) (by omega) neg hn1 hn2)
    have hreg04 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30] s s4 := by
      intro r hr
      have h2 : r ∉ ([.x5] : List Reg) := by cases r <;> first | exact absurd hr (by decide) | decide
      have h3 : r ∉ ([.x5, .x6, .x10, .x11, .x12, .x13, .x29, .x30] : List Reg) := by cases r <;> first | exact absurd hr (by decide) | decide
      have h4 : r ∉ ([.x5, .x6, .x7, .x10, .x11, .x13, .x28, .x29, .x30] : List Reg) := by cases r <;> first | exact absurd hr (by decide) | decide
      exact (hreg4' r h4).trans ((hs3_reg r h3).trans (hreg2 r h2))
    -- Phase 4: wbdBlkRowPost -> opaque s5
    obtain ⟨s5, hstPost, hs5_pc, hs5_x15, hs5_x16, hs5_reg', hs5_mem⟩ :
        ∃ s5, Steps image s4 3 3 s5 ∧
          s5.pc = (if i + 1 < H + 1 then base + BitVec.ofNat 64 (4 * 42) else base + BitVec.ofNat 64 (4 * 87)) ∧
          s5.getReg .x15 = BitVec.ofNat 64 (i + 1) ∧
          s5.getReg .x16 = BitVec.ofNat 64 (dpPtr + i * stride) ∧
          RegsPreserved [.x15, .x16] s4 s5 ∧ (∀ a, s5.getMem a = s4.getMem a) := by
      have hst := symRun_reloc wbdSymRowPost wbdIndepRowPost hsubPost s4 hs4_pc trivial
      have hs4_x15 : s4.getReg .x15 = BitVec.ofNat 64 i := (hreg04 .x15 (by decide)).trans hx15
      have hs4_x16 : s4.getReg .x16 = BitVec.ofNat 64 (dpPtr + (i - 1) * stride) := (hreg04 .x16 (by decide)).trans hx16
      have hs4_x20 : s4.getReg .x20 = BitVec.ofNat 64 stride := (hreg04 .x20 (by decide)).trans hx20
      have hs4_x31 : s4.getReg .x31 = BitVec.ofNat 64 (H + 1) := (hreg04 .x31 (by decide)).trans hx31
      have hslt_post : BitVec.slt (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 (H + 1)) = decide (i + 1 < H + 1) := by
        rw [BitVec.slt_eq_decide]
        have h1 : (BitVec.ofNat 64 (i + 1)).toInt = ((i + 1 : Nat) : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega), if_pos (by omega)]
        have h2 : (BitVec.ofNat 64 (H + 1)).toInt = ((H + 1 : Nat) : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega), if_pos (by omega)]
        rw [h1, h2]; by_cases h : i + 1 < H + 1 <;> simp [h] <;> omega
      have h15add : s4.getReg .x15 + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [hs4_x15, ← BitVec.ofNat_add]
      refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, SymState.regsPreserved wbdPresRowPost s4 _,
        SymState.memEq_of_nil wbdMemNilRowPost s4 _⟩
      · simp only [SymState.toState_pc, wbdSymRowPost.res, E.eval, BinOp.eval, CmpOp.eval,
          h15add, hs4_x31, hslt_post]
        by_cases h : i + 1 < H + 1
        · simp only [h, decide_true, ↓reduceIte]
          have h1 : (0x0f58#64 : Word) = 0x1000#64 + (-168#64) := by decide
          rw [h1]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 84)) (-168#64)
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 84)) 12#64
      · simp only [SymState.toState_getReg, wbdSymRowPost.res, RegFile.get, E.eval, BinOp.eval, h15add]
      · simp only [SymState.toState_getReg, wbdSymRowPost.res, RegFile.get, E.eval, BinOp.eval, hs4_x16, hs4_x20]
        have hist : (i - 1) * stride + stride = i * stride := by
          cases i with | zero => omega | succ i' => simp [Nat.add_mul]
        rw [← BitVec.ofNat_add, show dpPtr + (i - 1) * stride + stride = dpPtr + i * stride by omega]
    have hreg05 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29, .x30] s s5 :=
      hreg04.trans hs5_reg' (by decide) (by decide)
    have hmem05 : MemEqOutside [(dpPtr + i * stride, dpPtr + i * stride + 32 * qIters)] s s5 := by
      intro a ha
      rw [hs5_mem, hmem4' a (by simpa using ha), hs3_mem]
    have hdone5 : ∀ r < i + 1, ∀ u < qMax,
        s5.getMem (BitVec.ofNat 64 (dpPtr + r * stride + 8 * u)) = BitVec.ofNat 64 (dpCnt w b r 0 u) := by
      intro r hr u hu
      by_cases hri : r = i
      · subst hri
        by_cases huq : u < 4 * qIters
        · rw [hs5_mem]; exact hwr4 u (Nat.zero_le _) huq
        · rw [hmem05 _ (by intro rng hrng; simp at hrng; subst hrng
                           rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          rw [hzero r le_rfl (by omega) u hu]
          have hgt : (w - 1) * r < u := by omega
          rw [dpCnt_zero_above w b r u hgt]
      · rw [hmem05 _ (by intro rng hrng; simp at hrng; subst hrng
                         have hle : (r + 1) * stride ≤ i * stride := Nat.mul_le_mul_right _ (by omega)
                         rw [Nat.add_mul, Nat.one_mul] at hle
                         rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact hdone r (by omega) u hu
    have hpad5 : ∀ r ≤ H, ∀ neg, 1 ≤ neg → neg ≤ w →
        s5.getMem (BitVec.ofNat 64 (dpPtr + r * stride - 8 * neg)) = 0#64 := by
      intro r hr neg hn1 hn2
      rw [hmem05 _ (by intro rng hrng; simp at hrng; subst hrng
                       have hrle : r * stride ≤ (H + 1) * stride := Nat.mul_le_mul_right _ (by omega)
                       rw [bv_ofNat_toNat_of_lt (by omega)]
                       by_cases hri : r ≤ i
                       · have : r * stride ≤ i * stride := Nat.mul_le_mul_right _ hri; omega
                       · have : (i + 1) * stride ≤ r * stride := Nat.mul_le_mul_right _ (by omega)
                         rw [Nat.add_mul, Nat.one_mul] at this; omega)]
      exact hpad r hr neg hn1 hn2
    have hstRow : Steps image s (wbdRowSteps w V i) (wbdRowCycles w V i) s5 :=
      Steps.of_eq (((hst2.trans hstSet).trans hstCell).trans hstPost)
        (by simp only [wbdRowSteps, lim, qIters]; try omega)
        (by simp only [wbdRowCycles, lim, qIters]; try omega)
    cases rem with
    | zero =>
      have hiH : i = H := by omega
      rw [if_neg (by omega)] at hs5_pc
      refine ⟨s5, Steps.of_eq hstRow (by simp [wbdRowsSteps]) (by simp [wbdRowsCycles]), hs5_pc,
        by simpa [hiH] using hs5_x16, hreg05, ?_, ?_, hpad5⟩
      · intro a ha
        have h1 := ha (dpPtr + i * stride, wotsGrpDpBase g + (H + 1) * stride) (by simp)
        exact hmem05 a (by intro rng hrng; simp at hrng; subst hrng
                           have : (i + 1) * stride ≤ (H + 1) * stride := Nat.mul_le_mul_right _ (by omega)
                           rw [Nat.add_mul, Nat.one_mul] at this; omega)
      · intro r hr u hu; exact hdone5 r (by omega) u hu
    | succ rem' =>
      rw [if_pos (by omega)] at hs5_pc
      have hzero5 : ∀ r, i + 1 ≤ r → r ≤ H → ∀ u < qMax,
          s5.getMem (BitVec.ofNat 64 (dpPtr + r * stride + 8 * u)) = 0#64 := by
        intro r hr1 hr2 u hu
        rw [hmem05 _ (by intro rng hrng; simp at hrng; subst hrng
                         have hrle : r * stride ≤ (H + 1) * stride := Nat.mul_le_mul_right _ (by omega)
                         rw [bv_ofNat_toNat_of_lt (by omega)]
                         have : (i + 1) * stride ≤ r * stride := Nat.mul_le_mul_right _ hr1
                         rw [Nat.add_mul, Nat.one_mul] at this; omega)]
        exact hzero r (by omega) hr2 u hu
      obtain ⟨t, hstRest, htpc, htx16, htreg, htmem, htdone, htpad⟩ :=
        ih (i + 1) s5 (by omega) (by omega) (by omega) hs5_pc
          ((hreg05 .x8 (by decide)).trans hx8) ((hreg05 .x9 (by decide)).trans hx9)
          ((hreg05 .x18 (by decide)).trans hx18) ((hreg05 .x19 (by decide)).trans hx19)
          ((hreg05 .x20 (by decide)).trans hx20) hs5_x15
          (by simpa using hs5_x16) ((hreg05 .x17 (by decide)).trans hx17)
          ((hreg05 .x31 (by decide)).trans hx31) hdone5 hpad5 hzero5
      refine ⟨t, Steps.of_eq (hstRow.trans hstRest) (by simp [wbdRowsSteps]) (by simp [wbdRowsCycles]),
        htpc, htx16, hreg05.trans htreg (fun _ h => h) (fun _ h => h), ?_, htdone, htpad⟩
      intro a ha
      have h1 := ha (dpPtr + i * stride, wotsGrpDpBase g + (H + 1) * stride) (by simp)
      rw [htmem a (by intro rng hrng; simp at hrng; subst hrng
                      have : i * stride ≤ (i + 1) * stride := Nat.mul_le_mul_right _ (by omega); omega),
          hmem05 a (by intro rng hrng; simp at hrng; subst hrng
                       have : (i + 1) * stride ≤ (H + 1) * stride := Nat.mul_le_mul_right _ (by omega)
                       rw [Nat.add_mul, Nat.one_mul] at this; omega)]

/-- Prefix-sum loop (`wbd_pref`, words `99..127`) computing `pref[1 .. V/2 + 1]`. -/
private theorem wbd_pref_loop {image : Image} {base : Word}
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 99)) wbdBlkPrefA)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 112)) wbdBlkPrefB)
    (hsubE : CodeAt image (base + BitVec.ofNat 64 (4 * 119)) wbdBlkPrefEnd)
    (g : Nat) :
    ∀ rem sA (s : MachineState),
      sA + rem = wotsGrpNHalf g → 0 < rem →
      s.pc = base + BitVec.ofNat 64 (4 * 99) →
      s.getReg .x8 = BitVec.ofNat 64 (wotsGrpH g) →
      s.getReg .x5 = BitVec.ofNat 64 (wotsGrpDpPtr g + wotsGrpH g * wotsGrpStride g + 8 * sA) →
      s.getReg .x6 = BitVec.ofNat 64 (wotsGrpDpPtr g + wotsGrpH g * wotsGrpStride g + 8 * (wotsGrpV g - sA)) →
      s.getReg .x7 = BitVec.ofNat 64 (wotsGrpDpPtr g + (wotsGrpH g - 1) * wotsGrpStride g + 8 * sA - 8 * wotsGrpB g) →
      s.getReg .x28 = BitVec.ofNat 64 (wotsGrpDpPtr g + (wotsGrpH g - 1) * wotsGrpStride g + 8 * (wotsGrpV g - sA) - 8 * wotsGrpB g) →
      s.getReg .x29 = BitVec.ofNat 64 (wotsGrpPrefBase g + 16 * (sA + 1)) →
      s.getReg .x30 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 (mitmPref (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) (wotsGrpV g) sA % 2 ^ 64) →
      s.getReg .x11 = BitVec.ofNat 64 (mitmPref (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) (wotsGrpV g) sA / 2 ^ 64) →
      (∀ r ≤ wotsGrpH g, ∀ u < wotsGrpQMax g,
        s.getMem (BitVec.ofNat 64 (wotsGrpDpPtr g + r * wotsGrpStride g + 8 * u)) =
          BitVec.ofNat 64 (dpCnt (wotsGrpW g) (wotsGrpB g) r 0 u)) →
      (∀ r ≤ wotsGrpH g, ∀ neg, 1 ≤ neg → neg ≤ wotsGrpW g →
        s.getMem (BitVec.ofNat 64 (wotsGrpDpPtr g + r * wotsGrpStride g - 8 * neg)) = 0#64) →
      ∃ k c t, k ≤ wbdPrefSteps (wotsGrpB g) sA rem ∧ c ≤ wbdPrefCycles (wotsGrpB g) sA rem ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 128) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(wotsGrpPrefBase g + 16 * (sA + 1), wotsGrpPrefBase g + 16 * (wotsGrpNHalf g + 1))] s t ∧
        (∀ j, sA + 1 ≤ j → j ≤ wotsGrpNHalf g →
          let p := mitmPref (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) (wotsGrpV g) j
          t.getMem (BitVec.ofNat 64 (wotsGrpPrefBase g + 16 * j)) = BitVec.ofNat 64 (p % 2 ^ 64) ∧
          t.getMem (BitVec.ofNat 64 (wotsGrpPrefBase g + 16 * j + 8)) = BitVec.ofNat 64 (p / 2 ^ 64)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h0; omega
  | succ rem ih =>
    intro sA s hrem _ hpc hx8 hx5 hx6 hx7 hx28 hx29 hx30 hx10 hx11 hdp hpad
    set H := wotsGrpH g; set w := wotsGrpW g; set b := wotsGrpB g; set V := wotsGrpV g
    set dpPtr := wotsGrpDpPtr g; set stride := wotsGrpStride g
    set prefBase := wotsGrpPrefBase g; set nHalf := wotsGrpNHalf g
    set sB := V - sA
    have hgeom : 0 < H ∧ b < w ∧ nHalf ≤ V + 1 ∧ V < wotsGrpQMax g ∧
        0x40000 ≤ dpPtr - 8 * w ∧ dpPtr ≤ 0x51000 ∧ stride ≤ 5120 ∧
        (H - 1) * stride + stride = H * stride ∧ H * stride + stride = (H + 1) * stride ∧
        (H + 1) * stride ≤ 0x10000 ∧ wotsGrpDpBase g + (H + 1) * stride ≤ prefBase ∧
        dpPtr = wotsGrpDpBase g + 8 * w ∧ 8 * wotsGrpQMax g + 8 * w ≤ stride ∧
        prefBase + 16 * (nHalf + 1) ≤ 0x60000 ∧
        dpPtr % 8 = 0 ∧ stride % 8 = 0 ∧ H * stride % 8 = 0 ∧ (H - 1) * stride % 8 = 0 ∧
        prefBase % 8 = 0 ∧ 8 * b ≤ dpPtr ∧ V ≤ 528 := by
      by_cases hg : g = 0 <;> simp only [H, w, b, V, dpPtr, stride, prefBase, nHalf,
        wotsGrpH, wotsGrpW, wotsGrpB, wotsGrpV, wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad,
        wotsGrpStride, wotsGrpPrefBase, wotsGrpNHalf, wotsGrpQMax, hg, ↓reduceIte] <;> decide
    -- Phase A + B -> opaque s2 at base + 4*119
    obtain ⟨k1, c1, s2, hk1, hc1, hstAB, hs2_pc, hs2_a0, hs2_a1, hreg2, hmem2⟩ :
        ∃ k1 c1 s2,
          k1 ≤ (if sA < b then 13 else 20) ∧ c1 ≤ (if sA < b then 22 else 38) ∧
          Steps image s k1 c1 s2 ∧
          s2.pc = base + BitVec.ofNat 64 (4 * 119) ∧
          s2.getReg .x10 = BitVec.ofNat 64 (mitmPref w b H V (sA + 1) % 2 ^ 64) ∧
          s2.getReg .x11 = BitVec.ofNat 64 (mitmPref w b H V (sA + 1) / 2 ^ 64) ∧
          RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31] s s2 ∧
          (∀ a, s2.getMem a = s.getMem a) := by
      have hoblA : wbdSymPrefA.res.obligs s := by
        simp only [Result.obligs, wbdSymPrefA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx5, hx6, hx7, hx28, BitVec.add_zero, and_true, true_and]
        exact ⟨accessValid_wbdAddr _ (by omega) (by omega),
               accessValid_wbdAddr _ (by omega) (by omega),
               accessValid_wbdAddr _ (by omega) (by omega),
               accessValid_wbdAddr _ (by omega) (by omega)⟩
      have hstA := symRun_reloc wbdSymPrefA wbdIndepPrefA hsubA s hpc hoblA
      set s1 := wbdSymPrefA.res.st.toState s
        (wbdSymPrefA.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 99) - 0x1000#64))
      have hmem_a2 : s.getMem (BitVec.ofNat 64 (dpPtr + H * stride + 8 * sA)) = BitVec.ofNat 64 (dpCnt w b H 0 sA) :=
        hdp H le_rfl sA (by omega)
      have hmem_a3 : s.getMem (BitVec.ofNat 64 (dpPtr + H * stride + 8 * sB)) = BitVec.ofNat 64 (dpCnt w b H 0 sB) :=
        hdp H le_rfl sB (by omega)
      have hmem_a4B : s.getMem (BitVec.ofNat 64 (dpPtr + (H - 1) * stride + 8 * sB - 8 * b)) =
          BitVec.ofNat 64 (dp0At w b (H - 1) sB b) := by
        unfold dp0At
        by_cases h : b ≤ sB
        · rw [if_pos h, show dpPtr + (H - 1) * stride + 8 * sB - 8 * b =
              dpPtr + (H - 1) * stride + 8 * (sB - b) by omega]
          exact hdp (H - 1) (by omega) (sB - b) (by omega)
        · rw [if_neg h, show dpPtr + (H - 1) * stride + 8 * sB - 8 * b =
              dpPtr + (H - 1) * stride - 8 * (b - sB) by omega]
          exact hpad (H - 1) (by omega) (b - sB) (by omega) (by omega)
      have hmem_a4A : s.getMem (BitVec.ofNat 64 (dpPtr + (H - 1) * stride + 8 * sA - 8 * b)) =
          BitVec.ofNat 64 (dp0At w b (H - 1) sA b) := by
        unfold dp0At
        by_cases h : b ≤ sA
        · rw [if_pos h, show dpPtr + (H - 1) * stride + 8 * sA - 8 * b =
              dpPtr + (H - 1) * stride + 8 * (sA - b) by omega]
          exact hdp (H - 1) (by omega) (sA - b) (by omega)
        · rw [if_neg h, show dpPtr + (H - 1) * stride + 8 * sA - 8 * b =
              dpPtr + (H - 1) * stride - 8 * (b - sA) by omega]
          exact hpad (H - 1) (by omega) (b - sA) (by omega) (by omega)
      have hdp1B_eq : H * dp0At w b (H - 1) sB b = dp1H w b H sB := by
        unfold dp0At dp1H; by_cases h : b ≤ sB <;> simp [h, hgeom.1]
      have hdp1A_eq : H * dp0At w b (H - 1) sA b = dp1H w b H sA := by
        unfold dp0At dp1H; by_cases h : b ≤ sA <;> simp [h, hgeom.1]
      have hdp0A_lt : dpCnt w b H 0 sA < 2 ^ 64 := lt_trans (grp_dpCnt_lt_2_62 g H le_rfl sA)
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 62 < 64))
      have hdp0B_lt : dpCnt w b H 0 sB < 2 ^ 64 := lt_trans (grp_dpCnt_lt_2_62 g H le_rfl sB)
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 62 < 64))
      have hsumB_lt : dpCnt w b H 0 sB + dp1H w b H sB < 2 ^ 64 := lt_trans (grp_sumB_lt_2_63 g sB)
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 63 < 64))
      have hdp1A_lt : dp1H w b H sA < 2 ^ 64 := lt_of_le_of_lt (Nat.le_add_left _ _)
        (lt_trans (grp_sumB_lt_2_63 g sA) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 63 < 64)))
      set prefA := mitmPref w b H V sA
      set cnt0 := mitmCnt0 w b H V sA
      set cnt1 := mitmCnt1 w b H V sA
      have hpref_next_lt : prefA + cnt0 + cnt1 < 2 ^ 128 := by
        have h1 : prefA + cnt0 + cnt1 = mitmPref w b H V (sA + 1) := by
          simp [prefA, cnt0, cnt1, mitmPref, mitmCnt, Nat.add_assoc]
        rw [h1]; exact grp_mitmPref_lt_2_128 g (sA + 1) (by omega)
      have hadd0 := add128_ofNat_eq (a := prefA) (b := cnt0) (by omega)
      have hcnt0_eq : dpCnt w b H 0 sA * (dpCnt w b H 0 sB + dp1H w b H sB) = cnt0 := rfl
      have hmulA_lo : BitVec.ofNat 64 (dpCnt w b H 0 sA) *
          (BitVec.ofNat 64 (dp0At w b (H - 1) sB b) * BitVec.ofNat 64 H + BitVec.ofNat 64 (dpCnt w b H 0 sB)) =
          BitVec.ofNat 64 (cnt0 % 2 ^ 64) := by
        rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul,
          Nat.mul_comm (dp0At w b (H - 1) sB b) H, hdp1B_eq, Nat.add_comm (dp1H w b H sB), hcnt0_eq]
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod])
      have hmulA_hi : rv64_mulhu (BitVec.ofNat 64 (dpCnt w b H 0 sA))
          (BitVec.ofNat 64 (dp0At w b (H - 1) sB b) * BitVec.ofNat 64 H + BitVec.ofNat 64 (dpCnt w b H 0 sB)) =
          BitVec.ofNat 64 (cnt0 / 2 ^ 64) := by
        rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add,
          Nat.mul_comm (dp0At w b (H - 1) sB b) H, hdp1B_eq, Nat.add_comm (dp1H w b H sB)]
        rw [rv64_mulhu_ofNat _ _ hdp0A_lt hsumB_lt, hcnt0_eq]
      have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 ((prefA + cnt0) % 2 ^ 64) := by
        simp only [s1, SymState.toState_getReg, wbdSymPrefA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hx5, hx6, hx28, hx8, hx10, BitVec.add_zero, hmem_a2, hmem_a3, hmem_a4B, hmulA_lo]
        exact hadd0.1
      have hs1_a1 : s1.getReg .x11 = BitVec.ofNat 64 ((prefA + cnt0) / 2 ^ 64) := by
        simp only [s1, SymState.toState_getReg, wbdSymPrefA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hx5, hx6, hx28, hx8, hx10, hx11, BitVec.add_zero, hmem_a2, hmem_a3, hmem_a4B, hmulA_lo, hmulA_hi]
        exact hadd0.2
      have hs1_a3 : s1.getReg .x13 = BitVec.ofNat 64 (dpCnt w b H 0 sB) := by
        simp only [s1, SymState.toState_getReg, wbdSymPrefA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hx6, BitVec.add_zero, hmem_a3]
      have hs1_a4 : s1.getReg .x14 = BitVec.ofNat 64 (dp0At w b (H - 1) sA b) := by
        simp only [s1, SymState.toState_getReg, wbdSymPrefA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hx7, BitVec.add_zero, hmem_a4A]
      have hs1_reg : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31] s s1 :=
        SymState.regsPreserved wbdPresPrefA s _
      have hs1_mem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wbdMemNilPrefA s _
      have hlt64 : dp0At w b (H - 1) sA b < 2 ^ 64 := by
        unfold dp0At; split_ifs
        · exact lt_trans (grp_dpCnt_lt_2_62 g (H - 1) (by omega) _) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
        · exact pow_pos (by decide : 0 < 2) 64
      by_cases hz : dp0At w b (H - 1) sA b = 0
      · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 119) := by
          simp only [s1, SymState.toState_pc, wbdSymPrefA.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
            hx7, BitVec.add_zero, hmem_a4A, hz, beq_self_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 99)) 80#64
        have hcnt1_0 : cnt1 = 0 := by simp [cnt1, mitmCnt1, ← hdp1A_eq, hz]
        have hpref_eq : prefA + cnt0 = mitmPref w b H V (sA + 1) := by
          simp [prefA, cnt0, mitmPref, mitmCnt, ← show cnt1 = mitmCnt1 w b H V sA from rfl, hcnt1_0]
        refine ⟨13, 22, s1, by split_ifs <;> omega, by split_ifs <;> omega, Steps.of_eq hstA rfl rfl, hs1_pc,
          by rw [hs1_a0, hpref_eq], by rw [hs1_a1, hpref_eq], hs1_reg, hs1_mem⟩
      · have hge : ¬ sA < b := by intro hlt; apply hz; unfold dp0At; rw [if_neg (by omega)]
        have hne0 : (BitVec.ofNat 64 (dp0At w b (H - 1) sA b) == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt hlt64, bv0_toNat] at this; exact hz this
        have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 112) := by
          simp only [s1, SymState.toState_pc, wbdSymPrefA.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
            hx7, BitVec.add_zero, hmem_a4A, hne0, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 99)) 52#64
        have hstB := symRun_reloc wbdSymPrefB wbdIndepPrefB hsubB s1 hs1_pc trivial
        set s2 := wbdSymPrefB.res.st.toState s1
          (wbdSymPrefB.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 112) - 0x1000#64))
        have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 119) := by
          simp only [s2, SymState.toState_pc, wbdSymPrefB.res, E.eval, BinOp.eval, CmpOp.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 112)) 28#64
        have hadd1 := add128_ofNat_eq (a := prefA + cnt0) (b := cnt1) hpref_next_lt
        have hcnt1_eq : dp1H w b H sA * dpCnt w b H 0 sB = cnt1 := rfl
        have hmulB_lo : (BitVec.ofNat 64 (dp0At w b (H - 1) sA b) * BitVec.ofNat 64 H) *
            BitVec.ofNat 64 (dpCnt w b H 0 sB) = BitVec.ofNat 64 (cnt1 % 2 ^ 64) := by
          rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, Nat.mul_comm (dp0At w b (H - 1) sA b) H,
            hdp1A_eq, hcnt1_eq]
          exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod])
        have hmulB_hi : rv64_mulhu (BitVec.ofNat 64 (dp0At w b (H - 1) sA b) * BitVec.ofNat 64 H)
            (BitVec.ofNat 64 (dpCnt w b H 0 sB)) = BitVec.ofNat 64 (cnt1 / 2 ^ 64) := by
          rw [← BitVec.ofNat_mul, Nat.mul_comm (dp0At w b (H - 1) sA b) H, hdp1A_eq]
          rw [rv64_mulhu_ofNat _ _ hdp1A_lt hdp0B_lt, hcnt1_eq]
        have hpref_eq : prefA + cnt0 + cnt1 = mitmPref w b H V (sA + 1) := by
          simp [prefA, cnt0, cnt1, mitmPref, mitmCnt, Nat.add_assoc]
        have hs1_x8 : s1.getReg .x8 = BitVec.ofNat 64 H := (hs1_reg .x8 (by decide)).trans hx8
        have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 (mitmPref w b H V (sA + 1) % 2 ^ 64) := by
          simp only [s2, SymState.toState_getReg, wbdSymPrefB.res, RegFile.get, E.eval, BinOp.eval,
            hs1_a0, hs1_a4, hs1_x8, hs1_a3, hmulB_lo, hadd1.1, hpref_eq]
        have hs2_a1 : s2.getReg .x11 = BitVec.ofNat 64 (mitmPref w b H V (sA + 1) / 2 ^ 64) := by
          simp only [s2, SymState.toState_getReg, wbdSymPrefB.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval,
            hs1_a0, hs1_a1, hs1_a4, hs1_x8, hs1_a3, hmulB_lo, hmulB_hi, ← hpref_eq]
          simpa using hadd1.2
        exact ⟨20, 38, s2, by simp [hge], by simp [hge], Steps.of_eq (hstA.trans hstB) rfl rfl,
          hs2_pc, hs2_a0, hs2_a1,
          hs1_reg.trans (SymState.regsPreserved wbdPresPrefB s1 _) (fun _ h => h) (by decide),
          fun a => (SymState.memEq_of_nil wbdMemNilPrefB s1 _ a).trans (hs1_mem a)⟩
    -- Phase E: wbdBlkPrefEnd -> opaque s3
    have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 (prefBase + 16 * (sA + 1)) := (hreg2 .x29 (by decide)).trans hx29
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 (rem + 1) := (hreg2 .x30 (by decide)).trans hx30
    have hoblE : wbdSymPrefEnd.res.obligs s2 := by
      simp only [Result.obligs, wbdSymPrefEnd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hs2_x29, BitVec.add_zero, ← BitVec.ofNat_add, and_true, true_and]
      exact ⟨accessValid_wbdAddr _ (by omega) (by omega), accessValid_wbdAddr _ (by omega) (by omega)⟩
    have hstE := symRun_reloc wbdSymPrefEnd wbdIndepPrefEnd hsubE s2 hs2_pc hoblE
    set s3 := wbdSymPrefEnd.res.st.toState s2
      (wbdSymPrefEnd.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 119) - 0x1000#64))
    have hne08 : BitVec.ofNat 64 (prefBase + 16 * (sA + 1)) ≠
        BitVec.ofNat 64 (prefBase + 16 * (sA + 1) + 8) := by
      intro heq; have h := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h; omega
    have hs3_wr0 : s3.getMem (BitVec.ofNat 64 (prefBase + 16 * (sA + 1))) =
        BitVec.ofNat 64 (mitmPref w b H V (sA + 1) % 2 ^ 64) := by
      simp only [s3, SymState.toState_getMem, wbdSymPrefEnd.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs2_x29, hs2_a0, BitVec.add_zero, ← BitVec.ofNat_add, hne08, ↓reduceIte]
    have hs3_wr1 : s3.getMem (BitVec.ofNat 64 (prefBase + 16 * (sA + 1) + 8)) =
        BitVec.ofNat 64 (mitmPref w b H V (sA + 1) / 2 ^ 64) := by
      simp only [s3, SymState.toState_getMem, wbdSymPrefEnd.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs2_x29, hs2_a1, ← BitVec.ofNat_add, beq_self_eq_true, ↓reduceIte]
    have hs3_mem_out' : MemEqOutside [(prefBase + 16 * (sA + 1), prefBase + 16 * (sA + 2))] s2 s3 := by
      apply SymState.memEqOutside s2 _
      intro kv hkv a ha
      have h1 := ha (prefBase + 16 * (sA + 1), prefBase + 16 * (sA + 2)) (by simp)
      simp only [wbdSymPrefEnd.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        simp only [Addr.eval, E.eval, BinOp.eval, hs2_x29, BitVec.add_zero, ← BitVec.ofNat_add] <;>
        (intro heq; subst heq; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega)
    have hs3_mem_out : MemEqOutside [(prefBase + 16 * (sA + 1), prefBase + 16 * (sA + 2))] s s3 :=
      fun a ha => (hs3_mem_out' a ha).trans (hmem2 a)
    have hs3_reg' : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s2 s3 :=
      SymState.regsPreserved wbdPresPrefEnd s2 _
    have hs3_reg : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s s3 :=
      hreg2.trans hs3_reg' (by decide) (by decide)
    have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 rem := by
      simp only [s3, SymState.toState_getReg, wbdSymPrefEnd.res, RegFile.get, E.eval, BinOp.eval, hs2_x30]
      rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg,
        bv_ofNat_sub_nat (by omega : 1 ≤ rem + 1), Nat.add_sub_cancel]
    have h30_add : s2.getReg .x30 + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem := by
      simpa [s3, SymState.toState_getReg, wbdSymPrefEnd.res, RegFile.get, E.eval, BinOp.eval] using hs3_x30
    cases rem with
    | zero =>
      have hfin : sA + 1 = nHalf := by omega
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 128) := by
        simp only [s3, SymState.toState_pc, wbdSymPrefEnd.res, E.eval, BinOp.eval, CmpOp.eval,
          h30_add, bne_self_eq_false, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 119)) 36#64
      refine ⟨k1 + 9, c1 + 9, s3,
        by simp only [wbdPrefSteps, Nat.add_zero]; split_ifs at hk1 ⊢ <;> omega,
        by simp only [wbdPrefCycles, Nat.add_zero]; split_ifs at hc1 ⊢ <;> omega,
        Steps.of_eq (hstAB.trans hstE) rfl rfl, hs3_pc, hs3_reg,
        by
          have hfin2 : sA + 2 = nHalf + 1 := by omega
          simpa [hfin, hfin2] using hs3_mem_out, ?_⟩
      intro j hj1 hj2
      have hj : j = sA + 1 := by omega
      subst hj; exact ⟨hs3_wr0, hs3_wr1⟩
    | succ rem' =>
      have hne0 : (BitVec.ofNat 64 (rem' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv0_toNat] at this; omega
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 99) := by
        simp only [s3, SymState.toState_pc, wbdSymPrefEnd.res, E.eval, BinOp.eval, CmpOp.eval,
          h30_add, hne0, ↓reduceIte]
        have h1 : (0x0fb0#64 : Word) = 0x1000#64 + (-80#64) := by decide
        rw [h1]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 119)) (-80#64)
      have hs3_x5 : s3.getReg .x5 = BitVec.ofNat 64 (dpPtr + H * stride + 8 * (sA + 1)) := by
        simp only [s3, SymState.toState_getReg, wbdSymPrefEnd.res, RegFile.get, E.eval, BinOp.eval,
          hreg2 .x5 (by decide), hx5]
        rw [← BitVec.ofNat_add]; congr 1; try omega
      have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 (dpPtr + H * stride + 8 * (V - (sA + 1))) := by
        simp only [s3, SymState.toState_getReg, wbdSymPrefEnd.res, RegFile.get, E.eval, BinOp.eval,
          hreg2 .x6 (by decide), hx6]
        rw [show (0xfffffffffffffff8#64 : Word) = -8#64 by decide, ← BitVec.sub_eq_add_neg,
          bv_ofNat_sub_nat (by omega)]; congr 1; try omega
      have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (dpPtr + (H - 1) * stride + 8 * (sA + 1) - 8 * b) := by
        simp only [s3, SymState.toState_getReg, wbdSymPrefEnd.res, RegFile.get, E.eval, BinOp.eval,
          hreg2 .x7 (by decide), hx7]
        rw [← BitVec.ofNat_add]; congr 1; try omega
      have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (dpPtr + (H - 1) * stride + 8 * (V - (sA + 1)) - 8 * b) := by
        simp only [s3, SymState.toState_getReg, wbdSymPrefEnd.res, RegFile.get, E.eval, BinOp.eval,
          hreg2 .x28 (by decide), hx28]
        rw [show (0xfffffffffffffff8#64 : Word) = -8#64 by decide, ← BitVec.sub_eq_add_neg,
          bv_ofNat_sub_nat (by omega)]; congr 1; try omega
      have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (prefBase + 16 * (sA + 2)) := by
        simp only [s3, SymState.toState_getReg, wbdSymPrefEnd.res, RegFile.get, E.eval, BinOp.eval, hs2_x29]
        rw [← BitVec.ofNat_add]; congr 1; try omega
      have hdp3 : ∀ r ≤ H, ∀ u < wotsGrpQMax g,
          s3.getMem (BitVec.ofNat 64 (dpPtr + r * stride + 8 * u)) = BitVec.ofNat 64 (dpCnt w b r 0 u) := by
        intro r hr u hu
        rw [hs3_mem_out _ (by intro rng hrng; simp at hrng; subst hrng
                              have : (r + 1) * stride ≤ (H + 1) * stride := Nat.mul_le_mul_right _ (by omega)
                              rw [Nat.add_mul, Nat.one_mul] at this
                              rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact hdp r hr u hu
      have hpad3 : ∀ r ≤ H, ∀ neg, 1 ≤ neg → neg ≤ w →
          s3.getMem (BitVec.ofNat 64 (dpPtr + r * stride - 8 * neg)) = 0#64 := by
        intro r hr neg hn1 hn2
        rw [hs3_mem_out _ (by intro rng hrng; simp at hrng; subst hrng
                              have : r * stride ≤ H * stride := Nat.mul_le_mul_right _ hr
                              rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact hpad r hr neg hn1 hn2
      obtain ⟨k2, c2, t, hk2, hc2, hstRest, htpc, htreg, htmem, htwr⟩ :=
        ih (sA + 1) s3 (by omega) (by omega) hs3_pc ((hs3_reg .x8 (by decide)).trans hx8)
          hs3_x5 hs3_x6 hs3_x7 hs3_x28 hs3_x29 hs3_x30
          ((hs3_reg' .x10 (by decide)).trans hs2_a0) ((hs3_reg' .x11 (by decide)).trans hs2_a1) hdp3 hpad3
      refine ⟨k1 + 9 + k2, c1 + 9 + c2, t,
        by change k1 + 9 + k2 ≤ wbdPrefSteps b sA (rem' + 2); rw [wbdPrefSteps]; split_ifs at hk1 ⊢ <;> omega,
        by change c1 + 9 + c2 ≤ wbdPrefCycles b sA (rem' + 2); rw [wbdPrefCycles]; split_ifs at hc1 ⊢ <;> omega,
        (Steps.of_eq (hstAB.trans hstE) rfl rfl).trans hstRest, htpc,
        hs3_reg.trans htreg (fun _ h => h) (fun _ h => h), ?_, ?_⟩
      · intro a ha
        have h1 := ha (prefBase + 16 * (sA + 1), prefBase + 16 * (nHalf + 1)) (by simp)
        rw [htmem a (by intro rng hrng; simp at hrng; subst hrng; omega),
            hs3_mem_out a (by intro rng hrng; simp at hrng; subst hrng; omega)]
      · intro j hj1 hj2
        by_cases hje : j = sA + 1
        · subst hje
          have hfr0 : t.getMem (BitVec.ofNat 64 (prefBase + 16 * (sA + 1))) =
              s3.getMem (BitVec.ofNat 64 (prefBase + 16 * (sA + 1))) :=
            htmem _ (by intro rng hrng; simp at hrng; subst hrng
                        rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          have hfr1 : t.getMem (BitVec.ofNat 64 (prefBase + 16 * (sA + 1) + 8)) =
              s3.getMem (BitVec.ofNat 64 (prefBase + 16 * (sA + 1) + 8)) :=
            htmem _ (by intro rng hrng; simp at hrng; subst hrng
                        rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          exact ⟨hfr0.trans hs3_wr0, hfr1.trans hs3_wr1⟩
        · exact htwr j (by omega) hj2

/-- Epilogue + `ret` of `wots_build_dp` (words `128..135`). -/
private theorem wbd_epilogue {image : Image} {base sp : Word}
    (hcode : CodeAt image base wotsBuildDpCode)
    (hsubEpil : CodeAt image (base + BitVec.ofNat 64 (4 * 128)) wbdBlkEpil)
    (hret : wotsBuildDpCode[135]? = some 0x00008067#32)
    (hsp : SpWotsOk sp) (s s8 : MachineState)
    (hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 128))
    (hs8_sp : s8.getReg .x2 = sp + 0xffffffffffffffd0#64)
    (hsaved : s8.getMem (sp - 48#64) = s.getReg .x8 ∧ s8.getMem (sp - 40#64) = s.getReg .x9 ∧
      s8.getMem (sp - 32#64) = s.getReg .x18 ∧ s8.getMem (sp - 24#64) = s.getReg .x19 ∧
      s8.getMem (sp - 16#64) = s.getReg .x20 ∧ s8.getMem (sp - 8#64) = s.getReg .x21)
    (hreg : RegsPreserved (wotsBuildDpClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21]) s s8)
    (hsp_eq : s.getReg .x2 = sp) :
    ∃ t, Steps image s8 8 8 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved wotsBuildDpClob s t ∧
      (∀ a, t.getMem a = s8.getMem a) := by
  have hsp_lo : 0x200000 ≤ sp.toNat := hsp.1
  have hsp_al : sp.toNat % 8 = 0 := hsp.2.2
  have hsp_slot : ∀ off : Nat, off ≤ 40 → off % 8 = 0 →
      (sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 (48 - off) := by
    intro off hoff _
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    congr 1; apply BitVec.eq_of_toNat_eq
    have hneg48 : (0xffffffffffffffd0#64 : Word).toNat = 2 ^ 64 - 48 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_neg, hneg48,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hsp48 : sp + 0xffffffffffffffd0#64 = sp - 48#64 := by rw [BitVec.sub_eq_add_neg]; congr 1
  have hoblEpil : wbdSymEpil.res.obligs s8 := by
    simp only [Result.obligs, wbdSymEpil.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs8_sp, BitVec.add_zero, and_true, true_and]
    rw [hsp_slot 40 (by omega) (by omega), hsp_slot 32 (by omega) (by omega),
        hsp_slot 24 (by omega) (by omega), hsp_slot 16 (by omega) (by omega),
        hsp_slot 8 (by omega) (by omega), hsp48]
    exact ⟨accessValid_spSlot hsp (by omega) (by omega), accessValid_spSlot hsp (by omega) (by omega),
           accessValid_spSlot hsp (by omega) (by omega), accessValid_spSlot hsp (by omega) (by omega),
           accessValid_spSlot hsp (by omega) (by omega), accessValid_spSlot hsp (by omega) (by omega)⟩
  have hstEpil := symRun_reloc wbdSymEpil wbdIndepEpil hsubEpil s8 hs8_pc hoblEpil
  set s9 := wbdSymEpil.res.st.toState s8
    (wbdSymEpil.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 128) - 0x1000#64))
  have hs9_pc : s9.pc = base + BitVec.ofNat 64 (4 * 135) := by
    simp only [s9, SymState.toState_pc, wbdSymEpil.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 128)) 28#64
  have hs9_reg' : RegsPreserved [.x2, .x8, .x9, .x18, .x19, .x20, .x21] s8 s9 :=
    SymState.regsPreserved wbdPresEpil s8 _
  have hreg_s9 : RegsPreserved wotsBuildDpClob s s9 := by
    have hsp_add : (sp + 0xffffffffffffffd0#64) + 48#64 = sp := by
      rw [BitVec.add_assoc, show (0xffffffffffffffd0#64 : Word) + 48#64 = 0#64 by decide, BitVec.add_zero]
    intro r hr
    by_cases h2 : r = .x2
    · subst h2; simp only [s9, SymState.toState_getReg, wbdSymEpil.res, RegFile.get, E.eval, BinOp.eval, hs8_sp, hsp_add, hsp_eq]
    by_cases h8 : r = .x8
    · subst h8; simp only [s9, SymState.toState_getReg, wbdSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs8_sp, BitVec.add_zero, hsp48]; exact hsaved.1
    by_cases h9 : r = .x9
    · subst h9; simp only [s9, SymState.toState_getReg, wbdSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs8_sp, hsp_slot 8 (by omega) (by omega)]; exact hsaved.2.1
    by_cases h18 : r = .x18
    · subst h18; simp only [s9, SymState.toState_getReg, wbdSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs8_sp, hsp_slot 16 (by omega) (by omega)]; exact hsaved.2.2.1
    by_cases h19 : r = .x19
    · subst h19; simp only [s9, SymState.toState_getReg, wbdSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs8_sp, hsp_slot 24 (by omega) (by omega)]; exact hsaved.2.2.2.1
    by_cases h20 : r = .x20
    · subst h20; simp only [s9, SymState.toState_getReg, wbdSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs8_sp, hsp_slot 32 (by omega) (by omega)]; exact hsaved.2.2.2.2.1
    by_cases h21 : r = .x21
    · subst h21; simp only [s9, SymState.toState_getReg, wbdSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs8_sp, hsp_slot 40 (by omega) (by omega)]; exact hsaved.2.2.2.2.2
    have hr' : r ∉ ([.x2, .x8, .x9, .x18, .x19, .x20, .x21] : List Reg) := by simp [h2, h8, h9, h18, h19, h20, h21]
    have hr_all : r ∉ (wotsBuildDpClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21]) := by
      simp [List.mem_append, hr, hr']
    exact (hs9_reg' r hr').trans (hreg r hr_all)
  have hstRet := Steps.of_ret hcode 135 hret s9 hs9_pc
  set t := s9.setPC (s9.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstEpil.trans hstRet) rfl rfl,
    by change s9.getReg .x1 &&& ~~~1#64 = _; rw [hreg_s9 .x1 (by decide)],
    fun r hr => by dsimp only [t]; rw [MachineState.getReg_setPC]; exact hreg_s9 r hr,
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil wbdMemNilEpil s8 _ a⟩

/-- Complete specification of `wots_build_dp` (`136` words):
    builds `WotsDpTableAt g t` for `g ∈ {0, 1}` in `≤ 34,955` (`g=0`) / `≤ 28,011` (`g=1`) cycles
    (combined `≤ 62,966`), preserving all callee-saved registers (`sp, ra, s0..s11`)
    and all memory outside `wotsBuildDpMem g sp`. -/
theorem wotsBuildDp_spec {image : Image} {base : Word}
    (hcode : CodeAt image base wotsBuildDpCode)
    (g : Nat) (hg : g < 2) (s : MachineState)
    (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 g)
    (hsp : SpWotsOk (s.getReg .x2))
    (hzero : WotsDpZeroed g s) :
    ∃ k c t, k ≤ wotsBuildDpMaxSteps g ∧ c ≤ wotsBuildDpMaxCycles g ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      WotsDpTableAt g t ∧
      RegsPreserved wotsBuildDpClob s t ∧
      MemEqOutside (wotsBuildDpMem g (s.getReg .x2)) s t := by
  have hsubProl  : CodeAt image base wbdBlkProl := by simpa [wbdBlkProl] using CodeAt.sub hcode 0 8 (by decide)
  have hsubG0    : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) wbdBlkG0 := CodeAt.sub hcode 8 9 (by decide)
  have hsubG1    : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) wbdBlkG1 := CodeAt.sub hcode 17 7 (by decide)
  have hsubInit0 : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) wbdBlkInit0 := CodeAt.sub hcode 24 4 (by decide)
  have hsubR1    : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) wbdBlkR1 := CodeAt.sub hcode 28 4 (by decide)
  have hsubAR1   : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) wbdBlkAfterR1 := CodeAt.sub hcode 32 10 (by decide)
  have hsubRPre  : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) wbdBlkRowPre := CodeAt.sub hcode 42 3 (by decide)
  have hsubRCap  : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) wbdBlkRowCap := CodeAt.sub hcode 45 1 (by decide)
  have hsubRSet  : CodeAt image (base + BitVec.ofNat 64 (4 * 46)) wbdBlkRowSetup := CodeAt.sub hcode 46 10 (by decide)
  have hsubC0    : CodeAt image (base + BitVec.ofNat 64 (4 * 56)) wbdBlkCell0 := CodeAt.sub hcode 56 6 (by decide)
  have hsubC1    : CodeAt image (base + BitVec.ofNat 64 (4 * 62)) wbdBlkCell1 := CodeAt.sub hcode 62 6 (by decide)
  have hsubC2    : CodeAt image (base + BitVec.ofNat 64 (4 * 68)) wbdBlkCell2 := CodeAt.sub hcode 68 6 (by decide)
  have hsubC3    : CodeAt image (base + BitVec.ofNat 64 (4 * 74)) wbdBlkCell3 := CodeAt.sub hcode 74 10 (by decide)
  have hsubRPost : CodeAt image (base + BitVec.ofNat 64 (4 * 84)) wbdBlkRowPost := CodeAt.sub hcode 84 3 (by decide)
  have hsubPSet  : CodeAt image (base + BitVec.ofNat 64 (4 * 87)) wbdBlkPrefSetup := CodeAt.sub hcode 87 12 (by decide)
  have hsubPA    : CodeAt image (base + BitVec.ofNat 64 (4 * 99)) wbdBlkPrefA := CodeAt.sub hcode 99 13 (by decide)
  have hsubPB    : CodeAt image (base + BitVec.ofNat 64 (4 * 112)) wbdBlkPrefB := CodeAt.sub hcode 112 7 (by decide)
  have hsubPE    : CodeAt image (base + BitVec.ofNat 64 (4 * 119)) wbdBlkPrefEnd := CodeAt.sub hcode 119 9 (by decide)
  have hsubEpil  : CodeAt image (base + BitVec.ofNat 64 (4 * 128)) wbdBlkEpil := CodeAt.sub hcode 128 7 (by decide)
  have hret      : wotsBuildDpCode[135]? = some 0x00008067#32 := by decide
  set sp := s.getReg .x2
  have hsp_lo : 0x200000 ≤ sp.toNat := hsp.1
  have hsp_hi : sp.toNat ≤ SEL_LO := hsp.2.1
  have hsp_al : sp.toNat % 8 = 0 := hsp.2.2
  have hsp_slot : ∀ off : Nat, off ≤ 40 → off % 8 = 0 →
      (sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 (48 - off) := by
    intro off hoff _
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    congr 1; apply BitVec.eq_of_toNat_eq
    have hneg48 : (0xffffffffffffffd0#64 : Word).toNat = 2 ^ 64 - 48 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_neg, hneg48,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  -- Phase 1+2: Prologue + Group constants -> opaque s2 at base + 4*24
  obtain ⟨s2, hst2, hs2_pc, hs2_sp, hs2_x8, hs2_x9, hs2_x18, hs2_x19, hs2_x20, hs2_x21,
      hreg2, hs2_mem_out, hs2_saved⟩ :
      ∃ s2, Steps image s (8 + if g = 0 then 9 else 7) (8 + if g = 0 then 9 else 7) s2 ∧
        s2.pc = base + BitVec.ofNat 64 (4 * 24) ∧
        s2.getReg .x2 = sp + 0xffffffffffffffd0#64 ∧
        s2.getReg .x8 = BitVec.ofNat 64 (wotsGrpH g) ∧
        s2.getReg .x9 = BitVec.ofNat 64 (wotsGrpW g) ∧
        s2.getReg .x18 = BitVec.ofNat 64 (wotsGrpV g) ∧
        s2.getReg .x19 = BitVec.ofNat 64 (wotsGrpDpPtr g) ∧
        s2.getReg .x20 = BitVec.ofNat 64 (wotsGrpStride g) ∧
        s2.getReg .x21 = BitVec.ofNat 64 (wotsGrpPrefBase g) ∧
        RegsPreserved [.x2, .x8, .x9, .x18, .x19, .x20, .x21] s s2 ∧
        MemEqOutside [(sp.toNat - 48, sp.toNat)] s s2 ∧
        (s2.getMem (sp - 48#64) = s.getReg .x8 ∧ s2.getMem (sp - 40#64) = s.getReg .x9 ∧
         s2.getMem (sp - 32#64) = s.getReg .x18 ∧ s2.getMem (sp - 24#64) = s.getReg .x19 ∧
         s2.getMem (sp - 16#64) = s.getReg .x20 ∧ s2.getMem (sp - 8#64) = s.getReg .x21) := by
    have hsp_neg :
        sp + 0xfffffffffffffff8#64 = sp - 8#64 ∧ sp + 0xfffffffffffffff0#64 = sp - 16#64 ∧
        sp + 0xffffffffffffffe8#64 = sp - 24#64 ∧ sp + 0xffffffffffffffe0#64 = sp - 32#64 ∧
        sp + 0xffffffffffffffd8#64 = sp - 40#64 ∧ sp + 0xffffffffffffffd0#64 = sp - 48#64 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [BitVec.sub_eq_add_neg]; congr 1)
    have hsp_eq : s.getReg .x2 = sp := rfl
    have hoblProl : wbdSymProl.res.obligs s := by
      simp only [Result.obligs, wbdSymProl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp_eq,
        hsp_neg.1, hsp_neg.2.1, hsp_neg.2.2.1, hsp_neg.2.2.2.1, hsp_neg.2.2.2.2.1, hsp_neg.2.2.2.2.2,
        and_true, true_and]
      exact ⟨accessValid_spSlot hsp (by omega) (by omega), accessValid_spSlot hsp (by omega) (by omega),
             accessValid_spSlot hsp (by omega) (by omega), accessValid_spSlot hsp (by omega) (by omega),
             accessValid_spSlot hsp (by omega) (by omega), accessValid_spSlot hsp (by omega) (by omega)⟩
    have hstProl := symRun_reloc wbdSymProl wbdIndepProl hsubProl s hpc hoblProl
    set s1 := wbdSymProl.res.st.toState s
      (wbdSymProl.res.pc.eval s + (base - 0x1000#64))
    have hs1_reg : RegsPreserved [.x2] s s1 := SymState.regsPreserved wbdPresProl s _
    have hs1_sp : s1.getReg .x2 = sp + 0xffffffffffffffd0#64 := by
      simp [s1, SymState.toState_getReg, wbdSymProl.res, RegFile.get, E.eval, BinOp.eval, sp]
    have hs1_mem_out : MemEqOutside [(sp.toNat - 48, sp.toNat)] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h1 := ha (sp.toNat - 48, sp.toNat) (by simp)
      simp only [wbdSymProl.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Addr.eval, E.eval, BinOp.eval, hsp_eq,
          hsp_neg.1, hsp_neg.2.1, hsp_neg.2.2.1, hsp_neg.2.2.2.1, hsp_neg.2.2.2.2.1, hsp_neg.2.2.2.2.2];
         intro heq; subst heq)
      · rw [BitVec.toNat_sub, show (8#64 : Word).toNat = 8 by decide] at h1; omega
      · rw [BitVec.toNat_sub, show (16#64 : Word).toNat = 16 by decide] at h1; omega
      · rw [BitVec.toNat_sub, show (24#64 : Word).toNat = 24 by decide] at h1; omega
      · rw [BitVec.toNat_sub, show (32#64 : Word).toNat = 32 by decide] at h1; omega
      · rw [BitVec.toNat_sub, show (40#64 : Word).toNat = 40 by decide] at h1; omega
      · rw [BitVec.toNat_sub, show (48#64 : Word).toNat = 48 by decide] at h1; omega
    have hne_sp : ∀ a b : Nat, a ≤ 48 → b ≤ 48 → a ≠ b →
        sp - BitVec.ofNat 64 a ≠ sp - BitVec.ofNat 64 b := by
      intro a b ha hb hne heq; have h := congrArg BitVec.toNat heq
      rw [BitVec.toNat_sub, BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h
      omega
    have hs1_saved :
        s1.getMem (sp - 48#64) = s.getReg .x8 ∧ s1.getMem (sp - 40#64) = s.getReg .x9 ∧
        s1.getMem (sp - 32#64) = s.getReg .x18 ∧ s1.getMem (sp - 24#64) = s.getReg .x19 ∧
        s1.getMem (sp - 16#64) = s.getReg .x20 ∧ s1.getMem (sp - 8#64) = s.getReg .x21 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [s1, SymState.toState_getMem, wbdSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp_eq,
          hsp_neg.1, hsp_neg.2.1, hsp_neg.2.2.1, hsp_neg.2.2.2.1, hsp_neg.2.2.2.2.1, hsp_neg.2.2.2.2.2,
          ↓reduceIte,
          hne_sp 48 8 (by omega) (by omega) (by omega), hne_sp 48 16 (by omega) (by omega) (by omega),
          hne_sp 48 24 (by omega) (by omega) (by omega), hne_sp 48 32 (by omega) (by omega) (by omega),
          hne_sp 48 40 (by omega) (by omega) (by omega),
          hne_sp 40 8 (by omega) (by omega) (by omega), hne_sp 40 16 (by omega) (by omega) (by omega),
          hne_sp 40 24 (by omega) (by omega) (by omega), hne_sp 40 32 (by omega) (by omega) (by omega),
          hne_sp 32 8 (by omega) (by omega) (by omega), hne_sp 32 16 (by omega) (by omega) (by omega),
          hne_sp 32 24 (by omega) (by omega) (by omega),
          hne_sp 24 8 (by omega) (by omega) (by omega), hne_sp 24 16 (by omega) (by omega) (by omega),
          hne_sp 16 8 (by omega) (by omega) (by omega)]
    rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
    · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 8) := by
        simp only [s1, SymState.toState_pc, wbdSymProl.res, E.eval, BinOp.eval, CmpOp.eval, ha0,
          bne_self_eq_false, ↓reduceIte]
        have := bv_reloc_pc base 0#64 32#64; simpa using this
      have hstG0 := symRun_reloc wbdSymG0 wbdIndepG0 hsubG0 s1 hs1_pc trivial
      set s2 := wbdSymG0.res.st.toState s1
        (wbdSymG0.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
      have hmem21 := SymState.memEq_of_nil wbdMemNilG0 s1 (wbdSymG0.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
      have hreg21 := SymState.regsPreserved wbdPresG0 s1 (wbdSymG0.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
      refine ⟨s2, Steps.of_eq (hstProl.trans hstG0) rfl rfl, ?_, (hreg21 .x2 (by decide)).trans hs1_sp,
        ?_, ?_, ?_, ?_, ?_, ?_, hs1_reg.trans hreg21 (by decide) (by decide),
        fun a ha => (hmem21 a).trans (hs1_mem_out a ha), ⟨(hmem21 _).trans hs1_saved.1, (hmem21 _).trans hs1_saved.2.1, (hmem21 _).trans hs1_saved.2.2.1, (hmem21 _).trans hs1_saved.2.2.2.1, (hmem21 _).trans hs1_saved.2.2.2.2.1, (hmem21 _).trans hs1_saved.2.2.2.2.2⟩⟩
      · simp only [s2, SymState.toState_pc, wbdSymG0.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 64#64
      · simp [s2, SymState.toState_getReg, wbdSymG0.res, RegFile.get, E.eval, BinOp.eval, wotsGrpH]
      · simp [s2, SymState.toState_getReg, wbdSymG0.res, RegFile.get, E.eval, BinOp.eval, wotsGrpW]
      · simp [s2, SymState.toState_getReg, wbdSymG0.res, RegFile.get, E.eval, BinOp.eval, wotsGrpV]
      · simp [s2, SymState.toState_getReg, wbdSymG0.res, RegFile.get, E.eval, BinOp.eval,
          wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad]
      · simp [s2, SymState.toState_getReg, wbdSymG0.res, RegFile.get, E.eval, BinOp.eval, wotsGrpStride]
      · simp [s2, SymState.toState_getReg, wbdSymG0.res, RegFile.get, E.eval, BinOp.eval, wotsGrpPrefBase]
    · have hne10 : ((1#64 : Word) != 0#64) = true := by decide
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 17) := by
        simp only [s1, SymState.toState_pc, wbdSymProl.res, E.eval, BinOp.eval, CmpOp.eval, ha0, hne10, ↓reduceIte]
        have := bv_reloc_pc base 0#64 68#64; simpa using this
      have hstG1 := symRun_reloc wbdSymG1 wbdIndepG1 hsubG1 s1 hs1_pc trivial
      set s2 := wbdSymG1.res.st.toState s1
        (wbdSymG1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
      have hmem21 := SymState.memEq_of_nil wbdMemNilG1 s1 (wbdSymG1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
      have hreg21 := SymState.regsPreserved wbdPresG1 s1 (wbdSymG1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
      refine ⟨s2, Steps.of_eq (hstProl.trans hstG1) rfl rfl, ?_, (hreg21 .x2 (by decide)).trans hs1_sp,
        ?_, ?_, ?_, ?_, ?_, ?_, hs1_reg.trans hreg21 (by decide) (by decide),
        fun a ha => (hmem21 a).trans (hs1_mem_out a ha), ⟨(hmem21 _).trans hs1_saved.1, (hmem21 _).trans hs1_saved.2.1, (hmem21 _).trans hs1_saved.2.2.1, (hmem21 _).trans hs1_saved.2.2.2.1, (hmem21 _).trans hs1_saved.2.2.2.2.1, (hmem21 _).trans hs1_saved.2.2.2.2.2⟩⟩
      · simp only [s2, SymState.toState_pc, wbdSymG1.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 28#64
      · simp [s2, SymState.toState_getReg, wbdSymG1.res, RegFile.get, E.eval, BinOp.eval, wotsGrpH]
      · simp [s2, SymState.toState_getReg, wbdSymG1.res, RegFile.get, E.eval, BinOp.eval, wotsGrpW]
      · simp [s2, SymState.toState_getReg, wbdSymG1.res, RegFile.get, E.eval, BinOp.eval, wotsGrpV]
      · simp [s2, SymState.toState_getReg, wbdSymG1.res, RegFile.get, E.eval, BinOp.eval,
          wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad]
      · simp [s2, SymState.toState_getReg, wbdSymG1.res, RegFile.get, E.eval, BinOp.eval, wotsGrpStride]
      · simp [s2, SymState.toState_getReg, wbdSymG1.res, RegFile.get, E.eval, BinOp.eval, wotsGrpPrefBase]
  set H := wotsGrpH g; set w := wotsGrpW g; set b := wotsGrpB g; set V := wotsGrpV g
  set dpPtr := wotsGrpDpPtr g; set stride := wotsGrpStride g; set qMax := wotsGrpQMax g
  set prefBase := wotsGrpPrefBase g; set nHalf := wotsGrpNHalf g
  have hgeom : 2 ≤ w ∧ w ≤ 65 ∧ b = w - 2 ∧ 2 ≤ H ∧ H ≤ 11 ∧ V ≤ 528 ∧
      dpPtr = wotsGrpDpBase g + 8 * w ∧ dpPtr ≤ 0x51000 ∧ stride ≤ 5120 ∧
      2 * stride ≤ (H + 1) * stride ∧ (H - 1) * stride + stride = H * stride ∧
      H * stride + stride = (H + 1) * stride ∧ (H + 1) * stride ≤ 0x10000 ∧
      wotsGrpDpBase g + (H + 1) * stride ≤ prefBase ∧
      prefBase + 16 * (nHalf + 1) = wotsGrpEnd g ∧ wotsGrpEnd g ≤ 0x60000 ∧
      w ≤ qMax ∧ 8 * qMax + 8 * w ≤ stride ∧ dpPtr % 8 = 0 ∧ stride % 8 = 0 ∧ prefBase % 8 = 0 ∧
      nHalf = V / 2 + 1 := by
    rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl <;>
      simp only [H, w, b, V, dpPtr, stride, qMax, prefBase, nHalf, wotsGrpH, wotsGrpW, wotsGrpB,
        wotsGrpV, wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad, wotsGrpStride, wotsGrpQMax,
        wotsGrpPrefBase, wotsGrpNHalf, wotsGrpEnd, ↓reduceIte, one_ne_zero] <;> decide
  have hmem02_dp : ∀ a : Word, wotsGrpDpBase g ≤ a.toNat → a.toNat < wotsGrpEnd g → a.toNat % 8 = 0 →
      s2.getMem a = 0#64 := by
    intro a h1 h2 h3
    rw [hs2_mem_out a (by intro r hr; simp at hr; subst hr; omega)]
    exact hzero a h1 h2 h3
  -- Phase 3: wbdBlkInit0 + wbd_r1_loop + wbdBlkAfterR1 -> opaque s5 at base + 4*42
  obtain ⟨s5, hst35, hs5_pc, hs5_x15, hs5_x16, hs5_x17, hs5_x31, hreg25, hs5_mem_out, hdone5, hpad5, hzero5⟩ :
      ∃ s5, Steps image s2 (4 + 4 * w + 10) (4 + 4 * w + 10) s5 ∧
        s5.pc = base + BitVec.ofNat 64 (4 * 42) ∧
        s5.getReg .x15 = BitVec.ofNat 64 2 ∧
        s5.getReg .x16 = BitVec.ofNat 64 (dpPtr + (2 - 1) * stride) ∧
        s5.getReg .x17 = BitVec.ofNat 64 (8 * b) ∧
        s5.getReg .x31 = BitVec.ofNat 64 (H + 1) ∧
        RegsPreserved [.x6, .x7, .x15, .x16, .x17, .x28, .x31] s2 s5 ∧
        MemEqOutside [(dpPtr, dpPtr + 2 * stride)] s2 s5 ∧
        (∀ r < 2, ∀ u < qMax, s5.getMem (BitVec.ofNat 64 (dpPtr + r * stride + 8 * u)) = BitVec.ofNat 64 (dpCnt w b r 0 u)) ∧
        (∀ r ≤ H, ∀ neg, 1 ≤ neg → neg ≤ w → s5.getMem (BitVec.ofNat 64 (dpPtr + r * stride - 8 * neg)) = 0#64) ∧
        (∀ r, 2 ≤ r → r ≤ H → ∀ u < qMax, s5.getMem (BitVec.ofNat 64 (dpPtr + r * stride + 8 * u)) = 0#64) := by
    -- Init0 -> opaque s3
    obtain ⟨s3, hstI0, hs3_pc, hs3_x6, hs3_x7, hs3_x28, hs3_reg, hs3_mem_out, hs3_dp00⟩ :
        ∃ s3, Steps image s2 4 4 s3 ∧
          s3.pc = base + BitVec.ofNat 64 (4 * 28) ∧
          s3.getReg .x6 = 1#64 ∧
          s3.getReg .x7 = BitVec.ofNat 64 (dpPtr + stride + 8 * 0) ∧
          s3.getReg .x28 = BitVec.ofNat 64 w ∧
          RegsPreserved [.x6, .x7, .x28] s2 s3 ∧
          MemEqOutside [(dpPtr, dpPtr + 8)] s2 s3 ∧
          s3.getMem (BitVec.ofNat 64 dpPtr) = 1#64 := by
      have hobl : wbdSymInit0.res.obligs s2 := by
        simp only [Result.obligs, wbdSymInit0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hs2_x19, BitVec.add_zero, and_true, true_and]
        exact accessValid_wbdAddr dpPtr (by omega) (by omega)
      have hst := symRun_reloc wbdSymInit0 wbdIndepInit0 hsubInit0 s2 hs2_pc hobl
      refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved wbdPresInit0 s2 _, ?_, ?_⟩
      · simp only [SymState.toState_pc, wbdSymInit0.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) 16#64
      · simp [SymState.toState_getReg, wbdSymInit0.res, RegFile.get, E.eval]
      · simp only [SymState.toState_getReg, wbdSymInit0.res, RegFile.get, E.eval, BinOp.eval, hs2_x19, hs2_x20]
        rw [← BitVec.ofNat_add]; simp
      · simp only [SymState.toState_getReg, wbdSymInit0.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, hs2_x9]
      · apply SymState.memEqOutside s2 _
        intro kv hkv a ha
        simp only [wbdSymInit0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hs2_x19, BitVec.add_zero]
        intro heq; subst heq; have h1 := ha (dpPtr, dpPtr + 8) (by simp)
        rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
      · simp only [SymState.toState_getMem, wbdSymInit0.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hs2_x19, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
    -- R1 loop -> opaque s4
    obtain ⟨s4, hstR1, hs4_pc, hreg4', hmem4', hwrR1⟩ :=
      wbd_r1_loop hsubR1 g (dpPtr + stride) rfl w 0 s3 (by omega) (by omega) hs3_pc hs3_x6 hs3_x7 hs3_x28
    have hreg24 : RegsPreserved [.x6, .x7, .x28] s2 s4 := hs3_reg.trans hreg4' (fun _ h => h) (by decide)
    have hs4_x19 : s4.getReg .x19 = BitVec.ofNat 64 dpPtr := (hreg24 .x19 (by decide)).trans hs2_x19
    have hs4_x20 : s4.getReg .x20 = BitVec.ofNat 64 stride := (hreg24 .x20 (by decide)).trans hs2_x20
    have hs4_x9  : s4.getReg .x9  = BitVec.ofNat 64 w := (hreg24 .x9 (by decide)).trans hs2_x9
    have hs4_x8  : s4.getReg .x8  = BitVec.ofNat 64 H := (hreg24 .x8 (by decide)).trans hs2_x8
    have hb8 : (BitVec.ofNat 64 w + 0xfffffffffffffffe#64) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * b) := by
      have h3m : (3#64 : Word).toNat % 64 = 3 := by decide
      rw [h3m, show (0xfffffffffffffffe#64 : Word) = -2#64 by decide, ← BitVec.sub_eq_add_neg,
        bv_ofNat_sub_nat hgeom.1, show w - 2 = b by omega]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    have haddr_1b : (BitVec.ofNat 64 dpPtr + BitVec.ofNat 64 stride) +
        ((BitVec.ofNat 64 w + 0xfffffffffffffffe#64) <<< ((3#64 : Word).toNat % 64)) =
        BitVec.ofNat 64 (dpPtr + stride + 8 * b) := by
      rw [hb8, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have hoblAR1 : wbdSymAfterR1.res.obligs s4 := by
      simp only [Result.obligs, wbdSymAfterR1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hs4_x19, hs4_x20, hs4_x9, haddr_1b, BitVec.add_zero, and_true, true_and]
      exact accessValid_wbdAddr (dpPtr + stride + 8 * b) (by omega) (by omega)
    have hstAR1 := symRun_reloc wbdSymAfterR1 wbdIndepAfterR1 hsubAR1 s4 hs4_pc hoblAR1
    set s5 := wbdSymAfterR1.res.st.toState s4
      (wbdSymAfterR1.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 32) - 0x1000#64))
    have hs5_mem_out : MemEqOutside [(dpPtr, dpPtr + 2 * stride)] s2 s5 := by
      have h54 : MemEqOutside [(dpPtr + stride + 8 * b, dpPtr + stride + 8 * b + 8)] s4 s5 := by
        apply SymState.memEqOutside s4 _
        intro kv hkv a ha
        simp only [wbdSymAfterR1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hs4_x19, hs4_x20, hs4_x9, haddr_1b, BitVec.add_zero]
        intro heq; subst heq; have h1 := ha (dpPtr + stride + 8 * b, dpPtr + stride + 8 * b + 8) (by simp)
        rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
      intro a ha; have h1 := ha (dpPtr, dpPtr + 2 * stride) (by simp)
      rw [h54 a (by intro r hr; simp at hr; subst hr; omega),
          hmem4' a (by intro r hr; simp at hr; subst hr; omega),
          hs3_mem_out a (by intro r hr; simp at hr; subst hr; omega)]
    refine ⟨s5, Steps.of_eq ((hstI0.trans hstR1).trans hstAR1) rfl rfl, ?_, ?_, ?_, ?_, ?_,
      hreg24.trans (SymState.regsPreserved wbdPresAfterR1 s4 _) (by decide) (by decide),
      hs5_mem_out, ?_, ?_, ?_⟩
    · simp only [s5, SymState.toState_pc, wbdSymAfterR1.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 32)) 40#64
    · simp [s5, SymState.toState_getReg, wbdSymAfterR1.res, RegFile.get, E.eval]
    · simp only [s5, SymState.toState_getReg, wbdSymAfterR1.res, RegFile.get, E.eval, BinOp.eval, hs4_x19, hs4_x20]
      rw [← BitVec.ofNat_add]; simp
    · simp only [s5, SymState.toState_getReg, wbdSymAfterR1.res, RegFile.get, E.eval, BinOp.eval, hs4_x9, hb8]
    · simp only [s5, SymState.toState_getReg, wbdSymAfterR1.res, RegFile.get, E.eval, BinOp.eval, hs4_x8]
      rw [← BitVec.ofNat_add]
    · intro r hr u hu
      have h54_mem : s5.getMem (BitVec.ofNat 64 (dpPtr + r * stride + 8 * u)) =
          if BitVec.ofNat 64 (dpPtr + r * stride + 8 * u) = BitVec.ofNat 64 (dpPtr + stride + 8 * b)
          then 0#64 else s4.getMem (BitVec.ofNat 64 (dpPtr + r * stride + 8 * u)) := by
        simp only [s5, SymState.toState_getMem, wbdSymAfterR1.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hs4_x19, hs4_x20, hs4_x9, haddr_1b, BitVec.add_zero]
      rw [h54_mem]
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · have hne : BitVec.ofNat 64 (dpPtr + 0 * stride + 8 * u) ≠ BitVec.ofNat 64 (dpPtr + stride + 8 * b) := by
          intro heq; have h := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h; omega
        rw [if_neg hne, hmem4' _ (by intro rng hrng; simp at hrng; subst hrng
                                     rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        by_cases hu0 : u = 0
        · subst hu0; simp [dpCnt]; exact hs3_dp00
        · rw [hs3_mem_out _ (by intro rng hrng; simp at hrng; subst hrng
                                rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          rw [hmem02_dp _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          simp [dpCnt, hu0]
      · rw [dpCnt_one_val w b u (by omega)]
        by_cases hub : u = b
        · subst hub; simp
        · have hne : BitVec.ofNat 64 (dpPtr + 1 * stride + 8 * u) ≠ BitVec.ofNat 64 (dpPtr + stride + 8 * b) := by
            intro heq; have h := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h; omega
          rw [if_neg hne]
          by_cases huw : u < w
          · simp only [huw, hub, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            simpa using hwrR1 u (Nat.zero_le _) (by omega)
          · simp only [huw, false_and, ↓reduceIte]
            rw [hmem4' _ (by intro rng hrng; simp at hrng; subst hrng
                             rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
                hs3_mem_out _ (by intro rng hrng; simp at hrng; subst hrng
                                  rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
            exact hmem02_dp _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    · intro r hr neg hn1 hn2
      have hr_le : r * stride ≤ H * stride := Nat.mul_le_mul_right _ hr
      have hr_mod : (r * stride) % 8 = 0 := by
        have : stride = 8 * (stride / 8) := by omega
        rw [this, show r * (8 * (stride / 8)) = 8 * (r * (stride / 8)) by ring]; exact Nat.mul_mod_right 8 _
      have hne_1b : BitVec.ofNat 64 (dpPtr + r * stride - 8 * neg) ≠ BitVec.ofNat 64 (dpPtr + stride + 8 * b) := by
        intro heq; have h := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h
        by_cases hr1 : r ≤ 1
        · have : r * stride ≤ stride := by rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> omega
          omega
        · have h2s : 2 * stride ≤ r * stride := Nat.mul_le_mul_right _ (by omega)
          omega
      have h54_mem : s5.getMem (BitVec.ofNat 64 (dpPtr + r * stride - 8 * neg)) =
          s4.getMem (BitVec.ofNat 64 (dpPtr + r * stride - 8 * neg)) := by
        simp only [s5, SymState.toState_getMem, wbdSymAfterR1.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hs4_x19, hs4_x20, hs4_x9, haddr_1b, BitVec.add_zero, hne_1b, ↓reduceIte]
      rw [h54_mem,
          hmem4' _ (by intro rng hrng; simp at hrng; subst hrng
                       rw [bv_ofNat_toNat_of_lt (by omega)]
                       by_cases hr1 : r ≤ 1
                       · have : r * stride ≤ stride := by rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> omega
                         omega
                       · have h2s : 2 * stride ≤ r * stride := Nat.mul_le_mul_right _ (by omega)
                         omega),
          hs3_mem_out _ (by intro rng hrng; simp at hrng; subst hrng
                            rw [bv_ofNat_toNat_of_lt (by omega)]
                            by_cases hr0 : r = 0
                            · subst hr0; omega
                            · have h1s : stride ≤ r * stride := Nat.le_mul_of_pos_left _ (by omega)
                              omega)]
      exact hmem02_dp _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    · intro r hr1 hr2 u hu
      have hr1_le : (r + 1) * stride ≤ (H + 1) * stride := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hr1_le
      have h2_le : 2 * stride ≤ r * stride := Nat.mul_le_mul_right _ hr1
      have hr_mod : (r * stride) % 8 = 0 := by
        have : stride = 8 * (stride / 8) := by omega
        rw [this, show r * (8 * (stride / 8)) = 8 * (r * (stride / 8)) by ring]; exact Nat.mul_mod_right 8 _
      rw [hs5_mem_out _ (by intro rng hrng; simp at hrng; subst hrng
                            rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hmem02_dp _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  -- Phase 4: wbd_rows_loop (rows 2..H) -> opaque s6 at base + 4*87
  obtain ⟨s6, hstRows, hs6_pc, hs6_x16, hreg6', hmem6', hdp6, hpad6⟩ :=
    wbd_rows_loop hsubRPre hsubRCap hsubRSet hsubC0 hsubC1 hsubC2 hsubC3 hsubRPost g (H - 1) 2 s5
      le_rfl (by omega) (by omega) hs5_pc
      ((hreg25 .x8 (by decide)).trans hs2_x8) ((hreg25 .x9 (by decide)).trans hs2_x9)
      ((hreg25 .x18 (by decide)).trans hs2_x18) ((hreg25 .x19 (by decide)).trans hs2_x19)
      ((hreg25 .x20 (by decide)).trans hs2_x20) hs5_x15 hs5_x16 hs5_x17 hs5_x31
      hdone5 hpad5 hzero5
  have hreg26 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s2 s6 :=
    hreg25.trans hreg6' (by decide) (by decide)
  -- Phase 5: wbdBlkPrefSetup -> opaque s7 at base + 4*99
  obtain ⟨s7, hstPSet, hs7_pc, hs7_x5, hs7_x6, hs7_x7, hs7_x28, hs7_x29, hs7_x30, hs7_x10, hs7_x11, hs7_reg, hs7_mem⟩ :
      ∃ s7, Steps image s6 12 12 s7 ∧
        s7.pc = base + BitVec.ofNat 64 (4 * 99) ∧
        s7.getReg .x5 = BitVec.ofNat 64 (dpPtr + H * stride + 8 * 0) ∧
        s7.getReg .x6 = BitVec.ofNat 64 (dpPtr + H * stride + 8 * (V - 0)) ∧
        s7.getReg .x7 = BitVec.ofNat 64 (dpPtr + (H - 1) * stride + 8 * 0 - 8 * b) ∧
        s7.getReg .x28 = BitVec.ofNat 64 (dpPtr + (H - 1) * stride + 8 * (V - 0) - 8 * b) ∧
        s7.getReg .x29 = BitVec.ofNat 64 (prefBase + 16 * (0 + 1)) ∧
        s7.getReg .x30 = BitVec.ofNat 64 nHalf ∧
        s7.getReg .x10 = BitVec.ofNat 64 (mitmPref w b H V 0 % 2 ^ 64) ∧
        s7.getReg .x11 = BitVec.ofNat 64 (mitmPref w b H V 0 / 2 ^ 64) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] s6 s7 ∧
        (∀ a, s7.getMem a = s6.getMem a) := by
    have hst := symRun_reloc wbdSymPrefSetup wbdIndepPrefSetup hsubPSet s6 hs6_pc trivial
    have hs6_x18 : s6.getReg .x18 = BitVec.ofNat 64 V := (hreg26 .x18 (by decide)).trans hs2_x18
    have hs6_x20 : s6.getReg .x20 = BitVec.ofNat 64 stride := (hreg26 .x20 (by decide)).trans hs2_x20
    have hs6_x21 : s6.getReg .x21 = BitVec.ofNat 64 prefBase := (hreg26 .x21 (by decide)).trans hs2_x21
    have hs6_x17 : s6.getReg .x17 = BitVec.ofNat 64 (8 * b) := (hreg6' .x17 (by decide)).trans hs5_x17
    have hV8 : BitVec.ofNat 64 V <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * V) := by
      have h3m : (3#64 : Word).toNat % 64 = 3 := by decide
      rw [h3m]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    have hV2 : BitVec.ofNat 64 V >>> ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 (V / 2) := by
      have h1m : (1#64 : Word).toNat % 64 = 1 := by decide
      rw [h1m]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hsubH : (BitVec.ofNat 64 (dpPtr + H * stride) - BitVec.ofNat 64 stride) - BitVec.ofNat 64 (8 * b) =
        BitVec.ofNat 64 (dpPtr + (H - 1) * stride + 8 * 0 - 8 * b) := by
      have hle : stride ≤ H * stride := Nat.le_mul_of_pos_left _ (by omega)
      rw [bv_ofNat_sub_nat (by omega), bv_ofNat_sub_nat (by omega)]; congr 1; omega
    refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      SymState.regsPreserved wbdPresPrefSetup s6 _, SymState.memEq_of_nil wbdMemNilPrefSetup s6 _⟩
    · simp only [SymState.toState_pc, wbdSymPrefSetup.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 87)) 48#64
    · simp only [SymState.toState_getReg, wbdSymPrefSetup.res, RegFile.get, E.eval, BinOp.eval, hs6_x16]
      change BitVec.ofNat 64 (dpPtr + H * stride) = _; simp
    · simp only [SymState.toState_getReg, wbdSymPrefSetup.res, RegFile.get, E.eval, BinOp.eval, hs6_x16, hs6_x18, hV8]
      change BitVec.ofNat 64 (dpPtr + H * stride) + BitVec.ofNat 64 (8 * V) = _; rw [← BitVec.ofNat_add]; simp
    · simp only [SymState.toState_getReg, wbdSymPrefSetup.res, RegFile.get, E.eval, BinOp.eval, hs6_x16, hs6_x20, hs6_x17]
      exact hsubH
    · simp only [SymState.toState_getReg, wbdSymPrefSetup.res, RegFile.get, E.eval, BinOp.eval, hs6_x16, hs6_x20, hs6_x17, hs6_x18, hV8]
      change (BitVec.ofNat 64 (dpPtr + H * stride) - BitVec.ofNat 64 stride - BitVec.ofNat 64 (8 * b)) + BitVec.ofNat 64 (8 * V) = _
      rw [hsubH, ← BitVec.ofNat_add]; congr 1; omega
    · simp only [SymState.toState_getReg, wbdSymPrefSetup.res, RegFile.get, E.eval, BinOp.eval, hs6_x21]
      rw [← BitVec.ofNat_add]
    · simp only [SymState.toState_getReg, wbdSymPrefSetup.res, RegFile.get, E.eval, BinOp.eval, hs6_x18, hV2]
      rw [← BitVec.ofNat_add, ← hgeom.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    · simp [SymState.toState_getReg, wbdSymPrefSetup.res, RegFile.get, E.eval, mitmPref]
    · simp [SymState.toState_getReg, wbdSymPrefSetup.res, RegFile.get, E.eval, mitmPref]
  -- Phase 6: wbd_pref_loop -> opaque s8 at base + 4*128
  obtain ⟨kp, cp, s8, hkp, hcp, hstPref, hs8_pc, hreg8', hmem8', hwrPref⟩ :=
    wbd_pref_loop hsubPA hsubPB hsubPE g nHalf 0 s7 (by omega) (by omega) hs7_pc
      ((hs7_reg .x8 (by decide)).trans ((hreg26 .x8 (by decide)).trans hs2_x8))
      hs7_x5 hs7_x6 hs7_x7 hs7_x28 hs7_x29 hs7_x30 hs7_x10 hs7_x11
      (fun r hr u hu => by rw [hs7_mem]; exact hdp6 r hr u hu)
      (fun r hr neg hn1 hn2 => by rw [hs7_mem]; exact hpad6 r hr neg hn1 hn2)
  have hreg28 : RegsPreserved wotsBuildDpClob s2 s8 := by
    intro r hr
    have h6 : r ∉ ([.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x28, .x29, .x30, .x31] : List Reg) := by
      cases r <;> first | exact absurd hr (by decide) | decide
    have h7 : r ∉ ([.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] : List Reg) := by
      cases r <;> first | exact absurd hr (by decide) | decide
    have h8 : r ∉ ([.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] : List Reg) := by
      cases r <;> first | exact absurd hr (by decide) | decide
    exact (hreg8' r h8).trans ((hs7_reg r h7).trans (hreg26 r h6))
  have hmem28 : MemEqOutside [(wotsGrpDpBase g, wotsGrpEnd g)] s2 s8 := by
    intro a ha
    have h1 := ha (wotsGrpDpBase g, wotsGrpEnd g) (by simp)
    have hdp2_le : dpPtr + 2 * stride ≤ wotsGrpEnd g := by
      have : dpPtr + 2 * stride ≤ wotsGrpDpBase g + 3 * stride := by omega
      have h3 : 3 * stride ≤ (H + 1) * stride := Nat.mul_le_mul_right _ (by omega)
      omega
    change MemEqOutside [(dpPtr + 2 * stride, wotsGrpDpBase g + (H + 1) * stride)] s5 s6 at hmem6'
    change MemEqOutside [(prefBase + 16 * (0 + 1), prefBase + 16 * (nHalf + 1))] s7 s8 at hmem8'
    rw [hmem8' a (by intro r hr; simp at hr; subst hr; omega), hs7_mem,
        hmem6' a (by intro r hr; simp at hr; subst hr; omega),
        hs5_mem_out a (by intro r hr; simp at hr; subst hr; omega)]
  -- Phase 7: Epilogue + ret via `wbd_epilogue`
  have hs8_sp : s8.getReg .x2 = sp + 0xffffffffffffffd0#64 := (hreg28 .x2 (by decide)).trans hs2_sp
  have hmem_sp_eq : ∀ k ≤ 48, s8.getMem (sp - BitVec.ofNat 64 k) = s2.getMem (sp - BitVec.ofNat 64 k) := by
    intro k hk
    exact hmem28 _ (by intro r hr; simp at hr; subst hr
                       rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hs8_saved : s8.getMem (sp - 48#64) = s.getReg .x8 ∧ s8.getMem (sp - 40#64) = s.getReg .x9 ∧
      s8.getMem (sp - 32#64) = s.getReg .x18 ∧ s8.getMem (sp - 24#64) = s.getReg .x19 ∧
      s8.getMem (sp - 16#64) = s.getReg .x20 ∧ s8.getMem (sp - 8#64) = s.getReg .x21 :=
    ⟨(hmem_sp_eq 48 (by omega)).trans hs2_saved.1, (hmem_sp_eq 40 (by omega)).trans hs2_saved.2.1,
     (hmem_sp_eq 32 (by omega)).trans hs2_saved.2.2.1, (hmem_sp_eq 24 (by omega)).trans hs2_saved.2.2.2.1,
     (hmem_sp_eq 16 (by omega)).trans hs2_saved.2.2.2.2.1, (hmem_sp_eq 8 (by omega)).trans hs2_saved.2.2.2.2.2⟩
  have hreg_08 : RegsPreserved (wotsBuildDpClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21]) s s8 := by
    intro r hr
    have h1 : r ∉ wotsBuildDpClob := fun h => hr (List.mem_append_left _ h)
    have h2 : r ∉ ([.x2, .x8, .x9, .x18, .x19, .x20, .x21] : List Reg) := fun h => hr (List.mem_append_right _ h)
    exact (hreg28 r h1).trans (hreg2 r h2)
  obtain ⟨t, hstEpilRet, ht_pc, ht_reg, ht_mem⟩ :=
    wbd_epilogue hcode hsubEpil hret hsp s s8 hs8_pc hs8_sp hs8_saved hreg_08 rfl
  have ht_dp : WotsDpTableAt g t := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr u hu
      have hr1 : (r + 1) * stride ≤ (H + 1) * stride := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hr1
      have hq : u < qMax := hu
      change t.getMem (BitVec.ofNat 64 (dpPtr + r * stride + 8 * u)) = _
      change MemEqOutside [(prefBase + 16 * (0 + 1), prefBase + 16 * (nHalf + 1))] s7 s8 at hmem8'
      rw [ht_mem, hmem8' _ (by intro rng hrng; simp at hrng; subst hrng
                               rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hs7_mem]
      exact hdp6 r hr u hu
    · intro r hr neg hn1 hn2
      have hr1 : r * stride ≤ H * stride := Nat.mul_le_mul_right _ hr
      change t.getMem (BitVec.ofNat 64 (dpPtr + r * stride - 8 * neg)) = _
      change MemEqOutside [(prefBase + 16 * (0 + 1), prefBase + 16 * (nHalf + 1))] s7 s8 at hmem8'
      rw [ht_mem, hmem8' _ (by intro rng hrng; simp at hrng; subst hrng
                               rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hs7_mem]
      exact hpad6 r hr neg hn1 hn2
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.mul_zero, Nat.add_zero, mitmPref, Nat.zero_mod, Nat.zero_div]
        have hdp2_le : dpPtr + 2 * stride ≤ prefBase := by
          have : 3 * stride ≤ (H + 1) * stride := Nat.mul_le_mul_right _ (by omega)
          omega
        have hfr : ∀ off < 2, t.getMem (BitVec.ofNat 64 (prefBase + 8 * off)) = 0#64 := by
          intro off hoff
          change MemEqOutside [(dpPtr + 2 * stride, wotsGrpDpBase g + (H + 1) * stride)] s5 s6 at hmem6'
          change MemEqOutside [(prefBase + 16 * (0 + 1), prefBase + 16 * (nHalf + 1))] s7 s8 at hmem8'
          rw [ht_mem, hmem8' _ (by intro rng hrng; simp at hrng; subst hrng
                                   rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              hs7_mem, hmem6' _ (by intro rng hrng; simp at hrng; subst hrng
                                    rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              hs5_mem_out _ (by intro rng hrng; simp at hrng; subst hrng
                                rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          exact hmem02_dp _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        exact ⟨by simpa using hfr 0 (by omega), by simpa using hfr 1 (by omega)⟩
      · simpa [ht_mem] using hwrPref k (by omega) hk
  have ht_mem_out : MemEqOutside (wotsBuildDpMem g sp) s t := by
    intro a ha
    have h1 := ha (wotsGrpDpBase g, wotsGrpEnd g) (by simp [wotsBuildDpMem])
    have h2 := ha (sp.toNat - 48, sp.toNat) (by simp [wotsBuildDpMem])
    rw [ht_mem, hmem28 a (by intro r hr; simp at hr; subst hr; exact h1),
        hs2_mem_out a (by intro r hr; simp at hr; subst hr; exact h2)]
  have hstAll := (((((hst2.trans hst35).trans hstRows).trans hstPSet).trans hstPref).trans hstEpilRet)
  have hbounds :
      (8 + (if g = 0 then 9 else 7)) + (4 + 4 * w + 10) + wbdRowsSteps w V 2 (H - 1) + 12 + kp + 8 ≤
        wotsBuildDpMaxSteps g ∧
      (8 + (if g = 0 then 9 else 7)) + (4 + 4 * w + 10) + wbdRowsCycles w V 2 (H - 1) + 12 + cp + 8 ≤
        wotsBuildDpMaxCycles g := by
    rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
    · have hrS : wbdRowsSteps 65 521 2 9 = 23358 := by decide
      have hrC : wbdRowsCycles 65 521 2 9 = 23385 := by decide
      have hpS : wbdPrefSteps 63 0 261 = 7128 := by decide
      have hpC : wbdPrefCycles 63 0 261 = 11259 := by decide
      simp only [H, w, b, V, nHalf, wotsGrpH, wotsGrpW, wotsGrpB, wotsGrpV, wotsGrpNHalf,
        wotsBuildDpMaxSteps, wotsBuildDpMaxCycles, ↓reduceIte] at hkp hcp ⊢
      rw [show (10 - 1 : Nat) = 9 from rfl, hrS, hrC]
      rw [hpS] at hkp; rw [hpC] at hcp; omega
    · have hrS : wbdRowsSteps 43 402 2 10 = 18922 := by decide
      have hrC : wbdRowsCycles 43 402 2 10 = 18952 := by decide
      have hpS : wbdPrefSteps 41 0 202 = 5571 := by decide
      have hpC : wbdPrefCycles 41 0 202 = 8838 := by decide
      simp only [H, w, b, V, nHalf, wotsGrpH, wotsGrpW, wotsGrpB, wotsGrpV, wotsGrpNHalf,
        wotsBuildDpMaxSteps, wotsBuildDpMaxCycles, one_ne_zero, ↓reduceIte] at hkp hcp ⊢
      rw [show (11 - 1 : Nat) = 10 from rfl, hrS, hrC]
      rw [hpS] at hkp; rw [hpC] at hcp; omega
  exact ⟨_, _, t, hbounds.1, hbounds.2, Steps.of_eq hstAll rfl rfl,
    ht_pc, ht_dp, ht_reg, ht_mem_out⟩

/-! ============================================================================
    SECTION 3: `divmod128_64`, `unrank_half0`, and `unrank_half1`
    ============================================================================ -/

/-- Exact set of registers clobbered by `divmod128_64` (preserves `a2..a7, s0..s11, sp, ra`). -/
def divmod128_64Clob : List Reg := [.x5, .x6, .x7, .x10, .x11]

private def dmBlkInit : List (BitVec 32) := (divmod128_64Code.drop 0).take 2
private def dmBlkStep : List (BitVec 32) := (divmod128_64Code.drop 2).take 6
private def dmBlkSub  : List (BitVec 32) := (divmod128_64Code.drop 8).take 2
private def dmBlkLoop : List (BitVec 32) := (divmod128_64Code.drop 10).take 2
private def dmBlkEnd  : List (BitVec 32) := (divmod128_64Code.drop 12).take 2

shrincs_block dmSymInit := symRun {} dmBlkInit 0x1000#64 6
shrincs_block dmSymStep := symRun {} dmBlkStep 0x1000#64 10
shrincs_block dmSymSub  := symRun {} dmBlkSub  0x1000#64 6
shrincs_block dmSymLoop := symRun {} dmBlkLoop 0x1000#64 6
shrincs_block dmSymEnd  := symRun {} dmBlkEnd  0x1000#64 6

private theorem dmIndepInit : allPcIndep dmBlkInit = true := rfl
private theorem dmIndepStep : allPcIndep dmBlkStep = true := rfl
private theorem dmIndepSub  : allPcIndep dmBlkSub  = true := rfl
private theorem dmIndepLoop : allPcIndep dmBlkLoop = true := rfl
private theorem dmIndepEnd  : allPcIndep dmBlkEnd  = true := rfl

private theorem dmPresInit : regFilePreserved [.x5, .x6] dmSymInit.res.st.regs = true := rfl
private theorem dmPresStep : regFilePreserved [.x5, .x7, .x10, .x11] dmSymStep.res.st.regs = true := rfl
private theorem dmPresSub  : regFilePreserved [.x5, .x10] dmSymSub.res.st.regs = true := rfl
private theorem dmPresLoop : regFilePreserved [.x6] dmSymLoop.res.st.regs = true := rfl
private theorem dmPresEnd  : regFilePreserved [.x10, .x11] dmSymEnd.res.st.regs = true := rfl

private theorem dmMemNilInit : dmSymInit.res.st.mem = [] := rfl
private theorem dmMemNilStep : dmSymStep.res.st.mem = [] := rfl
private theorem dmMemNilSub  : dmSymSub.res.st.mem  = [] := rfl
private theorem dmMemNilLoop : dmSymLoop.res.st.mem = [] := rfl
private theorem dmMemNilEnd  : dmSymEnd.res.st.mem  = [] := rfl

private theorem bv_shl1_or_bit {r b : Nat} (_hr : r < 2 ^ 63) (hb : b < 2) :
    (BitVec.ofNat 64 r <<< ((1#64 : Word).toNat % 64)) ||| BitVec.ofNat 64 b =
      BitVec.ofNat 64 (2 * r + b) := by
  have h1m : (1#64 : Word).toNat % 64 = 1 := by decide
  rw [h1m]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  cases i with
  | zero =>
    simp only [Nat.not_lt_zero, Nat.lt_irrefl, Nat.zero_lt_one, decide_true, Bool.not_true,
      Bool.false_and, Bool.false_or, Nat.testBit_zero]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp [Nat.mul_mod_right]
  | succ i' =>
    have hb0 : b.testBit (i' + 1) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le i'))))
    simp only [hb0, Bool.or_false, show ¬ (i' + 1 < 1) by omega, decide_false, Bool.not_false,
      Bool.true_and, Nat.add_sub_cancel]
    have hdiv : (2 * r + b) / 2 = r := by omega
    rw [Nat.testBit_succ, hdiv]
    simp [hi, show i' < 64 by omega]

private theorem bv_shl1_ofNat (x : Nat) :
    BitVec.ofNat 64 x <<< ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 (2 * x) := by
  have h1m : (1#64 : Word).toNat % 64 = 1 := by decide
  rw [h1m]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_one]
  rw [Nat.mul_comm (x % 2 ^ 64) 2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem dm128_loop_spec {image : Image} {base : Word}
    (hsubStep : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) dmBlkStep)
    (hsubSub  : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) dmBlkSub)
    (hsubLoop : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) dmBlkLoop)
    (hi lo d : Nat) (hhi : hi < d) (hd : d < 2 ^ 63) (_hlo : lo < 2 ^ 64) :
    ∀ rem (s : MachineState),
      0 < rem → rem ≤ 64 →
      let k := 64 - rem
      let X := hi * 2 ^ 64 + lo
      s.pc = base + BitVec.ofNat 64 (4 * 2) →
      s.getReg .x10 = BitVec.ofNat 64 ((X / 2 ^ rem) % d) →
      s.getReg .x11 = BitVec.ofNat 64 ((lo % 2 ^ rem) * 2 ^ k) →
      s.getReg .x12 = BitVec.ofNat 64 d →
      s.getReg .x5 = BitVec.ofNat 64 ((X / 2 ^ rem) / d) →
      s.getReg .x6 = BitVec.ofNat 64 rem →
      ∃ st cy t, st ≤ 10 * rem ∧ cy ≤ 10 * rem ∧
        Steps image s st cy t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 12) ∧
        t.getReg .x10 = BitVec.ofNat 64 (X % d) ∧
        t.getReg .x5 = BitVec.ofNat 64 (X / d) ∧
        RegsPreserved divmod128_64Clob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero => intro _ h0; omega
  | succ rem ih =>
    intro s _ hrem k X hpc hx10 hx11 hx12 hx5 hx6
    have hd_pos : 0 < d := by omega
    have hX_split : X / 2 ^ rem = 2 * (X / 2 ^ (rem + 1)) + (lo % 2 ^ (rem + 1)) / 2 ^ rem := by
      have h1 : X / 2 ^ (rem + 1) = (X / 2 ^ rem) / 2 := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have h2 : (X / 2 ^ rem) % 2 = (lo % 2 ^ (rem + 1)) / 2 ^ rem := by
        have hpow : 2 ^ 64 = 2 ^ (rem + 1) * 2 ^ (64 - (rem + 1)) := by
          rw [← pow_add]; congr 1; omega
        have hXmod : X % 2 ^ (rem + 1) = lo % 2 ^ (rem + 1) := by
          change (hi * 2 ^ 64 + lo) % 2 ^ (rem + 1) = lo % 2 ^ (rem + 1)
          rw [hpow, show hi * (2 ^ (rem + 1) * 2 ^ (64 - (rem + 1))) =
            (hi * 2 ^ (64 - (rem + 1))) * 2 ^ (rem + 1) by ring,
            Nat.add_comm, Nat.add_mul_mod_self_right]
        have h3 : (X / 2 ^ rem) % 2 = (X % 2 ^ (rem + 1)) / 2 ^ rem := by
          have hd1 := Nat.div_add_mod X (2 ^ (rem + 1))
          have h2p : 2 ^ (rem + 1) = 2 ^ rem * 2 := pow_succ 2 rem
          have hstep : X / 2 ^ rem = 2 * (X / (2 ^ rem * 2)) + X % (2 ^ rem * 2) / 2 ^ rem := by
            conv_lhs => rw [← hd1, h2p]
            rw [show 2 ^ rem * 2 * (X / (2 ^ rem * 2)) = (2 * (X / (2 ^ rem * 2))) * 2 ^ rem by ring,
              Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) rem), Nat.add_comm]
          rw [hstep, Nat.mul_add_mod_self_left, h2p]
          have hlt2 : X % (2 ^ rem * 2) / 2 ^ rem < 2 := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 2) rem), Nat.mul_comm]
            exact Nat.mod_lt X (by positivity)
          exact Nat.mod_eq_of_lt hlt2
        rw [h3, hXmod]
      rw [h1, ← h2]; exact (Nat.div_add_mod (X / 2 ^ rem) 2).symm
    set bit := (lo % 2 ^ (rem + 1)) / 2 ^ rem
    have hbit_lt : bit < 2 := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 2) rem), Nat.mul_comm, ← pow_succ]
      exact Nat.mod_lt lo (pow_pos (by decide : 0 < 2) (rem + 1))
    have hshift_lt : (lo % 2 ^ (rem + 1)) * 2 ^ k < 2 ^ 64 := by
      have h1 : lo % 2 ^ (rem + 1) < 2 ^ (rem + 1) := Nat.mod_lt lo (pow_pos (by decide : 0 < 2) (rem + 1))
      have h2 : 2 ^ (rem + 1) * 2 ^ k = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by decide : 0 < 2) k)) (le_of_eq h2)
    have hmsb : BitVec.ofNat 64 ((lo % 2 ^ (rem + 1)) * 2 ^ k) >>> ((63#64 : Word).toNat % 64) =
        BitVec.ofNat 64 bit := by
      have h63 : (63#64 : Word).toNat % 64 = 63 := by decide
      rw [h63]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hshift_lt, bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ 63 = 2 ^ rem * 2 ^ k := by rw [← pow_add]; congr 1; omega
      rw [hpow, Nat.mul_div_mul_right _ _ (pow_pos (by decide : 0 < 2) k)]
    have ha1_next : BitVec.ofNat 64 ((lo % 2 ^ (rem + 1)) * 2 ^ k) <<< ((1#64 : Word).toNat % 64) =
        BitVec.ofNat 64 ((lo % 2 ^ rem) * 2 ^ (64 - rem)) := by
      rw [bv_shl1_ofNat]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : lo % 2 ^ (rem + 1) = bit * 2 ^ rem + lo % 2 ^ rem := by
        have hdm := Nat.div_add_mod (lo % 2 ^ (rem + 1)) (2 ^ rem)
        have hmod : lo % 2 ^ (rem + 1) % 2 ^ rem = lo % 2 ^ rem :=
          Nat.mod_mod_of_dvd lo (Nat.pow_dvd_pow 2 (Nat.le_succ rem))
        rw [hmod, Nat.mul_comm (2 ^ rem)] at hdm; exact hdm.symm
      have h2 : 2 ^ rem * (2 * 2 ^ k) = 2 ^ 64 := by
        rw [show 2 ^ rem * (2 * 2 ^ k) = (2 ^ rem * 2) * 2 ^ k by ring, ← pow_succ, ← pow_add]; congr 1; omega
      have h3 : 2 * ((lo % 2 ^ (rem + 1)) * 2 ^ k) =
          (lo % 2 ^ rem) * 2 ^ (64 - rem) + bit * 2 ^ 64 := by
        rw [h1, show 2 ^ (64 - rem) = 2 * 2 ^ k by rw [show 64 - rem = k + 1 by omega, pow_succ, Nat.mul_comm]]
        calc 2 * ((bit * 2 ^ rem + lo % 2 ^ rem) * 2 ^ k)
            = lo % 2 ^ rem * (2 * 2 ^ k) + bit * (2 ^ rem * (2 * 2 ^ k)) := by ring
          _ = lo % 2 ^ rem * (2 * 2 ^ k) + bit * 2 ^ 64 := by rw [h2]
      rw [h3, Nat.add_mul_mod_self_right]
    set qOld := (X / 2 ^ (rem + 1)) / d
    set rOld := (X / 2 ^ (rem + 1)) % d
    set rCand := 2 * rOld + bit
    have hrOld_lt : rOld < d := Nat.mod_lt _ hd_pos
    have hrCand_lt : rCand < 2 * d := by omega
    have hdiv_step : X / 2 ^ rem = (2 * qOld) * d + rCand := by
      have hdm := Nat.div_add_mod (X / 2 ^ (rem + 1)) d
      rw [hX_split]; change 2 * (X / 2 ^ (rem + 1)) + bit = (2 * qOld) * d + (2 * rOld + bit)
      have : X / 2 ^ (rem + 1) = d * qOld + rOld := hdm.symm
      rw [this]; ring
    -- Step + optional Sub -> opaque s2 at pc = base + 4*10
    obtain ⟨st1, cy1, s2, hst1_le, hcy1_le, hst1, hs2_pc, hs2_a0, hs2_a1, hs2_t0, hreg1, hmem1⟩ :
        ∃ st1 cy1 s2, st1 ≤ 8 ∧ cy1 ≤ 8 ∧ Steps image s st1 cy1 s2 ∧
          s2.pc = base + BitVec.ofNat 64 (4 * 10) ∧
          s2.getReg .x10 = BitVec.ofNat 64 ((X / 2 ^ rem) % d) ∧
          s2.getReg .x11 = BitVec.ofNat 64 ((lo % 2 ^ rem) * 2 ^ (64 - rem)) ∧
          s2.getReg .x5 = BitVec.ofNat 64 ((X / 2 ^ rem) / d) ∧
          RegsPreserved [.x5, .x7, .x10, .x11] s s2 ∧ (∀ a, s2.getMem a = s.getMem a) := by
      have hstS := symRun_reloc dmSymStep dmIndepStep hsubStep s hpc trivial
      set s1 := dmSymStep.res.st.toState s
        (dmSymStep.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
      have hs1_reg : RegsPreserved [.x5, .x7, .x10, .x11] s s1 := SymState.regsPreserved dmPresStep s _
      have hs1_mem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dmMemNilStep s _
      have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 rCand := by
        simp only [s1, SymState.toState_getReg, dmSymStep.res, RegFile.get, E.eval, BinOp.eval,
          hx10, hx11, hmsb]
        exact bv_shl1_or_bit (by omega) hbit_lt
      have hs1_a1 : s1.getReg .x11 = BitVec.ofNat 64 ((lo % 2 ^ rem) * 2 ^ (64 - rem)) := by
        simp only [s1, SymState.toState_getReg, dmSymStep.res, RegFile.get, E.eval, BinOp.eval, hx11]
        exact ha1_next
      have hs1_t0 : s1.getReg .x5 = BitVec.ofNat 64 (2 * qOld) := by
        simp only [s1, SymState.toState_getReg, dmSymStep.res, RegFile.get, E.eval, BinOp.eval, hx5]
        exact bv_shl1_ofNat qOld
      have ha0_expr : (s.getReg .x10 <<< ((1#64 : Word).toNat % 64)) |||
          (s.getReg .x11 >>> ((63#64 : Word).toNat % 64)) = BitVec.ofNat 64 rCand := by
        simpa [s1, SymState.toState_getReg, dmSymStep.res, RegFile.get, E.eval, BinOp.eval] using hs1_a0
      have hult_iff : BitVec.ult (BitVec.ofNat 64 rCand) (BitVec.ofNat 64 d) = decide (rCand < d) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hlt : rCand < d
      · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 10) := by
          simp only [s1, SymState.toState_pc, dmSymStep.res, E.eval, BinOp.eval, CmpOp.eval,
            ha0_expr, hx12, hult_iff, hlt, decide_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 2)) 32#64
        have hq_eq : (X / 2 ^ rem) / d = 2 * qOld := by
          rw [hdiv_step, Nat.mul_comm (2 * qOld) d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hr_eq : (X / 2 ^ rem) % d = rCand := by
          rw [hdiv_step, Nat.mul_comm (2 * qOld) d, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        exact ⟨6, 6, s1, by omega, by omega, Steps.of_eq hstS rfl rfl, hs1_pc,
          by rw [hr_eq]; exact hs1_a0, hs1_a1, by rw [hq_eq]; exact hs1_t0, hs1_reg, hs1_mem⟩
      · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 8) := by
          simp only [s1, SymState.toState_pc, dmSymStep.res, E.eval, BinOp.eval, CmpOp.eval,
            ha0_expr, hx12, hult_iff, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 2)) 24#64
        have hstSub := symRun_reloc dmSymSub dmIndepSub hsubSub s1 hs1_pc trivial
        set s2 := dmSymSub.res.st.toState s1
          (dmSymSub.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
        have hs2_reg' : RegsPreserved [.x5, .x10] s1 s2 := SymState.regsPreserved dmPresSub s1 _
        have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 10) := by
          simp only [s2, SymState.toState_pc, dmSymSub.res, E.eval, BinOp.eval, CmpOp.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 8#64
        have hq_eq : (X / 2 ^ rem) / d = 2 * qOld + 1 := by
          have h1 : X / 2 ^ rem = d * (2 * qOld + 1) + (rCand - d) := by
            rw [hdiv_step, Nat.mul_comm (2 * qOld) d, Nat.mul_add, Nat.mul_one]; omega
          rw [h1, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hr_eq : (X / 2 ^ rem) % d = rCand - d := by
          have h1 : X / 2 ^ rem = d * (2 * qOld + 1) + (rCand - d) := by
            rw [hdiv_step, Nat.mul_comm (2 * qOld) d, Nat.mul_add, Nat.mul_one]; omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        refine ⟨8, 8, s2, le_rfl, le_rfl, Steps.of_eq (hstS.trans hstSub) rfl rfl, hs2_pc, ?_,
          (hs2_reg' .x11 (by decide)).trans hs1_a1, ?_,
          hs1_reg.trans hs2_reg' (fun _ h => h) (by decide),
          fun a => (SymState.memEq_of_nil dmMemNilSub s1 _ a).trans (hs1_mem a)⟩
        · simp only [s2, SymState.toState_getReg, dmSymSub.res, RegFile.get, E.eval, BinOp.eval,
            hs1_a0, (hs1_reg .x12 (by decide)).trans hx12, hr_eq]
          exact bv_ofNat_sub_nat (by omega)
        · simp only [s2, SymState.toState_getReg, dmSymSub.res, RegFile.get, E.eval, BinOp.eval,
            hs1_t0, hq_eq, ← BitVec.ofNat_add]
    -- Loop check (words 10..11) -> s3
    have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (rem + 1) := (hreg1 .x6 (by decide)).trans hx6
    have hstL := symRun_reloc dmSymLoop dmIndepLoop hsubLoop s2 hs2_pc trivial
    set s3 := dmSymLoop.res.st.toState s2
      (dmSymLoop.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
    have hs3_reg' : RegsPreserved [.x6] s2 s3 := SymState.regsPreserved dmPresLoop s2 _
    have hs3_reg : RegsPreserved divmod128_64Clob s s3 := hreg1.trans hs3_reg' (by decide) (by decide)
    have hs3_mem : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil dmMemNilLoop s2 _ a).trans (hmem1 a)
    have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 rem := by
      simp only [s3, SymState.toState_getReg, dmSymLoop.res, RegFile.get, E.eval, BinOp.eval, hs2_x6]
      rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg,
        bv_ofNat_sub_nat (by omega), Nat.add_sub_cancel]
    have hx6_add : s2.getReg .x6 + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem := by
      simpa [s3, SymState.toState_getReg, dmSymLoop.res, RegFile.get, E.eval, BinOp.eval] using hs3_x6
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [s3, SymState.toState_pc, dmSymLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          hx6_add, bne_self_eq_false, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) 8#64
      exact ⟨st1 + 2, cy1 + 2, s3, by omega, by omega, Steps.of_eq (hst1.trans hstL) rfl rfl,
        hs3_pc, by simpa using (hs3_reg' .x10 (by decide)).trans hs2_a0,
        by simpa using (hs3_reg' .x5 (by decide)).trans hs2_t0, hs3_reg, hs3_mem⟩
    | succ rem' =>
      have hne0 : (BitVec.ofNat 64 (rem' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv0_toNat] at this; omega
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 2) := by
        simp only [s3, SymState.toState_pc, dmSymLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          hx6_add, hne0, ↓reduceIte]
        have h1 : (0x0fe0#64 : Word) = 0x1000#64 + (-32#64) := by decide
        rw [h1]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) (-32#64)
      obtain ⟨st2, cy2, t, hst2_le, hcy2_le, hst2, htpc, hta0, htt0, htreg, htmem⟩ :=
        ih s3 (by omega) (by omega) hs3_pc ((hs3_reg' .x10 (by decide)).trans hs2_a0)
          ((hs3_reg' .x11 (by decide)).trans hs2_a1) ((hs3_reg .x12 (by decide)).trans hx12)
          ((hs3_reg' .x5 (by decide)).trans hs2_t0) hs3_x6
      exact ⟨st1 + 2 + st2, cy1 + 2 + cy2, t, by omega, by omega,
        (Steps.of_eq (hst1.trans hstL) rfl rfl).trans hst2, htpc, hta0, htt0,
        hs3_reg.trans htreg (fun _ h => h) (fun _ h => h), fun a => (htmem a).trans (hs3_mem a)⟩

/-- Complete specification of `divmod128_64` (`15` words, `≤ 645` cycles, zero writes):
    for `hi < d < 2^63` and `lo < 2^64`, returns `a0 = (hi * 2^64 + lo) / d` and
    `a1 = (hi * 2^64 + lo) % d`, preserving `a2..a7, s0..s11, sp, ra`. -/
theorem divmod128_64_spec {image : Image} {base : Word}
    (hcode : CodeAt image base divmod128_64Code)
    (hi lo d : Nat) (hhi : hi < d) (hd : d < 2 ^ 63) (hlo : lo < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 hi)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 lo)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 d) :
    ∃ k c t, k ≤ 645 ∧ c ≤ 645 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 ((hi * 2 ^ 64 + lo) / d) ∧
      t.getReg .x11 = BitVec.ofNat 64 ((hi * 2 ^ 64 + lo) % d) ∧
      RegsPreserved divmod128_64Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubInit : CodeAt image base dmBlkInit := by simpa [dmBlkInit] using CodeAt.sub hcode 0 2 (by decide)
  have hsubStep : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) dmBlkStep := CodeAt.sub hcode 2 6 (by decide)
  have hsubSub  : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) dmBlkSub  := CodeAt.sub hcode 8 2 (by decide)
  have hsubLoop : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) dmBlkLoop := CodeAt.sub hcode 10 2 (by decide)
  have hsubEnd  : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) dmBlkEnd := CodeAt.sub hcode 12 2 (by decide)
  have hret     : divmod128_64Code[14]? = some 0x00008067#32 := by decide
  have hstInit := symRun_reloc dmSymInit dmIndepInit hsubInit s hpc trivial
  set s1 := dmSymInit.res.st.toState s (dmSymInit.res.pc.eval s + (base - 0x1000#64))
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [s1, SymState.toState_pc, dmSymInit.res, E.eval, BinOp.eval, CmpOp.eval]
    have := bv_reloc_pc base 0#64 8#64; simpa using this
  have hs1_reg : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved dmPresInit s _
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dmMemNilInit s _
  have hX64 : (hi * 2 ^ 64 + lo) / 2 ^ 64 = hi := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) 64),
      Nat.div_eq_of_lt hlo, Nat.zero_add]
  obtain ⟨stL, cyL, s2, hstL_le, hcyL_le, hstL, hs2_pc, hs2_a0, hs2_t0, hregL, hmemL⟩ :=
    dm128_loop_spec hsubStep hsubSub hsubLoop hi lo d hhi hd hlo 64 s1 (by omega) le_rfl hs1_pc
      (by rw [(hs1_reg .x10 (by decide)).trans ha0, hX64, Nat.mod_eq_of_lt hhi])
      (by rw [(hs1_reg .x11 (by decide)).trans ha1, Nat.mod_eq_of_lt hlo]; simp)
      ((hs1_reg .x12 (by decide)).trans ha2)
      (by simp only [s1, SymState.toState_getReg, dmSymInit.res, RegFile.get, E.eval, hX64, Nat.div_eq_of_lt hhi])
      (by simp [s1, SymState.toState_getReg, dmSymInit.res, RegFile.get, E.eval])
  have hstEnd := symRun_reloc dmSymEnd dmIndepEnd hsubEnd s2 hs2_pc trivial
  set s3 := dmSymEnd.res.st.toState s2 (dmSymEnd.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [s3, SymState.toState_pc, dmSymEnd.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) 8#64
  have hs3_reg' : RegsPreserved [.x10, .x11] s2 s3 := SymState.regsPreserved dmPresEnd s2 _
  have hreg_all : RegsPreserved divmod128_64Clob s s3 :=
    (hs1_reg.trans hregL (by decide) (fun _ h => h)).trans hs3_reg' (fun _ h => h) (by decide)
  have hmem_all : ∀ a, s3.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil dmMemNilEnd s2 _ a).trans ((hmemL a).trans (hs1_mem a))
  have hstRet := Steps.of_ret hcode 14 hret s3 hs3_pc
  set t := s3.setPC (s3.getReg .x1 &&& ~~~1#64)
  refine ⟨2 + stL + 2 + 1, 2 + cyL + 2 + 1, t, by omega, by omega,
    ((Steps.of_eq hstInit rfl rfl).trans hstL).trans (Steps.of_eq (hstEnd.trans hstRet) rfl rfl),
    by change s3.getReg .x1 &&& ~~~1#64 = _; rw [hreg_all .x1 (by decide)],
    ?_, ?_,
    fun r hr => by dsimp only [t]; rw [MachineState.getReg_setPC]; exact hreg_all r hr,
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC]; exact hmem_all a⟩
  · dsimp only [t]; rw [MachineState.getReg_setPC]
    simp only [s3, SymState.toState_getReg, dmSymEnd.res, RegFile.get, E.eval, BinOp.eval, hs2_t0, BitVec.add_zero]
  · dsimp only [t]; rw [MachineState.getReg_setPC]
    simp only [s3, SymState.toState_getReg, dmSymEnd.res, RegFile.get, E.eval, BinOp.eval, hs2_a0, BitVec.add_zero]

/-! ### `unrank_half0` (`20` words, tight `≤ 3 + 17*k + 7*s` cycles) -/

/-- Exact set of registers clobbered by `unrank_half0` and `unrank_half1`
    (preserves `a4..a7, s0..s11, sp, ra`). -/
def unrankHalfClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x31]

/-- Output buffer range invariant for WOTS digit writes (`[0x1300, 0x1318)`). -/
def OutBufOk (outPtr : Word) (k : Nat) : Prop :=
  0x1300 ≤ outPtr.toNat ∧ outPtr.toNat + k ≤ 0x1318

private def uh0BlkInit     : List (BitVec 32) := (unrankHalf0Code.drop 0).take 1
private def uh0BlkPos0     : List (BitVec 32) := (unrankHalf0Code.drop 1).take 1
private def uh0BlkPos1     : List (BitVec 32) := (unrankHalf0Code.drop 2).take 6
private def uh0BlkD0       : List (BitVec 32) := (unrankHalf0Code.drop 8).take 1
private def uh0BlkD1       : List (BitVec 32) := (unrankHalf0Code.drop 9).take 2
private def uh0BlkDSub     : List (BitVec 32) := (unrankHalf0Code.drop 11).take 1
private def uh0BlkDSkip    : List (BitVec 32) := (unrankHalf0Code.drop 12).take 3
private def uh0BlkPickRest : List (BitVec 32) := (unrankHalf0Code.drop 16).take 3

shrincs_block uh0SymInit     := symRun {} uh0BlkInit     0x1000#64 4
shrincs_block uh0SymPos0     := symRun {} uh0BlkPos0     0x1000#64 4
shrincs_block uh0SymPos1     := symRun {} uh0BlkPos1     0x1000#64 10
shrincs_block uh0SymD0       := symRun {} uh0BlkD0       0x1000#64 4
shrincs_block uh0SymD1       := symRun {} uh0BlkD1       0x1000#64 6
shrincs_block uh0SymDSub     := symRun {} uh0BlkDSub     0x1000#64 4
shrincs_block uh0SymDSkip    := symRun {} uh0BlkDSkip    0x1000#64 6
shrincs_block uh0SymPickRest := symRun {} uh0BlkPickRest 0x1000#64 6

private theorem uh0IndepInit     : allPcIndep uh0BlkInit     = true := rfl
private theorem uh0IndepPos0     : allPcIndep uh0BlkPos0     = true := rfl
private theorem uh0IndepPos1     : allPcIndep uh0BlkPos1     = true := rfl
private theorem uh0IndepD0       : allPcIndep uh0BlkD0       = true := rfl
private theorem uh0IndepD1       : allPcIndep uh0BlkD1       = true := rfl
private theorem uh0IndepDSub     : allPcIndep uh0BlkDSub     = true := rfl
private theorem uh0IndepDSkip    : allPcIndep uh0BlkDSkip    = true := rfl
private theorem uh0IndepPickRest : allPcIndep uh0BlkPickRest = true := rfl

private theorem uh0PresInit     : regFilePreserved [.x31] uh0SymInit.res.st.regs = true := rfl
private theorem uh0PresPos0     : regFilePreserved [] uh0SymPos0.res.st.regs = true := rfl
private theorem uh0PresPos1     : regFilePreserved [.x5, .x6, .x7, .x10] uh0SymPos1.res.st.regs = true := rfl
private theorem uh0PresD0       : regFilePreserved [] uh0SymD0.res.st.regs = true := rfl
private theorem uh0PresD1       : regFilePreserved [.x28] uh0SymD1.res.st.regs = true := rfl
private theorem uh0PresDSub     : regFilePreserved [.x12] uh0SymDSub.res.st.regs = true := rfl
private theorem uh0PresDSkip    : regFilePreserved [.x5, .x7] uh0SymDSkip.res.st.regs = true := rfl
private theorem uh0PresPickRest : regFilePreserved [.x11, .x13] uh0SymPickRest.res.st.regs = true := rfl

private theorem uh0MemNilInit     : uh0SymInit.res.st.mem     = [] := rfl
private theorem uh0MemNilPos0     : uh0SymPos0.res.st.mem     = [] := rfl
private theorem uh0MemNilPos1     : uh0SymPos1.res.st.mem     = [] := rfl
private theorem uh0MemNilD0       : uh0SymD0.res.st.mem       = [] := rfl
private theorem uh0MemNilD1       : uh0SymD1.res.st.mem       = [] := rfl
private theorem uh0MemNilDSub     : uh0SymDSub.res.st.mem     = [] := rfl
private theorem uh0MemNilDSkip    : uh0SymDSkip.res.st.mem    = [] := rfl
private theorem uh0MemNilPickRest : uh0SymPickRest.res.st.mem = [] := rfl

private theorem decode_sb_x7_x13_0 : decodeInstruction 0x00768023#32 = some (.base (.SB .x13 .x7 0#12)) := rfl

private theorem alignToDword_in_digits {a : Word} (h1 : 0x1300 ≤ a.toNat) (h2 : a.toNat < 0x1318) :
    0x1300 ≤ (alignToDword a).toNat ∧ (alignToDword a).toNat < 0x1318 := by
  have h := alignToDword_toNat a
  omega

/-- Pure characterization of `unrankHalf0Find` needed for `uh0_d` loop induction. -/
private theorem uh0Find_props (w b k s : Nat) :
    ∀ d r, d ≤ w → r < dp0Seg w b k s d w →
      let res := unrankHalf0Find w b k s r d
      d ≤ res.1 ∧ res.1 < w ∧ res.1 ≠ b ∧ res.1 ≤ s ∧ res.2 < dpCnt w b k 0 (s - res.1) := by
  intro d
  induction hrem : w - d generalizing d with
  | zero =>
    intro r hd hr
    have hdw : d = w := by omega
    subst hdw; unfold dp0Seg at hr; simp at hr
  | succ m ih =>
    intro r hd hr
    have hdw : d < w := by omega
    have hseg : dp0Seg w b k s d w =
        (if d = b then 0 else if d ≤ s then dpCnt w b k 0 (s - d) else 0) +
          dp0Seg w b k s (d + 1) w := by
      unfold dp0Seg
      exact Finset.sum_eq_sum_Ico_succ_bot hdw (f := fun x => if x = b then 0 else if x ≤ s then dpCnt w b k 0 (s - x) else 0)
    rw [unrankHalf0Find, if_pos hdw]
    by_cases hdb : d = b
    · rw [if_pos hdb]; rw [hseg, if_pos hdb, Nat.zero_add] at hr
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (d + 1) (by omega) r (by omega) hr
      exact ⟨by omega, h2, h3, h4, h5⟩
    · rw [if_neg hdb]; rw [hseg, if_neg hdb] at hr
      by_cases hds : d ≤ s
      · rw [if_pos hds] at hr ⊢
        by_cases hrc : r < dpCnt w b k 0 (s - d)
        · rw [if_pos hrc]; exact ⟨le_rfl, hdw, hdb, hds, hrc⟩
        · rw [if_neg hrc]
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih (d + 1) (by omega) (r - dpCnt w b k 0 (s - d)) (by omega) (by omega)
          exact ⟨by omega, h2, h3, h4, h5⟩
      · exfalso
        have h0 : dp0Seg w b k s (d + 1) w = 0 := by
          unfold dp0Seg; apply Finset.sum_eq_zero; intro x hx
          have hx1 := (Finset.mem_Ico.mp hx).1
          by_cases hxb : x = b <;> simp [hxb, show ¬ x ≤ s by omega]
        rw [if_neg hds, h0] at hr; omega

/-- Inner digit-scan loop `uh0_d` (words `8..14`), returning at `uh0_pick` (word `15`). -/
private theorem uh0_d_loop {image : Image} {base : Word}
    (hsubD0   : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) uh0BlkD0)
    (hsubD1   : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) uh0BlkD1)
    (hsubDSub : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) uh0BlkDSub)
    (hsubDSk  : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) uh0BlkDSkip)
    (g k' u : Nat) (hk' : k' < wotsGrpH g) (hu : u ≤ wotsGrpV g) :
    ∀ rem d r (st : MachineState),
      rem + d = wotsGrpW g →
      r < dp0Seg (wotsGrpW g) (wotsGrpB g) k' u d (wotsGrpW g) →
      WotsDpTableAt g st →
      st.pc = base + BitVec.ofNat 64 (4 * 8) →
      st.getReg .x31 = BitVec.ofNat 64 (wotsGrpB g) →
      st.getReg .x7 = BitVec.ofNat 64 d →
      st.getReg .x12 = BitVec.ofNat 64 r →
      st.getReg .x5 = BitVec.ofNat 64 (wotsGrpDpPtr g + k' * wotsGrpStride g + 8 * (u - d)) →
      let res := unrankHalf0Find (wotsGrpW g) (wotsGrpB g) k' u r d
      ∃ steps cyc t,
        steps ≤ 7 * (res.1 - d) + 3 ∧ cyc ≤ 7 * (res.1 - d) + 3 ∧
        Steps image st steps cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 15) ∧
        t.getReg .x7 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x12 = BitVec.ofNat 64 res.2 ∧
        RegsPreserved [.x5, .x7, .x12, .x28] st t ∧
        (∀ a, t.getMem a = st.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro d r _ hd hr; exfalso
    have hdw : d = wotsGrpW g := by omega
    subst hdw; unfold dp0Seg at hr; simp at hr
  | succ rem ih =>
    intro d r st hrem hr hdp hpc hx31 hx7 hx12 hx5
    set w := wotsGrpW g; set b := wotsGrpB g; set dpPtr := wotsGrpDpPtr g; set stride := wotsGrpStride g
    have hdw : d < w := by omega
    have hprops := uh0Find_props w b k' u d r (by omega) hr
    have hdu : d ≤ u := by omega
    have hgeom : w ≤ 65 ∧ b < w ∧ wotsGrpV g < wotsGrpQMax g ∧
        dpPtr + (wotsGrpH g + 1) * stride ≤ 0x60000 ∧ dpPtr % 8 = 0 ∧ stride % 8 = 0 ∧
        8 * wotsGrpQMax g ≤ stride ∧ dpPtr ≤ 0x51000 ∧ (wotsGrpH g + 1) * stride ≤ 0x10000 := by
      by_cases hg : g = 0 <;> simp only [w, b, dpPtr, stride, wotsGrpW, wotsGrpB, wotsGrpV, wotsGrpQMax,
        wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad, wotsGrpH, wotsGrpStride, hg, ↓reduceIte] <;> decide
    have hk_le : (k' + 1) * stride ≤ (wotsGrpH g + 1) * stride := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hk_le
    have hseg : dp0Seg w b k' u d w =
        (if d = b then 0 else dpCnt w b k' 0 (u - d)) + dp0Seg w b k' u (d + 1) w := by
      unfold dp0Seg; rw [Finset.sum_eq_sum_Ico_succ_bot hdw]; by_cases h : d = b <;> simp [h, hdu]
    -- Word 8: beq t2, t6, uh0_skip
    have hstD0 := symRun_reloc uh0SymD0 uh0IndepD0 hsubD0 st hpc trivial
    set s1 := uh0SymD0.res.st.toState st (uh0SymD0.res.pc.eval st + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
    have hs1_reg : RegsPreserved [] st s1 := SymState.regsPreserved uh0PresD0 st _
    have hs1_mem : ∀ a, s1.getMem a = st.getMem a := SymState.memEq_of_nil uh0MemNilD0 st _
    by_cases hdb : d = b
    · -- Branch taken to uh0_skip (word 12)
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [s1, SymState.toState_pc, uh0SymD0.res, E.eval, BinOp.eval, CmpOp.eval,
          hx7, hx31, hdb, beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 16#64
      have hstSk := symRun_reloc uh0SymDSkip uh0IndepDSkip hsubDSk s1 hs1_pc trivial
      set s2 := uh0SymDSkip.res.st.toState s1 (uh0SymDSkip.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 8) := by
        simp only [s2, SymState.toState_pc, uh0SymDSkip.res, E.eval, BinOp.eval, CmpOp.eval]
        have h1 : (0x0ff0#64 : Word) = 0x1000#64 + (-16#64) := by decide
        rw [h1]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) (-16#64)
      have hs2_reg : RegsPreserved [.x5, .x7] st s2 :=
        hs1_reg.trans (SymState.regsPreserved uh0PresDSkip s1 _) (by decide) (fun _ h => h)
      have hs2_mem : ∀ a, s2.getMem a = st.getMem a := fun a =>
        (SymState.memEq_of_nil uh0MemNilDSkip s1 _ a).trans (hs1_mem a)
      have hdp2 : WotsDpTableAt g s2 := hdp.of_getMem_eq fun a _ _ => hs2_mem a
      have hr' : r < dp0Seg w b k' u (d + 1) w := by rw [hseg, if_pos hdb, Nat.zero_add] at hr; exact hr
      have hprops' := uh0Find_props w b k' u (d + 1) r (by omega) hr'
      have hdu1 : d + 1 ≤ u := by omega
      have hs2_x5 : s2.getReg .x5 = BitVec.ofNat 64 (dpPtr + k' * stride + 8 * (u - (d + 1))) := by
        simp only [s2, SymState.toState_getReg, uh0SymDSkip.res, RegFile.get, E.eval, BinOp.eval,
          (hs1_reg .x5 (by decide)).trans hx5]
        rw [show (0xfffffffffffffff8#64 : Word) = -8#64 by decide, ← BitVec.sub_eq_add_neg,
          bv_ofNat_sub_nat (by omega)]; congr 1; omega
      have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (d + 1) := by
        simp only [s2, SymState.toState_getReg, uh0SymDSkip.res, RegFile.get, E.eval, BinOp.eval,
          (hs1_reg .x7 (by decide)).trans hx7, ← BitVec.ofNat_add]
      obtain ⟨stR, cyR, t, hstR, hcyR, hstepsR, htpc, htx7, htx12, htreg, htmem⟩ :=
        ih (d + 1) r s2 (by omega) hr' hdp2 hs2_pc ((hs2_reg .x31 (by decide)).trans hx31)
          hs2_x7 ((hs2_reg .x12 (by decide)).trans hx12) hs2_x5
      have hres_eq : unrankHalf0Find w b k' u r d = unrankHalf0Find w b k' u r (d + 1) := by
        rw [unrankHalf0Find, if_pos hdw, if_pos hdb]
      refine ⟨4 + stR, 4 + cyR, t, ?_, ?_, (Steps.of_eq (hstD0.trans hstSk) rfl rfl).trans hstepsR,
        htpc, by simpa [hres_eq] using htx7, by simpa [hres_eq] using htx12,
        hs2_reg.trans htreg (by decide) (fun _ h => h), fun a => (htmem a).trans (hs2_mem a)⟩
      · rw [hres_eq]; omega
      · rw [hres_eq]; omega
    · -- Branch not taken -> word 9: ld t3, 0(t0); bltu a2, t3, uh0_pick
      have hne_db : (BitVec.ofNat 64 d == BitVec.ofNat 64 b) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; have h := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h; exact hdb h
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 9) := by
        simp only [s1, SymState.toState_pc, uh0SymD0.res, E.eval, BinOp.eval, CmpOp.eval,
          hx7, hx31, hne_db, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 4#64
      have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 (dpPtr + k' * stride + 8 * (u - d)) :=
        (hs1_reg .x5 (by decide)).trans hx5
      have hs1_x12 : s1.getReg .x12 = BitVec.ofNat 64 r := (hs1_reg .x12 (by decide)).trans hx12
      have hkp_mod : (k' * stride) % 8 = 0 := by
        have : stride = 8 * (stride / 8) := by omega
        rw [this, show k' * (8 * (stride / 8)) = 8 * (k' * (stride / 8)) by ring]; exact Nat.mul_mod_right 8 _
      have hoblD1 : uh0SymD1.res.obligs s1 := by
        simp only [Result.obligs, uh0SymD1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hs1_x5, BitVec.add_zero, and_true, true_and]
        exact accessValid_wbdAddr _ (by omega) (by omega)
      have hstD1 := symRun_reloc uh0SymD1 uh0IndepD1 hsubD1 s1 hs1_pc hoblD1
      set s2 := uh0SymD1.res.st.toState s1 (uh0SymD1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
      have hs2_reg : RegsPreserved [.x28] st s2 :=
        hs1_reg.trans (SymState.regsPreserved uh0PresD1 s1 _) (by decide) (fun _ h => h)
      have hs2_mem : ∀ a, s2.getMem a = st.getMem a := fun a =>
        (SymState.memEq_of_nil uh0MemNilD1 s1 _ a).trans (hs1_mem a)
      set c := dpCnt w b k' 0 (u - d)
      have hmem_c : s1.getMem (BitVec.ofNat 64 (dpPtr + k' * stride + 8 * (u - d))) = BitVec.ofNat 64 c := by
        rw [hs1_mem]; exact hdp.1 k' (by omega) (u - d) (by omega)
      have hc_lt64 : c < 2 ^ 64 := lt_trans (grp_dpCnt_lt_2_62 g k' (by omega) (u - d))
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
      have hr_lt64 : r < 2 ^ 64 := by
        have hfull : dp0Seg w b k' u d w ≤ dpCnt w b (k' + 1) 0 u := by
          unfold dp0Seg; rw [dpCnt]
          have hsub : Finset.Ico d w ⊆ Finset.range w := fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _) ?_
          apply Finset.sum_le_sum; intro x _; by_cases hxb : x = b <;> by_cases hxu : x ≤ u <;> simp [hxb, hxu]
        exact lt_trans (lt_of_lt_of_le hr hfull) (lt_trans (grp_dpCnt_lt_2_62 g (k' + 1) (by omega) u)
          (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)))
      have hult_rc : BitVec.ult (BitVec.ofNat 64 r) (BitVec.ofNat 64 c) = decide (r < c) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt hr_lt64, bv_ofNat_toNat_of_lt hc_lt64]
      by_cases hrc : r < c
      · -- Pick! Branch taken to word 15
        have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 15) := by
          simp only [s2, SymState.toState_pc, uh0SymD1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
            hs1_x5, hs1_x12, BitVec.add_zero, hmem_c, hult_rc, hrc, decide_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 24#64
        have hres_eq : unrankHalf0Find w b k' u r d = (d, r) := by
          rw [unrankHalf0Find, if_pos hdw, if_neg hdb, if_pos hdu, if_pos hrc]
        refine ⟨3, 3, s2, by omega, by omega, Steps.of_eq (hstD0.trans hstD1) rfl rfl, hs2_pc,
          by rw [hres_eq]; exact (hs2_reg .x7 (by decide)).trans hx7,
          by rw [hres_eq]; exact (hs2_reg .x12 (by decide)).trans hx12,
          fun r hr => hs2_reg r (by intro h; simp at h; subst h; exact hr (by decide)), hs2_mem⟩
      · -- Subtract c and continue to uh0_skip (word 12 -> word 8)
        have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 11) := by
          simp only [s2, SymState.toState_pc, uh0SymD1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
            hs1_x5, hs1_x12, BitVec.add_zero, hmem_c, hult_rc, hrc, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 8#64
        have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 c := by
          simp only [s2, SymState.toState_getReg, uh0SymD1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
            hs1_x5, BitVec.add_zero, hmem_c]
        have hstSub := symRun_reloc uh0SymDSub uh0IndepDSub hsubDSub s2 hs2_pc trivial
        set s3 := uh0SymDSub.res.st.toState s2 (uh0SymDSub.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
        have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 12) := by
          simp only [s3, SymState.toState_pc, uh0SymDSub.res, E.eval, BinOp.eval, CmpOp.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 4#64
        have hs3_reg : RegsPreserved [.x12, .x28] st s3 :=
          hs2_reg.trans (SymState.regsPreserved uh0PresDSub s2 _) (by decide) (by decide)
        have hs3_mem : ∀ a, s3.getMem a = st.getMem a := fun a =>
          (SymState.memEq_of_nil uh0MemNilDSub s2 _ a).trans (hs2_mem a)
        have hs3_x12 : s3.getReg .x12 = BitVec.ofNat 64 (r - c) := by
          simp only [s3, SymState.toState_getReg, uh0SymDSub.res, RegFile.get, E.eval, BinOp.eval,
            (hs2_reg .x12 (by decide)).trans hx12, hs2_x28]
          exact bv_ofNat_sub_nat (by omega)
        have hstSk := symRun_reloc uh0SymDSkip uh0IndepDSkip hsubDSk s3 hs3_pc trivial
        set s4 := uh0SymDSkip.res.st.toState s3 (uh0SymDSkip.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
        have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 8) := by
          simp only [s4, SymState.toState_pc, uh0SymDSkip.res, E.eval, BinOp.eval, CmpOp.eval]
          have h1 : (0x0ff0#64 : Word) = 0x1000#64 + (-16#64) := by decide
          rw [h1]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) (-16#64)
        have hs4_reg : RegsPreserved [.x5, .x7, .x12, .x28] st s4 :=
          hs3_reg.trans (SymState.regsPreserved uh0PresDSkip s3 _) (by decide) (by decide)
        have hs4_mem : ∀ a, s4.getMem a = st.getMem a := fun a =>
          (SymState.memEq_of_nil uh0MemNilDSkip s3 _ a).trans (hs3_mem a)
        have hdp4 : WotsDpTableAt g s4 := hdp.of_getMem_eq fun a _ _ => hs4_mem a
        have hr' : r - c < dp0Seg w b k' u (d + 1) w := by rw [hseg, if_neg hdb] at hr; omega
        have hprops' := uh0Find_props w b k' u (d + 1) (r - c) (by omega) hr'
        have hdu1 : d + 1 ≤ u := by omega
        have hs4_x5 : s4.getReg .x5 = BitVec.ofNat 64 (dpPtr + k' * stride + 8 * (u - (d + 1))) := by
          simp only [s4, SymState.toState_getReg, uh0SymDSkip.res, RegFile.get, E.eval, BinOp.eval,
            (hs3_reg .x5 (by decide)).trans hx5]
          rw [show (0xfffffffffffffff8#64 : Word) = -8#64 by decide, ← BitVec.sub_eq_add_neg,
            bv_ofNat_sub_nat (by omega)]; congr 1; omega
        have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (d + 1) := by
          simp only [s4, SymState.toState_getReg, uh0SymDSkip.res, RegFile.get, E.eval, BinOp.eval,
            (hs3_reg .x7 (by decide)).trans hx7, ← BitVec.ofNat_add]
        obtain ⟨stR, cyR, t, hstR, hcyR, hstepsR, htpc, htx7, htx12, htreg, htmem⟩ :=
          ih (d + 1) (r - c) s4 (by omega) hr' hdp4 hs4_pc ((hs4_reg .x31 (by decide)).trans hx31)
            hs4_x7 ((SymState.regsPreserved uh0PresDSkip s3 _ .x12 (by decide)).trans hs3_x12) hs4_x5
        have hres_eq : unrankHalf0Find w b k' u r d = unrankHalf0Find w b k' u (r - c) (d + 1) := by
          rw [unrankHalf0Find, if_pos hdw, if_neg hdb, if_pos hdu, if_neg hrc]
        refine ⟨7 + stR, 7 + cyR, t, ?_, ?_,
          (Steps.of_eq (((hstD0.trans hstD1).trans hstSub).trans hstSk) rfl rfl).trans hstepsR,
          htpc, by simpa [hres_eq] using htx7, by simpa [hres_eq] using htx12,
          hs4_reg.trans htreg (fun _ h => h) (fun _ h => h), fun a => (htmem a).trans (hs4_mem a)⟩
        · rw [hres_eq]; omega
        · rw [hres_eq]; omega

/-- Outer digit loop `uh0_pos` (words `1..18`), terminating at word `19` (`ret`). -/
private theorem uh0_pos_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unrankHalf0Code)
    (hsubPos0 : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) uh0BlkPos0)
    (hsubPos1 : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) uh0BlkPos1)
    (hsubD0   : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) uh0BlkD0)
    (hsubD1   : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) uh0BlkD1)
    (hsubDSub : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) uh0BlkDSub)
    (hsubDSk  : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) uh0BlkDSkip)
    (hsubPick : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) uh0BlkPickRest)
    (hsbCode  : unrankHalf0Code[15]? = some 0x00768023#32)
    (g : Nat) :
    ∀ k u r (outPtr : Word) (st : MachineState),
      k ≤ wotsGrpH g → u ≤ wotsGrpV g →
      r < dpCnt (wotsGrpW g) (wotsGrpB g) k 0 u →
      WotsDpTableAt g st →
      OutBufOk outPtr k →
      st.pc = base + BitVec.ofNat 64 (4 * 1) →
      st.getReg .x10 = BitVec.ofNat 64 k →
      st.getReg .x11 = BitVec.ofNat 64 u →
      st.getReg .x12 = BitVec.ofNat 64 r →
      st.getReg .x13 = outPtr →
      st.getReg .x14 = BitVec.ofNat 64 (wotsGrpDpPtr g) →
      st.getReg .x15 = BitVec.ofNat 64 (wotsGrpStride g) →
      st.getReg .x31 = BitVec.ofNat 64 (wotsGrpB g) →
      let digits := unrankHalf0 (wotsGrpW g) (wotsGrpB g) k u r
      ∃ steps cyc t,
        steps ≤ 1 + 14 * k + 7 * u ∧ cyc ≤ 1 + 17 * k + 7 * u ∧
        Steps image st steps cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 19) ∧
        RegsPreserved unrankHalfClob st t ∧
        MemEqOutside [(0x1300, 0x1318)] st t ∧
        (∀ a : Word, a.toNat < outPtr.toNat ∨ outPtr.toNat + k ≤ a.toNat → t.getByte a = st.getByte a) ∧
        (∀ i, i < k → t.getByte (outPtr + BitVec.ofNat 64 i) =
          BitVec.ofNat 8 (digits.getD i 0)) := by
  intro k
  induction k with
  | zero =>
    intro u r outPtr st _ _ _ _ _ hpc hx10 _ _ _ _ _ _
    have hst0 := symRun_reloc uh0SymPos0 uh0IndepPos0 hsubPos0 st hpc trivial
    set s1 := uh0SymPos0.res.st.toState st (uh0SymPos0.res.pc.eval st + (base + BitVec.ofNat 64 (4 * 1) - 0x1000#64))
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [s1, SymState.toState_pc, uh0SymPos0.res, E.eval, BinOp.eval, CmpOp.eval,
        hx10, beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 1)) 72#64
    have hs1_reg : RegsPreserved unrankHalfClob st s1 :=
      fun r _ => SymState.regsPreserved uh0PresPos0 st _ r (by simp)
    have hs1_mem : ∀ a, s1.getMem a = st.getMem a := SymState.memEq_of_nil uh0MemNilPos0 st _
    exact ⟨1, 1, s1, by omega, by omega, Steps.of_eq hst0 rfl rfl, hs1_pc, hs1_reg,
      fun a _ => hs1_mem a,
      fun a _ => by simp [MachineState.getByte, hs1_mem],
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro u r outPtr st hk hu hr hdp hout hpc hx10 hx11 hx12 hx13 hx14 hx15 hx31
    set w := wotsGrpW g; set b := wotsGrpB g; set dpPtr := wotsGrpDpPtr g; set stride := wotsGrpStride g
    have hne0 : (BitVec.ofNat 64 (k + 1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
      have hklt : k + 1 < 2 ^ 64 := by
        have : wotsGrpH g ≤ 11 := by by_cases hg : g = 0 <;> simp [wotsGrpH, hg]
        omega
      rw [bv_ofNat_toNat_of_lt hklt, bv0_toNat] at this; omega
    -- Word 1: beq a0, zero (not taken) -> word 2
    have hst0 := symRun_reloc uh0SymPos0 uh0IndepPos0 hsubPos0 st hpc trivial
    set s1 := uh0SymPos0.res.st.toState st (uh0SymPos0.res.pc.eval st + (base + BitVec.ofNat 64 (4 * 1) - 0x1000#64))
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 2) := by
      simp only [s1, SymState.toState_pc, uh0SymPos0.res, E.eval, BinOp.eval, CmpOp.eval,
        hx10, hne0, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 1)) 4#64
    have hs1_reg : RegsPreserved [] st s1 := SymState.regsPreserved uh0PresPos0 st _
    have hs1_mem : ∀ a, s1.getMem a = st.getMem a := SymState.memEq_of_nil uh0MemNilPos0 st _
    -- Words 2..7: setup t0 = dpPtr + k*stride + 8*u, a0 = k, t2 = 0 -> word 8
    have hst1 := symRun_reloc uh0SymPos1 uh0IndepPos1 hsubPos1 s1 hs1_pc trivial
    set s2 := uh0SymPos1.res.st.toState s1 (uh0SymPos1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 8) := by
      simp only [s2, SymState.toState_pc, uh0SymPos1.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 2)) 24#64
    have hs2_reg : RegsPreserved [.x5, .x6, .x7, .x10] st s2 :=
      hs1_reg.trans (SymState.regsPreserved uh0PresPos1 s1 _) (by decide) (fun _ h => h)
    have hs2_mem : ∀ a, s2.getMem a = st.getMem a := fun a =>
      (SymState.memEq_of_nil uh0MemNilPos1 s1 _ a).trans (hs1_mem a)
    have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 k := by
      simp only [s2, SymState.toState_getReg, uh0SymPos1.res, RegFile.get, E.eval, BinOp.eval,
        (hs1_reg .x10 (by decide)).trans hx10]
      rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg,
        bv_ofNat_sub_nat (by omega), Nat.add_sub_cancel]
    have hu8 : BitVec.ofNat 64 u <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * u) := by
      have h3m : (3#64 : Word).toNat % 64 = 3 := by decide
      have hu_lt : u ≤ 528 := by
        have : wotsGrpV g ≤ 528 := by by_cases hg : g = 0 <;> simp [wotsGrpV, hg]
        omega
      rw [h3m]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    have hs2_x5 : s2.getReg .x5 = BitVec.ofNat 64 (dpPtr + k * stride + 8 * (u - 0)) := by
      simp only [s2, SymState.toState_getReg, uh0SymPos1.res, RegFile.get, E.eval, BinOp.eval,
        (hs1_reg .x10 (by decide)).trans hx10, (hs1_reg .x11 (by decide)).trans hx11,
        (hs1_reg .x14 (by decide)).trans hx14, (hs1_reg .x15 (by decide)).trans hx15, hu8]
      rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg,
        bv_ofNat_sub_nat (by omega), Nat.add_sub_cancel, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
        ← BitVec.ofNat_add, Nat.sub_zero, Nat.add_comm (k * stride) dpPtr]
    have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 0 := by
      simp [s2, SymState.toState_getReg, uh0SymPos1.res, RegFile.get, E.eval]
    -- Inner scan loop uh0_d -> opaque s3 at word 15
    have hr_seg : r < dp0Seg w b k u 0 w := by
      have hfull : dp0Seg w b k u 0 w = dpCnt w b (k + 1) 0 u := by
        unfold dp0Seg; rw [Nat.Ico_zero_eq_range, dpCnt]
        apply Finset.sum_congr rfl; intro d _; by_cases hdb : d = b <;> by_cases hdu : d ≤ u <;> simp [hdb, hdu]
      rw [hfull]; exact hr
    have hprops := uh0Find_props w b k u 0 r (Nat.zero_le _) hr_seg
    set res := unrankHalf0Find w b k u r 0
    obtain ⟨stD, cyD, s3, hstD_le, hcyD_le, hstD, hs3_pc, hs3_x7, hs3_x12, hregD, hmemD⟩ :=
      uh0_d_loop hsubD0 hsubD1 hsubDSub hsubDSk g k u (by omega) hu w 0 r s2 (by omega) hr_seg
        (hdp.of_getMem_eq fun a _ _ => hs2_mem a) hs2_pc ((hs2_reg .x31 (by decide)).trans hx31)
        hs2_x7 ((hs2_reg .x12 (by decide)).trans hx12) hs2_x5
    have hreg03 : RegsPreserved [.x5, .x6, .x7, .x10, .x12, .x28] st s3 :=
      hs2_reg.trans hregD (by decide) (by decide)
    have hmem03 : ∀ a, s3.getMem a = st.getMem a := fun a => (hmemD a).trans (hs2_mem a)
    -- Word 15: sb t2, 0(a3) -> s4 at word 16
    have hs3_x13 : s3.getReg .x13 = outPtr := (hreg03 .x13 (by decide)).trans hx13
    have hout_valid : accessValid (s3.getReg .x13 + signExtend12 0#12) 1 = true := by
      rw [hs3_x13, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      apply accessValid_of_nat _ 1
      · unfold MEMORY_BYTES; have := hout.2; omega
      · exact Nat.mod_one _
    have hf15 : fetch image s3 = some (.base (.SB .x13 .x7 0#12)) := by
      rw [CodeAt.fetch_at hcode 15 _ hsbCode s3 hs3_pc, decode_sb_x7_x13_0]
    have htrunc15 : (s3.getReg .x7).truncate 8 = BitVec.ofNat 8 res.1 := by
      rw [hs3_x7]; change (BitVec.ofNat 64 res.1).truncate 8 = BitVec.ofNat 8 res.1
      apply BitVec.eq_of_toNat_eq
      have hrw : res.1 < 65 := by
        have : w ≤ 65 := by by_cases hg : g = 0 <;> simp [w, wotsGrpW, hg]
        have := hprops.2.1; omega
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have haddr15 : s3.getReg .x13 + signExtend12 0#12 = outPtr := by
      rw [hs3_x13, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hpc16 : s3.pc + 4#64 = base + BitVec.ofNat 64 (4 * 16) := by
      rw [hs3_pc, BitVec.add_assoc]; rfl
    have hst15 : Steps image s3 1 1 ((s3.setByte outPtr (BitVec.ofNat 8 res.1)).setPC (base + BitVec.ofNat 64 (4 * 16))) := by
      have h := Steps.of_sb hf15 hout_valid
      rwa [haddr15, htrunc15, hpc16] at h
    set s4 := (s3.setByte outPtr (BitVec.ofNat 8 res.1)).setPC (base + BitVec.ofNat 64 (4 * 16))
    have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 16) := rfl
    have hs4_reg : RegsPreserved [] s3 s4 := by
      intro r _; dsimp only [s4]; rw [MachineState.getReg_setPC]; rfl
    have hs4_mem_out : MemEqOutside [(0x1300, 0x1318)] s3 s4 := by
      have hal := alignToDword_in_digits hout.1 (by have := hout.2; omega)
      intro a ha
      dsimp only [s4]; rw [MachineState.getMem_setPC]
      exact setByte_memEqOutside s3 outPtr (BitVec.ofNat 8 res.1)
        (fun addr haddr => by have := haddr (0x1300, 0x1318) (by simp); intro heq; subst heq; omega) a ha
    -- Words 16..18: addi a3, a3, 1; sub a1, a1, t2; j uh0_pos -> s5 at word 1
    have hstPick := symRun_reloc uh0SymPickRest uh0IndepPickRest hsubPick s4 hs4_pc trivial
    set s5 := uh0SymPickRest.res.st.toState s4 (uh0SymPickRest.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 1) := by
      simp only [s5, SymState.toState_pc, uh0SymPickRest.res, E.eval, BinOp.eval, CmpOp.eval]
      have h1 : (0x0fc4#64 : Word) = 0x1000#64 + (-60#64) := by decide
      rw [h1]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) (-60#64)
    have hs5_reg' : RegsPreserved [.x11, .x13] s4 s5 := SymState.regsPreserved uh0PresPickRest s4 _
    have hs5_reg : RegsPreserved unrankHalfClob st s5 :=
      (hreg03.trans hs4_reg (by decide) (by decide)).trans hs5_reg' (fun _ h => h) (by decide)
    have hs5_mem4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil uh0MemNilPickRest s4 _
    have hs5_mem_out : MemEqOutside [(0x1300, 0x1318)] st s5 := fun a ha =>
      (hs5_mem4 a).trans ((hs4_mem_out a ha).trans (hmem03 a))
    have hdp5 : WotsDpTableAt g s5 := hdp.of_memEqOutside hs5_mem_out (by
      intro r hr; simp at hr; subst hr; left
      by_cases hg : g = 0 <;> simp [wotsGrpDpBase, hg])
    have hs5_a0 : s5.getReg .x10 = BitVec.ofNat 64 k :=
      (hs5_reg' .x10 (by decide)).trans ((hs4_reg .x10 (by decide)).trans ((hregD .x10 (by decide)).trans hs2_a0))
    have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 (u - res.1) := by
      simp only [s5, SymState.toState_getReg, uh0SymPickRest.res, RegFile.get, E.eval, BinOp.eval,
        (hs4_reg .x11 (by decide)).trans ((hreg03 .x11 (by decide)).trans hx11),
        (hs4_reg .x7 (by decide)).trans hs3_x7]
      exact bv_ofNat_sub_nat hprops.2.2.2.1
    have hs5_a2 : s5.getReg .x12 = BitVec.ofNat 64 res.2 :=
      (hs5_reg' .x12 (by decide)).trans ((hs4_reg .x12 (by decide)).trans hs3_x12)
    have hs5_a3 : s5.getReg .x13 = outPtr + 1#64 := by
      simp only [s5, SymState.toState_getReg, uh0SymPickRest.res, RegFile.get, E.eval, BinOp.eval,
        (hs4_reg .x13 (by decide)).trans hs3_x13]
    have hout1 : OutBufOk (outPtr + 1#64) k := by
      have hadd1 : (outPtr + 1#64).toNat = outPtr.toNat + 1 := by
        rw [BitVec.toNat_add, bv1_toNat, Nat.mod_eq_of_lt (by have := hout.2; omega)]
      exact ⟨by have := hout.1; omega, by have := hout.2; omega⟩
    obtain ⟨stR, cyR, t, hstR_le, hcyR_le, hstR, htpc, htreg, htmem_out, htbyte_out, htbyte_wr⟩ :=
      ih (u - res.1) res.2 (outPtr + 1#64) s5 (by omega) (by omega) hprops.2.2.2.2 hdp5 hout1 hs5_pc
        hs5_a0 hs5_a1 hs5_a2 hs5_a3 ((hs5_reg .x14 (by decide)).trans hx14)
        ((hs5_reg .x15 (by decide)).trans hx15)
        ((hs5_reg' .x31 (by decide)).trans ((hs4_reg .x31 (by decide)).trans ((hreg03 .x31 (by decide)).trans hx31)))
    have hs5_byte_eq : s5.getByte outPtr = BitVec.ofNat 8 res.1 := by
      simp only [MachineState.getByte, hs5_mem4]
      exact getByte_setByte_eq s3 outPtr (BitVec.ofNat 8 res.1)
    have hs5_byte_ne : ∀ a : Word, a ≠ outPtr → s5.getByte a = st.getByte a := by
      intro a hne
      simp only [MachineState.getByte, hs5_mem4]
      have h1 : (s3.setByte outPtr (BitVec.ofNat 8 res.1)).getByte a = s3.getByte a :=
        getByte_setByte_ne s3 outPtr a (BitVec.ofNat 8 res.1) hne
      simpa [s4, MachineState.getByte, hmem03] using h1
    have hadd1 : (outPtr + 1#64).toNat = outPtr.toNat + 1 := by
      rw [BitVec.toNat_add, bv1_toNat, Nat.mod_eq_of_lt (by have := hout.2; omega)]
    have hstD' : stD ≤ 7 * res.1 + 3 := by simpa only [Nat.sub_zero] using hstD_le
    have hcyD' : cyD ≤ 7 * res.1 + 3 := by simpa only [Nat.sub_zero] using hcyD_le
    refine ⟨1 + 6 + stD + 1 + 3 + stR, 1 + 9 + cyD + 1 + 3 + cyR, t,
      by have := hprops.2.2.2.1; omega, by have := hprops.2.2.2.1; omega,
      ((((Steps.of_eq hst0 rfl rfl).trans (Steps.of_eq hst1 rfl rfl)).trans hstD).trans
        (hst15.trans (Steps.of_eq hstPick rfl rfl))).trans hstR,
      htpc, hs5_reg.trans htreg (fun _ h => h) (fun _ h => h),
      fun a ha => (htmem_out a ha).trans (hs5_mem_out a ha), ?_, ?_⟩
    · intro a ha
      have ha_out1 : a.toNat < (outPtr + 1#64).toNat ∨ (outPtr + 1#64).toNat + k ≤ a.toNat := by omega
      have hne : a ≠ outPtr := by intro heq; subst heq; omega
      exact (htbyte_out a ha_out1).trans (hs5_byte_ne a hne)
    · intro i hi
      cases i with
      | zero =>
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        have hout_lt : outPtr.toNat < (outPtr + 1#64).toNat ∨ (outPtr + 1#64).toNat + k ≤ outPtr.toNat := by omega
        rw [htbyte_out outPtr hout_lt, hs5_byte_eq]
        simp [unrankHalf0, res]
      | succ i' =>
        have haddr : outPtr + BitVec.ofNat 64 (i' + 1) = (outPtr + 1#64) + BitVec.ofNat 64 i' := by
          rw [BitVec.add_assoc, show (1#64 : Word) + BitVec.ofNat 64 i' = BitVec.ofNat 64 (i' + 1) by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]]
        rw [haddr, htbyte_wr i' (by omega)]
        simp [unrankHalf0, res]

/-- Complete specification of `unrank_half0` (`20` words, `≤ 3 + 17*k + 7*u` cycles):
    writes `Carry1.unrankHalf0 (wotsGrpW g) (wotsGrpB g) k u r` bytes to `[outPtr, outPtr + k)`,
    preserving `a4..a7, s0..s11, sp, ra`, all dwords outside `[0x1300, 0x1318)`, and all bytes
    outside `[outPtr, outPtr + k)`. -/
theorem unrankHalf0_spec {image : Image} {base : Word}
    (hcode : CodeAt image base unrankHalf0Code)
    (g k u r : Nat) (hk : k ≤ wotsGrpH g) (hu : u ≤ wotsGrpV g)
    (hr : r < dpCnt (wotsGrpW g) (wotsGrpB g) k 0 u)
    (outPtr : Word) (hout : OutBufOk outPtr k)
    (s : MachineState) (hpc : s.pc = base) (hdp : WotsDpTableAt g s)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 k)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 u)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 r)
    (ha3 : s.getReg .x13 = outPtr)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (wotsGrpDpPtr g))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (wotsGrpStride g))
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (wotsGrpW g)) :
    let digits := unrankHalf0 (wotsGrpW g) (wotsGrpB g) k u r
    ∃ steps cyc t,
      steps ≤ 3 + 14 * k + 7 * u ∧ cyc ≤ 3 + 17 * k + 7 * u ∧
      Steps image s steps cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved unrankHalfClob s t ∧
      MemEqOutside [(0x1300, 0x1318)] s t ∧
      (∀ a : Word, a.toNat < outPtr.toNat ∨ outPtr.toNat + k ≤ a.toNat → t.getByte a = s.getByte a) ∧
      (∀ i, i < k → t.getByte (outPtr + BitVec.ofNat 64 i) = BitVec.ofNat 8 (digits.getD i 0)) := by
  have hsubInit : CodeAt image base uh0BlkInit := by simpa [uh0BlkInit] using CodeAt.sub hcode 0 1 (by decide)
  have hsubPos0 : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) uh0BlkPos0 := CodeAt.sub hcode 1 1 (by decide)
  have hsubPos1 : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) uh0BlkPos1 := CodeAt.sub hcode 2 6 (by decide)
  have hsubD0   : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) uh0BlkD0   := CodeAt.sub hcode 8 1 (by decide)
  have hsubD1   : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) uh0BlkD1   := CodeAt.sub hcode 9 2 (by decide)
  have hsubDSub : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) uh0BlkDSub := CodeAt.sub hcode 11 1 (by decide)
  have hsubDSk  : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) uh0BlkDSkip := CodeAt.sub hcode 12 3 (by decide)
  have hsubPick : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) uh0BlkPickRest := CodeAt.sub hcode 16 3 (by decide)
  have hsbCode  : unrankHalf0Code[15]? = some 0x00768023#32 := by decide
  have hretCode : unrankHalf0Code[19]? = some 0x00008067#32 := by decide
  have hstInit := symRun_reloc uh0SymInit uh0IndepInit hsubInit s hpc trivial
  set s1 := uh0SymInit.res.st.toState s (uh0SymInit.res.pc.eval s + (base - 0x1000#64))
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 1) := by
    simp only [s1, SymState.toState_pc, uh0SymInit.res, E.eval, BinOp.eval, CmpOp.eval]
    have := bv_reloc_pc base 0#64 4#64; simpa using this
  have hs1_reg : RegsPreserved [.x31] s s1 := SymState.regsPreserved uh0PresInit s _
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil uh0MemNilInit s _
  have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 (wotsGrpB g) := by
    simp only [s1, SymState.toState_getReg, uh0SymInit.res, RegFile.get, E.eval, BinOp.eval, ha6]
    have hwb : 2 ≤ wotsGrpW g ∧ wotsGrpW g - 2 = wotsGrpB g := by
      by_cases hg : g = 0 <;> simp [wotsGrpW, wotsGrpB, hg]
    rw [show (0xfffffffffffffffe#64 : Word) = -2#64 by decide, ← BitVec.sub_eq_add_neg,
      bv_ofNat_sub_nat hwb.1, hwb.2]
  obtain ⟨stL, cyL, s2, hstL_le, hcyL_le, hstL, hs2_pc, hregL, hmemL, hbyte_out, hbyte_wr⟩ :=
    uh0_pos_loop hcode hsubPos0 hsubPos1 hsubD0 hsubD1 hsubDSub hsubDSk hsubPick hsbCode g k u r outPtr s1
      hk hu hr (hdp.of_getMem_eq fun a _ _ => hs1_mem a) hout hs1_pc
      ((hs1_reg .x10 (by decide)).trans ha0) ((hs1_reg .x11 (by decide)).trans ha1)
      ((hs1_reg .x12 (by decide)).trans ha2) ((hs1_reg .x13 (by decide)).trans ha3)
      ((hs1_reg .x14 (by decide)).trans ha4) ((hs1_reg .x15 (by decide)).trans ha5) hs1_x31
  have hreg_all : RegsPreserved unrankHalfClob s s2 := hs1_reg.trans hregL (by decide) (fun _ h => h)
  have hstRet := Steps.of_ret hcode 19 hretCode s2 hs2_pc
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  exact ⟨1 + stL + 1, 1 + cyL + 1, t, by omega, by omega,
    ((Steps.of_eq hstInit rfl rfl).trans hstL).trans hstRet,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hreg_all .x1 (by decide)],
    fun r hr => by dsimp only [t]; rw [MachineState.getReg_setPC]; exact hreg_all r hr,
    fun a ha => by dsimp only [t]; rw [MachineState.getMem_setPC]; exact (hmemL a ha).trans (hs1_mem a),
    fun a ha => by
      dsimp only [t]; rw [MachineState.getByte, MachineState.getMem_setPC]
      exact (hbyte_out a ha).trans (by simp [MachineState.getByte, hs1_mem]),
    fun i hi => by dsimp only [t]; rw [MachineState.getByte, MachineState.getMem_setPC]; exact hbyte_wr i hi⟩

/-! ### `unrank_half1` (`36` words, calling `unrank_half0` at `base - 80#64`) -/

private def uh1BlkProl     : List (BitVec 32) := (unrankHalf1Code.drop 0).take 5
private def uh1BlkSetup    : List (BitVec 32) := (unrankHalf1Code.drop 5).take 13
private def uh1BlkPostCall : List (BitVec 32) := (unrankHalf1Code.drop 19).take 1
private def uh1BlkSh0      : List (BitVec 32) := (unrankHalf1Code.drop 20).take 1
private def uh1BlkSh1      : List (BitVec 32) := (unrankHalf1Code.drop 21).take 1
private def uh1BlkSh2      : List (BitVec 32) := (unrankHalf1Code.drop 24).take 2
private def uh1BlkIns0     : List (BitVec 32) := (unrankHalf1Code.drop 26).take 2
private def uh1BlkEpil     : List (BitVec 32) := (unrankHalf1Code.drop 29).take 6

shrincs_block uh1SymProl     := symRun {} uh1BlkProl     0x1000#64 8
shrincs_block uh1SymSetup    := symRun {} uh1BlkSetup    0x1000#64 18
shrincs_block uh1SymPostCall := symRun {} uh1BlkPostCall 0x1000#64 4
shrincs_block uh1SymSh0      := symRun {} uh1BlkSh0      0x1000#64 4
shrincs_block uh1SymSh1      := symRun {} uh1BlkSh1      0x1000#64 4
shrincs_block uh1SymSh2      := symRun {} uh1BlkSh2      0x1000#64 6
shrincs_block uh1SymIns0     := symRun {} uh1BlkIns0     0x1000#64 6
shrincs_block uh1SymEpil     := symRun {} uh1BlkEpil     0x1000#64 10

private theorem uh1IndepProl     : allPcIndep uh1BlkProl     = true := rfl
private theorem uh1IndepSetup    : allPcIndep uh1BlkSetup    = true := rfl
private theorem uh1IndepPostCall : allPcIndep uh1BlkPostCall = true := rfl
private theorem uh1IndepSh0      : allPcIndep uh1BlkSh0      = true := rfl
private theorem uh1IndepSh1      : allPcIndep uh1BlkSh1      = true := rfl
private theorem uh1IndepSh2      : allPcIndep uh1BlkSh2      = true := rfl
private theorem uh1IndepIns0     : allPcIndep uh1BlkIns0     = true := rfl
private theorem uh1IndepEpil     : allPcIndep uh1BlkEpil     = true := rfl

private theorem uh1PresProl     : regFilePreserved [.x2] uh1SymProl.res.st.regs = true := rfl
private theorem uh1PresSetup    : regFilePreserved [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x18, .x28] uh1SymSetup.res.st.regs = true := rfl
private theorem uh1PresPostCall : regFilePreserved [.x5] uh1SymPostCall.res.st.regs = true := rfl
private theorem uh1PresSh0      : regFilePreserved [] uh1SymSh0.res.st.regs = true := rfl
private theorem uh1PresSh1      : regFilePreserved [.x6] uh1SymSh1.res.st.regs = true := rfl
private theorem uh1PresSh2      : regFilePreserved [.x5] uh1SymSh2.res.st.regs = true := rfl
private theorem uh1PresIns0     : regFilePreserved [.x6, .x7] uh1SymIns0.res.st.regs = true := rfl
private theorem uh1PresEpil     : regFilePreserved [.x1, .x2, .x8, .x9, .x10, .x18] uh1SymEpil.res.st.regs = true := rfl

private theorem uh1MemNilSetup    : uh1SymSetup.res.st.mem    = [] := rfl
private theorem uh1MemNilPostCall : uh1SymPostCall.res.st.mem = [] := rfl
private theorem uh1MemNilSh0      : uh1SymSh0.res.st.mem      = [] := rfl
private theorem uh1MemNilSh1      : uh1SymSh1.res.st.mem      = [] := rfl
private theorem uh1MemNilSh2      : uh1SymSh2.res.st.mem      = [] := rfl
private theorem uh1MemNilIns0     : uh1SymIns0.res.st.mem     = [] := rfl
private theorem uh1MemNilEpil     : uh1SymEpil.res.st.mem     = [] := rfl

private theorem decode_lbu_x7_x6_m1 : decodeInstruction 0xfff34383#32 = some (.base (.LBU .x7 .x6 (-1#12))) := rfl
private theorem decode_sb_x7_x6_0   : decodeInstruction 0x00730023#32 = some (.base (.SB .x6 .x7 0#12)) := rfl

/-- Right-shift loop `uh1_sh` (words `20..25`), shifting `outPtr[pos .. H-2]` up to `outPtr[pos+1 .. H-1]`. -/
private theorem uh1_sh_loop {image : Image} {base : Word}
    (hcode    : CodeAt image base unrankHalf1Code)
    (hsubSh0  : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) uh1BlkSh0)
    (hsubSh1  : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) uh1BlkSh1)
    (hsubSh2  : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) uh1BlkSh2)
    (hlbuCode : unrankHalf1Code[22]? = some 0xfff34383#32)
    (hsbCode  : unrankHalf1Code[23]? = some 0x00730023#32)
    (H pos : Nat) (hH : H ≤ 11) (hpos : pos < H) (outPtr : Word) (hout : OutBufOk outPtr H)
    (rest : List Nat) (_hrest_len : rest.length = H - 1) :
    ∀ n (st : MachineState),
      pos + n < H →
      st.pc = base + BitVec.ofNat 64 (4 * 20) →
      st.getReg .x5 = BitVec.ofNat 64 (pos + n) →
      st.getReg .x8 = BitVec.ofNat 64 pos →
      st.getReg .x9 = outPtr →
      (∀ i, i < pos + n → st.getByte (outPtr + BitVec.ofNat 64 i) = BitVec.ofNat 8 (rest.getD i 0)) →
      (∀ i, pos + n < i → i < H → st.getByte (outPtr + BitVec.ofNat 64 i) = BitVec.ofNat 8 (rest.getD (i - 1) 0)) →
      ∃ t, Steps image st (6 * n + 1) (6 * n + 1) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 26) ∧
        RegsPreserved [.x5, .x6, .x7] st t ∧
        MemEqOutside [(0x1300, 0x1318)] st t ∧
        (∀ a : Word, a.toNat < outPtr.toNat ∨ outPtr.toNat + H ≤ a.toNat → t.getByte a = st.getByte a) ∧
        (∀ i, i < pos → t.getByte (outPtr + BitVec.ofNat 64 i) = BitVec.ofNat 8 (rest.getD i 0)) ∧
        (∀ i, pos < i → i < H → t.getByte (outPtr + BitVec.ofNat 64 i) = BitVec.ofNat 8 (rest.getD (i - 1) 0)) := by
  intro n
  induction n with
  | zero =>
    intro st _ hpc hx5 hx8 _ hlo hhi
    have hst0 := symRun_reloc uh1SymSh0 uh1IndepSh0 hsubSh0 st hpc trivial
    set s1 := uh1SymSh0.res.st.toState st (uh1SymSh0.res.pc.eval st + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 26) := by
      simp only [s1, SymState.toState_pc, uh1SymSh0.res, E.eval, BinOp.eval, CmpOp.eval,
        hx5, hx8, Nat.add_zero, beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 24#64
    have hs1_mem : ∀ a, s1.getMem a = st.getMem a := SymState.memEq_of_nil uh1MemNilSh0 st _
    exact ⟨s1, Steps.of_eq hst0 rfl rfl, hs1_pc,
      fun r _ => SymState.regsPreserved uh1PresSh0 st _ r (by simp),
      fun a _ => hs1_mem a,
      fun a _ => by simp [MachineState.getByte, hs1_mem],
      fun i hi => by simp [MachineState.getByte, hs1_mem]; exact hlo i (by omega),
      fun i hi1 hi2 => by simp [MachineState.getByte, hs1_mem]; exact hhi i (by omega) hi2⟩
  | succ n ih =>
    intro st hpn hpc hx5 hx8 hx9 hlo hhi
    have hne : (BitVec.ofNat 64 (pos + (n + 1)) == BitVec.ofNat 64 pos) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; have h := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h; omega
    -- Word 20: beq not taken -> word 21
    have hst0 := symRun_reloc uh1SymSh0 uh1IndepSh0 hsubSh0 st hpc trivial
    set s1 := uh1SymSh0.res.st.toState st (uh1SymSh0.res.pc.eval st + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 21) := by
      simp only [s1, SymState.toState_pc, uh1SymSh0.res, E.eval, BinOp.eval, CmpOp.eval,
        hx5, hx8, hne, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 4#64
    have hs1_reg : RegsPreserved [] st s1 := SymState.regsPreserved uh1PresSh0 st _
    have hs1_mem : ∀ a, s1.getMem a = st.getMem a := SymState.memEq_of_nil uh1MemNilSh0 st _
    -- Word 21: t1 = s1 + t0 = outPtr + (pos + n + 1) -> word 22
    have hst1 := symRun_reloc uh1SymSh1 uh1IndepSh1 hsubSh1 s1 hs1_pc trivial
    set s2 := uh1SymSh1.res.st.toState s1 (uh1SymSh1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 22) := by
      simp only [s2, SymState.toState_pc, uh1SymSh1.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 4#64
    have hs2_reg : RegsPreserved [.x6] st s2 := hs1_reg.trans (SymState.regsPreserved uh1PresSh1 s1 _) (by decide) (fun _ h => h)
    have hs2_mem : ∀ a, s2.getMem a = st.getMem a := fun a => (SymState.memEq_of_nil uh1MemNilSh1 s1 _ a).trans (hs1_mem a)
    have hs2_x6 : s2.getReg .x6 = outPtr + BitVec.ofNat 64 (pos + n + 1) := by
      simp only [s2, SymState.toState_getReg, uh1SymSh1.res, RegFile.get, E.eval, BinOp.eval,
        (hs1_reg .x9 (by decide)).trans hx9, (hs1_reg .x5 (by decide)).trans hx5, Nat.add_assoc]
    -- Word 22: lbu t2, -1(t1) -> s3 at word 23
    have haddr_m1 : s2.getReg .x6 + signExtend12 (-1#12) = outPtr + BitVec.ofNat 64 (pos + n) := by
      rw [hs2_x6, show signExtend12 (-1#12) = -1#64 by decide, BitVec.add_assoc, ← BitVec.sub_eq_add_neg,
        bv_ofNat_sub_nat (by omega), Nat.add_sub_cancel]
    have hval_m1 : accessValid (s2.getReg .x6 + signExtend12 (-1#12)) 1 = true := by
      rw [haddr_m1]; apply accessValid_of_nat _ 1
      · rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by have := hout.2; omega)]
        unfold MEMORY_BYTES; have := hout.2; omega
      · exact Nat.mod_one _
    have hs2_byte : s2.getByte (outPtr + BitVec.ofNat 64 (pos + n)) = BitVec.ofNat 8 (rest.getD (pos + n) 0) := by
      simp only [MachineState.getByte, hs2_mem]; exact hlo (pos + n) (by omega)
    have hf22 : fetch image s2 = some (.base (.LBU .x7 .x6 (-1#12))) := by
      rw [CodeAt.fetch_at hcode 22 _ hlbuCode s2 hs2_pc, decode_lbu_x7_x6_m1]
    have hpc23 : s2.pc + 4#64 = base + BitVec.ofNat 64 (4 * 23) := by rw [hs2_pc, BitVec.add_assoc]; rfl
    have hst22 : Steps image s2 1 1
        ((s2.setReg .x7 ((BitVec.ofNat 8 (rest.getD (pos + n) 0)).zeroExtend 64)).setPC (base + BitVec.ofNat 64 (4 * 23))) := by
      have h := Steps.of_lbu hf22 hval_m1
      rwa [haddr_m1, hs2_byte, hpc23] at h
    set s3 := (s2.setReg .x7 ((BitVec.ofNat 8 (rest.getD (pos + n) 0)).zeroExtend 64)).setPC (base + BitVec.ofNat 64 (4 * 23))
    -- Word 23: sb t2, 0(t1) -> s4 at word 24
    have hs3_x6 : s3.getReg .x6 = outPtr + BitVec.ofNat 64 (pos + n + 1) := by
      simp [s3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne, hs2_x6]
    have hs3_x7 : s3.getReg .x7 = (BitVec.ofNat 8 (rest.getD (pos + n) 0)).zeroExtend 64 := by
      simp [s3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
    have haddr23 : s3.getReg .x6 + signExtend12 0#12 = outPtr + BitVec.ofNat 64 (pos + n + 1) := by
      rw [hs3_x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hval_0 : accessValid (s3.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [haddr23]; apply accessValid_of_nat _ 1
      · rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by have := hout.2; omega)]
        unfold MEMORY_BYTES; have := hout.2; omega
      · exact Nat.mod_one _
    have htrunc_b : (s3.getReg .x7).truncate 8 = BitVec.ofNat 8 (rest.getD (pos + n) 0) := by
      rw [hs3_x7]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (BitVec.ofNat 8 (rest.getD (pos + n) 0)).isLt; omega)]
      exact Nat.mod_eq_of_lt (by have := (BitVec.ofNat 8 (rest.getD (pos + n) 0)).isLt; omega)
    have hf23 : fetch image s3 = some (.base (.SB .x6 .x7 0#12)) := by
      rw [CodeAt.fetch_at hcode 23 _ hsbCode s3 rfl, decode_sb_x7_x6_0]
    have hpc24 : s3.pc + 4#64 = base + BitVec.ofNat 64 (4 * 24) := by
      change base + BitVec.ofNat 64 (4 * 23) + 4#64 = _; rw [BitVec.add_assoc]; rfl
    have hst23 : Steps image s3 1 1
        ((s3.setByte (outPtr + BitVec.ofNat 64 (pos + n + 1)) (BitVec.ofNat 8 (rest.getD (pos + n) 0))).setPC
          (base + BitVec.ofNat 64 (4 * 24))) := by
      have h := Steps.of_sb hf23 hval_0
      rwa [haddr23, htrunc_b, hpc24] at h
    set s4 := (s3.setByte (outPtr + BitVec.ofNat 64 (pos + n + 1)) (BitVec.ofNat 8 (rest.getD (pos + n) 0))).setPC
      (base + BitVec.ofNat 64 (4 * 24))
    -- Words 24..25: addi t0, t0, -1; j uh1_sh -> s5 at word 20
    have hst2 := symRun_reloc uh1SymSh2 uh1IndepSh2 hsubSh2 s4 rfl trivial
    set s5 := uh1SymSh2.res.st.toState s4 (uh1SymSh2.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [s5, SymState.toState_pc, uh1SymSh2.res, E.eval, BinOp.eval, CmpOp.eval]
      have h1 : (0x0ff0#64 : Word) = 0x1000#64 + (-16#64) := by decide
      rw [h1]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) (-16#64)
    have hs5_reg : RegsPreserved [.x5, .x6, .x7] st s5 := by
      have h24 : RegsPreserved [.x7] s2 s4 := by
        intro r hr
        have hne7 : r ≠ .x7 := fun h => hr (by simp [h])
        dsimp only [s4, s3]; rw [MachineState.getReg_setPC]
        change ((s2.setReg .x7 ((BitVec.ofNat 8 (rest.getD (pos + n) 0)).zeroExtend 64)).setPC (base + BitVec.ofNat 64 (4 * 23))).getReg r = s2.getReg r
        rw [MachineState.getReg_setPC]
        exact MachineState.getReg_setReg_ne s2 .x7 r _ hne7.symm
      have h04 : RegsPreserved [.x6, .x7] st s4 := hs2_reg.trans h24 (by decide) (by decide)
      exact h04.trans (SymState.regsPreserved uh1PresSh2 s4 _) (by decide) (by decide)
    have hdst_toNat : (outPtr + BitVec.ofNat 64 (pos + n + 1)).toNat = outPtr.toNat + pos + n + 1 := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by have := hout.2; omega)]; omega
    have hs5_mem_out : MemEqOutside [(0x1300, 0x1318)] st s5 := by
      have hal := alignToDword_in_digits (a := outPtr + BitVec.ofNat 64 (pos + n + 1))
        (by have := hout.1; omega) (by have := hout.2; omega)
      intro a ha
      rw [SymState.memEq_of_nil uh1MemNilSh2 s4 _ a]
      dsimp only [s4]; rw [MachineState.getMem_setPC]
      rw [setByte_memEqOutside s3 _ _
        (fun addr haddr => by have := haddr (0x1300, 0x1318) (by simp); intro heq; subst heq; omega) a ha]
      dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs2_mem]
    have hs5_byte_wr : s5.getByte (outPtr + BitVec.ofNat 64 (pos + n + 1)) = BitVec.ofNat 8 (rest.getD (pos + n) 0) := by
      simp only [MachineState.getByte, SymState.memEq_of_nil uh1MemNilSh2 s4 _]
      exact getByte_setByte_eq s3 _ _
    have hs5_byte_ne : ∀ a : Word, a ≠ outPtr + BitVec.ofNat 64 (pos + n + 1) → s5.getByte a = st.getByte a := by
      intro a hne
      have h1 := getByte_setByte_ne s3 (outPtr + BitVec.ofNat 64 (pos + n + 1)) a (BitVec.ofNat 8 (rest.getD (pos + n) 0)) hne
      have h2 : s5.getMem (alignToDword a) = (s3.setByte (outPtr + BitVec.ofNat 64 (pos + n + 1)) (BitVec.ofNat 8 (rest.getD (pos + n) 0))).getMem (alignToDword a) := by
        rw [SymState.memEq_of_nil uh1MemNilSh2 s4 _]; dsimp only [s4]; rw [MachineState.getMem_setPC]
      have h3 : s3.getMem (alignToDword a) = st.getMem (alignToDword a) := by
        dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs2_mem]
      simpa only [MachineState.getByte, h2, h3] using h1
    have hs5_x5 : s5.getReg .x5 = BitVec.ofNat 64 (pos + n) := by
      have hs4_x5 : s4.getReg .x5 = BitVec.ofNat 64 (pos + n + 1) := by
        dsimp only [s4, s3]; rw [MachineState.getReg_setPC]
        change ((s2.setReg .x7 ((BitVec.ofNat 8 (rest.getD (pos + n) 0)).zeroExtend 64)).setPC (base + BitVec.ofNat 64 (4 * 23))).getReg .x5 = _
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 _ _ _ (by decide)]
        exact (hs2_reg .x5 (by decide)).trans hx5
      simp only [s5, SymState.toState_getReg, uh1SymSh2.res, RegFile.get, E.eval, BinOp.eval, hs4_x5]
      rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg,
        bv_ofNat_sub_nat (by omega), Nat.add_sub_cancel]
    have hlo5 : ∀ i, i < pos + n → s5.getByte (outPtr + BitVec.ofNat 64 i) = BitVec.ofNat 8 (rest.getD i 0) := by
      intro i hi
      have hne : outPtr + BitVec.ofNat 64 i ≠ outPtr + BitVec.ofNat 64 (pos + n + 1) := by
        intro heq; have h := congrArg BitVec.toNat heq
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by have := hout.2; omega), hdst_toNat] at h
        omega
      rw [hs5_byte_ne _ hne]; exact hlo i (by omega)
    have hhi5 : ∀ i, pos + n < i → i < H → s5.getByte (outPtr + BitVec.ofNat 64 i) = BitVec.ofNat 8 (rest.getD (i - 1) 0) := by
      intro i hi1 hi2
      by_cases heq : i = pos + n + 1
      · subst heq; rw [hs5_byte_wr]; simp
      · have hne : outPtr + BitVec.ofNat 64 i ≠ outPtr + BitVec.ofNat 64 (pos + n + 1) := by
          intro hq; have h := congrArg BitVec.toNat hq
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by have := hout.2; omega), hdst_toNat] at h
          omega
        rw [hs5_byte_ne _ hne]; exact hhi i (by omega) hi2
    obtain ⟨t, hstR, htpc, htreg, htmem_out, htbyte_out, htlo, hthi⟩ :=
      ih s5 (by omega) hs5_pc hs5_x5 ((hs5_reg .x8 (by decide)).trans hx8)
        ((hs5_reg .x9 (by decide)).trans hx9) hlo5 hhi5
    exact ⟨t, Steps.of_eq (((((hst0.trans hst1).trans hst22).trans hst23).trans hst2).trans hstR)
      (by change 1 + 1 + 1 + 1 + 2 + (6 * n + 1) = _; omega)
      (by change 1 + 1 + 1 + 1 + 2 + (6 * n + 1) = _; omega),
      htpc, hs5_reg.trans htreg (fun _ h => h) (fun _ h => h),
      fun a ha => (htmem_out a ha).trans (hs5_mem_out a ha),
      fun a ha => (htbyte_out a ha).trans (hs5_byte_ne a (by
        intro heq; subst heq; omega)),
      htlo, hthi⟩

/-- Complete specification of `unrank_half1` (`36` words, calling `unrank_half0` at `base - 80#64`):
    writes `Carry1.unrankHalf1 (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) u r` to `[outPtr, outPtr + H)`,
    returns `a0 = pos = r / dpCnt w b (H - 1) 0 (u - b)`, preserving `a4..a7, s0..s11, sp, ra`,
    all dwords outside `[(0x1300, 0x1318), (sp - 32, sp)]`, and all bytes outside `[outPtr, outPtr + H)`
    (within `[0x1300, 0x1318)`). -/
theorem unrankHalf1_spec {image : Image} {base : Word}
    (hcode  : CodeAt image base unrankHalf1Code)
    (hcode0 : CodeAt image (base - 80#64) unrankHalf0Code)
    (g u r : Nat) (hu : u ≤ wotsGrpV g)
    (hr : r < dp1H (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) u)
    (outPtr : Word) (hout : OutBufOk outPtr (wotsGrpH g))
    (s : MachineState) (hpc : s.pc = base) (hdp : WotsDpTableAt g s)
    (hsp : 0x1f0000 ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat ≤ SEL_LO ∧ (s.getReg .x2).toNat % 8 = 0)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (wotsGrpH g))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 u)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 r)
    (ha3 : s.getReg .x13 = outPtr)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (wotsGrpDpPtr g))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (wotsGrpStride g))
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (wotsGrpW g)) :
    let H := wotsGrpH g; let w := wotsGrpW g; let b := wotsGrpB g
    let digits := unrankHalf1 w b H u r
    let pos := r / dpCnt w b (H - 1) 0 (u - b)
    ∃ steps cyc t,
      steps ≤ 34 + 20 * (H - 1) + 7 * (u - b) ∧
      cyc ≤ 43 + 23 * (H - 1) + 7 * (u - b) ∧
      Steps image s steps cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 pos ∧
      RegsPreserved unrankHalfClob s t ∧
      MemEqOutside [(0x1300, 0x1318), ((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat)] s t ∧
      (∀ a : Word, 0x1300 ≤ a.toNat → a.toNat < 0x1318 →
        (a.toNat < outPtr.toNat ∨ outPtr.toNat + H ≤ a.toNat) → t.getByte a = s.getByte a) ∧
      (∀ i, i < H → t.getByte (outPtr + BitVec.ofNat 64 i) = BitVec.ofNat 8 (digits.getD i 0)) := by
  set H := wotsGrpH g; set w := wotsGrpW g; set b := wotsGrpB g
  set dpPtr := wotsGrpDpPtr g; set stride := wotsGrpStride g
  set sp := s.getReg .x2
  have hgeom : 2 ≤ H ∧ H ≤ 11 ∧ 2 ≤ w ∧ b = w - 2 ∧ b < w ∧ wotsGrpV g < wotsGrpQMax g ∧
      dpPtr ≤ 0x51000 ∧ (H + 1) * stride ≤ 0x10000 ∧ dpPtr + (H + 1) * stride ≤ 0x60000 ∧
      dpPtr % 8 = 0 ∧ stride % 8 = 0 ∧ (H - 1) * stride ≤ (H + 1) * stride ∧
      (H - 1) * stride % 8 = 0 ∧ 8 * wotsGrpQMax g ≤ stride ∧ wotsGrpV g ≤ 528 := by
    by_cases hg : g = 0 <;> simp only [H, w, b, dpPtr, stride, wotsGrpH, wotsGrpW, wotsGrpB,
      wotsGrpV, wotsGrpQMax, wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad, wotsGrpStride, hg, ↓reduceIte] <;> decide
  have hbu : b ≤ u := by unfold dp1H at hr; split_ifs at hr with h; exact h.2; omega
  set denom := dpCnt w b (H - 1) 0 (u - b)
  have hr_mul : r < H * denom := by unfold dp1H at hr; rw [if_pos ⟨by omega, hbu⟩] at hr; exact hr
  have hdenom_pos : 0 < denom := by
    by_contra h0; push Not at h0
    have : denom = 0 := by omega
    rw [this, Nat.mul_zero] at hr_mul; omega
  have hdenom_lt64 : denom < 2 ^ 64 := lt_trans (grp_dpCnt_lt_2_62 g (H - 1) (by omega) (u - b))
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
  have hr_lt64 : r < 2 ^ 64 := lt_of_lt_of_le (lt_of_lt_of_le hr_mul (by
    unfold dp1H; rw [if_pos ⟨by omega, hbu⟩])) (le_trans (Nat.le_add_left _ _)
      (le_of_lt (lt_trans (grp_sumB_lt_2_63 g u) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)))))
  set pos := r / denom
  set r0 := r % denom
  have hpos_lt : pos < H := (Nat.div_lt_iff_lt_mul hdenom_pos).mpr hr_mul
  have hr0_lt : r0 < denom := Nat.mod_lt r hdenom_pos
  have hsubProl : CodeAt image base uh1BlkProl := by simpa [uh1BlkProl] using CodeAt.sub hcode 0 5 (by decide)
  have hsubSet  : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) uh1BlkSetup := CodeAt.sub hcode 5 13 (by decide)
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) uh1BlkPostCall := CodeAt.sub hcode 19 1 (by decide)
  have hsubSh0  : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) uh1BlkSh0 := CodeAt.sub hcode 20 1 (by decide)
  have hsubSh1  : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) uh1BlkSh1 := CodeAt.sub hcode 21 1 (by decide)
  have hsubSh2  : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) uh1BlkSh2 := CodeAt.sub hcode 24 2 (by decide)
  have hsubIns0 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) uh1BlkIns0 := CodeAt.sub hcode 26 2 (by decide)
  have hsubEpil : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) uh1BlkEpil := CodeAt.sub hcode 29 6 (by decide)
  have hjalCode : unrankHalf1Code[18]? = some 0xf69ff0ef#32 := by decide
  have hlbuCode : unrankHalf1Code[22]? = some 0xfff34383#32 := by decide
  have hsb23    : unrankHalf1Code[23]? = some 0x00730023#32 := by decide
  have hsb28    : unrankHalf1Code[28]? = some 0x00730023#32 := by decide
  have hretCode : unrankHalf1Code[35]? = some 0x00008067#32 := by decide
  have hsp_valid : ∀ k ≤ 32, k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk hk8
    have hsub : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
      rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; omega
    apply accessValid_of_nat _ 8
    · rw [hsub]; unfold SEL_LO at hsp; unfold MEMORY_BYTES; omega
    · rw [hsub]; omega
  -- Phase 1: Prologue (words 0..4) -> opaque s1
  obtain ⟨s1, hstProl, hs1_pc, hs1_sp, hs1_reg, hs1_mem_out, hs1_saved⟩ :
      ∃ s1, Steps image s 5 5 s1 ∧
        s1.pc = base + BitVec.ofNat 64 (4 * 5) ∧
        s1.getReg .x2 = sp + 0xffffffffffffffe0#64 ∧
        RegsPreserved [.x2] s s1 ∧
        MemEqOutside [(sp.toNat - 32, sp.toNat)] s s1 ∧
        (s1.getMem (sp - 32#64) = s.getReg .x1 ∧ s1.getMem (sp - 24#64) = s.getReg .x8 ∧
         s1.getMem (sp - 16#64) = s.getReg .x9 ∧ s1.getMem (sp - 8#64) = s.getReg .x18) := by
    have hsp_neg :
        sp + 0xfffffffffffffff8#64 = sp - 8#64 ∧ sp + 0xfffffffffffffff0#64 = sp - 16#64 ∧
        sp + 0xffffffffffffffe8#64 = sp - 24#64 ∧ sp + 0xffffffffffffffe0#64 = sp - 32#64 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [BitVec.sub_eq_add_neg]; congr 1)
    have hsp_eq : s.getReg .x2 = sp := rfl
    have hobl : uh1SymProl.res.obligs s := by
      simp only [Result.obligs, uh1SymProl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hsp_eq, hsp_neg.1, hsp_neg.2.1, hsp_neg.2.2.1, hsp_neg.2.2.2, and_true, true_and]
      exact ⟨hsp_valid 8 (by omega) (by omega), hsp_valid 16 (by omega) (by omega),
             hsp_valid 24 (by omega) (by omega), hsp_valid 32 (by omega) (by omega)⟩
    have hst := symRun_reloc uh1SymProl uh1IndepProl hsubProl s hpc hobl
    have hne_sp : ∀ a b : Nat, a ≤ 32 → b ≤ 32 → a ≠ b → sp - BitVec.ofNat 64 a ≠ sp - BitVec.ofNat 64 b := by
      intro a b ha hb hne heq; have h := congrArg BitVec.toNat heq
      rw [BitVec.toNat_sub, BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h
      omega
    refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, SymState.regsPreserved uh1PresProl s _, ?_, ?_⟩
    · simp only [SymState.toState_pc, uh1SymProl.res, E.eval, BinOp.eval, CmpOp.eval]
      have := bv_reloc_pc base 0#64 20#64; simpa using this
    · simp [SymState.toState_getReg, uh1SymProl.res, RegFile.get, E.eval, BinOp.eval, sp]
    · apply SymState.memEqOutside s _
      intro kv hkv a ha; have h1 := ha (sp.toNat - 32, sp.toNat) (by simp)
      simp only [uh1SymProl.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl <;>
        (simp only [Addr.eval, E.eval, BinOp.eval, hsp_eq, hsp_neg.1, hsp_neg.2.1, hsp_neg.2.2.1, hsp_neg.2.2.2];
         intro heq; subst heq)
      · rw [BitVec.toNat_sub, show (8#64 : Word).toNat = 8 by decide] at h1; omega
      · rw [BitVec.toNat_sub, show (16#64 : Word).toNat = 16 by decide] at h1; omega
      · rw [BitVec.toNat_sub, show (24#64 : Word).toNat = 24 by decide] at h1; omega
      · rw [BitVec.toNat_sub, show (32#64 : Word).toNat = 32 by decide] at h1; omega
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [SymState.toState_getMem, uh1SymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp_eq,
          hsp_neg.1, hsp_neg.2.1, hsp_neg.2.2.1, hsp_neg.2.2.2, ↓reduceIte,
          hne_sp 32 8 (by omega) (by omega) (by omega), hne_sp 32 16 (by omega) (by omega) (by omega),
          hne_sp 32 24 (by omega) (by omega) (by omega),
          hne_sp 24 8 (by omega) (by omega) (by omega), hne_sp 24 16 (by omega) (by omega) (by omega),
          hne_sp 16 8 (by omega) (by omega) (by omega)]
  have hdp1 : WotsDpTableAt g s1 := hdp.of_memEqOutside hs1_mem_out (by
    intro rng hrng; simp at hrng; subst hrng; right
    have : wotsGrpEnd g ≤ 0x60000 := by by_cases hg : g = 0 <;> simp [wotsGrpEnd, hg]
    omega)
  -- Phase 2: Setup (words 5..17) -> opaque s2 at word 18
  obtain ⟨s2, hstSet, hs2_pc, hs2_a0, hs2_a1, hs2_a2, hs2_s0, hs2_s1, hs2_s2, hs2_reg, hs2_mem⟩ :
      ∃ s2, Steps image s1 13 22 s2 ∧
        s2.pc = base + BitVec.ofNat 64 (4 * 18) ∧
        s2.getReg .x10 = BitVec.ofNat 64 (H - 1) ∧
        s2.getReg .x11 = BitVec.ofNat 64 (u - b) ∧
        s2.getReg .x12 = BitVec.ofNat 64 r0 ∧
        s2.getReg .x8 = BitVec.ofNat 64 pos ∧
        s2.getReg .x9 = outPtr ∧
        s2.getReg .x18 = BitVec.ofNat 64 H ∧
        RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x18, .x28] s1 s2 ∧
        (∀ a, s2.getMem a = s1.getMem a) := by
    have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 H := (hs1_reg .x10 (by decide)).trans ha0
    have hs1_a1 : s1.getReg .x11 = BitVec.ofNat 64 u := (hs1_reg .x11 (by decide)).trans ha1
    have hs1_a2 : s1.getReg .x12 = BitVec.ofNat 64 r := (hs1_reg .x12 (by decide)).trans ha2
    have hs1_a3 : s1.getReg .x13 = outPtr := (hs1_reg .x13 (by decide)).trans ha3
    have hs1_a4 : s1.getReg .x14 = BitVec.ofNat 64 dpPtr := (hs1_reg .x14 (by decide)).trans ha4
    have hs1_a5 : s1.getReg .x15 = BitVec.ofNat 64 stride := (hs1_reg .x15 (by decide)).trans ha5
    have hs1_a6 : s1.getReg .x16 = BitVec.ofNat 64 w := (hs1_reg .x16 (by decide)).trans ha6
    have hH1 : BitVec.ofNat 64 H + 0xffffffffffffffff#64 = BitVec.ofNat 64 (H - 1) := by
      rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg, bv_ofNat_sub_nat (by omega)]
    have hwb : BitVec.ofNat 64 w + 0xfffffffffffffffe#64 = BitVec.ofNat 64 b := by
      rw [show (0xfffffffffffffffe#64 : Word) = -2#64 by decide, ← BitVec.sub_eq_add_neg, bv_ofNat_sub_nat (by omega)]
      congr 1; omega
    have hub_bv : BitVec.ofNat 64 u - BitVec.ofNat 64 b = BitVec.ofNat 64 (u - b) := bv_ofNat_sub_nat hbu
    have hub8 : BitVec.ofNat 64 (u - b) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * (u - b)) := by
      have h3m : (3#64 : Word).toNat % 64 = 3 := by decide
      rw [h3m]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    have haddr_den : (BitVec.ofNat 64 (H - 1) * BitVec.ofNat 64 stride + BitVec.ofNat 64 dpPtr) +
        BitVec.ofNat 64 (8 * (u - b)) = BitVec.ofNat 64 (dpPtr + (H - 1) * stride + 8 * (u - b)) := by
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_comm ((H - 1) * stride) dpPtr]
    have hmem_den : s1.getMem (BitVec.ofNat 64 (dpPtr + (H - 1) * stride + 8 * (u - b))) = BitVec.ofNat 64 denom :=
      hdp1.1 (H - 1) (by omega) (u - b) (by omega)
    have hobl : uh1SymSetup.res.obligs s1 := by
      simp only [Result.obligs, uh1SymSetup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hs1_a0, hs1_a1, hs1_a4, hs1_a5, hs1_a6, hH1, hwb, hub_bv, hub8, haddr_den, BitVec.add_zero, and_true, true_and]
      have hH_le : (H - 1) * stride + stride ≤ (H + 1) * stride := by
        have h0 : H * stride ≤ (H + 1) * stride := Nat.mul_le_mul_right _ (by omega)
        have h1 : (H - 1) * stride + stride = H * stride := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      exact accessValid_wbdAddr _ (by omega) (by omega)
    have hst := symRun_reloc uh1SymSetup uh1IndepSetup hsubSet s1 hs1_pc hobl
    refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      SymState.regsPreserved uh1PresSetup s1 _, SymState.memEq_of_nil uh1MemNilSetup s1 _⟩
    · simp only [SymState.toState_pc, uh1SymSetup.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 5)) 52#64
    · simp only [SymState.toState_getReg, uh1SymSetup.res, RegFile.get, E.eval, BinOp.eval, hs1_a0, hH1, BitVec.add_zero]
    · simp only [SymState.toState_getReg, uh1SymSetup.res, RegFile.get, E.eval, BinOp.eval, hs1_a1, hs1_a6, hwb, hub_bv]
    · simp only [SymState.toState_getReg, uh1SymSetup.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs1_a0, hs1_a1, hs1_a2, hs1_a4, hs1_a5, hs1_a6, hH1, hwb, hub_bv, hub8, haddr_den, BitVec.add_zero, hmem_den]
      exact rv64_remu_ofNat r denom hr_lt64 hdenom_pos hdenom_lt64
    · simp only [SymState.toState_getReg, uh1SymSetup.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs1_a0, hs1_a1, hs1_a2, hs1_a4, hs1_a5, hs1_a6, hH1, hwb, hub_bv, hub8, haddr_den, BitVec.add_zero, hmem_den]
      exact rv64_divu_ofNat r denom hr_lt64 hdenom_pos hdenom_lt64
    · simp only [SymState.toState_getReg, uh1SymSetup.res, RegFile.get, E.eval, BinOp.eval, hs1_a3, BitVec.add_zero]
    · simp only [SymState.toState_getReg, uh1SymSetup.res, RegFile.get, E.eval, BinOp.eval, hs1_a0, BitVec.add_zero]
  -- Phase 3: call unrank_half0 (word 18) -> returns to word 19 at opaque s4
  have hdecJal18 : decodeInstruction 0xf69ff0ef#32 = some (.base (.JAL .x1 (-152#21))) := rfl
  have hstJal : Steps image s2 1 1 ((s2.setReg .x1 (base + BitVec.ofNat 64 (4 * 19))).setPC (base - 80#64)) := by
    have hf18 : fetch image s2 = some (.base (.JAL .x1 (-152#21))) := by
      rw [CodeAt.fetch_at hcode 18 _ hjalCode s2 hs2_pc, hdecJal18]
    have h1 := Steps.of_jal_ra hf18
    have hret19 : s2.pc + 4#64 = base + BitVec.ofNat 64 (4 * 19) := by rw [hs2_pc, BitVec.add_assoc]; rfl
    have htgt : s2.pc + signExtend21 (-152#21) = base - 80#64 := by
      rw [hs2_pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]; congr 1
    rwa [hret19, htgt] at h1
  set s3 := (s2.setReg .x1 (base + BitVec.ofNat 64 (4 * 19))).setPC (base - 80#64)
  have hdp3 : WotsDpTableAt g s3 := hdp1.of_getMem_eq fun a _ _ => by
    dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs2_mem]
  obtain ⟨st0, cy0, s4, hst0_le, hcy0_le, hst0, hs4_pc', hs4_reg0, hs4_mem_out, hs4_byte_out, hs4_byte_wr⟩ :=
    unrankHalf0_spec hcode0 g (H - 1) (u - b) r0 (by omega) (by omega) hr0_lt outPtr
      ⟨hout.1, by have := hout.2; omega⟩ s3 rfl hdp3
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 _ _ _ (by decide)]; exact hs2_a0)
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 _ _ _ (by decide)]; exact hs2_a1)
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 _ _ _ (by decide)]; exact hs2_a2)
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 _ _ _ (by decide)]; exact (hs2_reg .x13 (by decide)).trans ((hs1_reg .x13 (by decide)).trans ha3))
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 _ _ _ (by decide)]; exact (hs2_reg .x14 (by decide)).trans ((hs1_reg .x14 (by decide)).trans ha4))
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 _ _ _ (by decide)]; exact (hs2_reg .x15 (by decide)).trans ((hs1_reg .x15 (by decide)).trans ha5))
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 _ _ _ (by decide)]; exact (hs2_reg .x16 (by decide)).trans ((hs1_reg .x16 (by decide)).trans ha6))
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 19) := by
    have hbase4 : base.toNat % 4 = 0 := hcode.2.1
    have hal : (base + BitVec.ofNat 64 (4 * 19)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 19) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
      cases i with
      | zero =>
        simp only [Nat.testBit_zero, Nat.one_mod, show (0 : Nat) < 64 by decide, decide_true,
          Bool.true_and, Bool.not_true, Bool.and_false]
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero,
          BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
        have h2 : (base.toNat + 76) % 2 ^ 64 % 2 = 0 := by
          rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]; omega
        simp [h2]; omega
      | succ i' =>
        have h1 : (1 : Nat).testBit (i' + 1) = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (by decide : 1 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le i'))))
        simp [hi, h1]
    rw [hs4_pc']; dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; exact hal
  -- Phase 4: word 19 (t0 = s2 - 1) + shift loop (words 20..25) -> opaque s6 at word 26
  have hstPost := symRun_reloc uh1SymPostCall uh1IndepPostCall hsubPost s4 hs4_pc trivial
  set s5 := uh1SymPostCall.res.st.toState s4 (uh1SymPostCall.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 20) := by
    simp only [s5, SymState.toState_pc, uh1SymPostCall.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 4#64
  have hs4_s0 : s4.getReg .x8 = BitVec.ofNat 64 pos :=
    (hs4_reg0 .x8 (by decide)).trans (by simp [s3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne, hs2_s0])
  have hs4_s1 : s4.getReg .x9 = outPtr :=
    (hs4_reg0 .x9 (by decide)).trans (by simp [s3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne, hs2_s1])
  have hs4_s2 : s4.getReg .x18 = BitVec.ofNat 64 H :=
    (hs4_reg0 .x18 (by decide)).trans (by simp [s3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne, hs2_s2])
  have hs5_reg : RegsPreserved [.x5] s4 s5 := SymState.regsPreserved uh1PresPostCall s4 _
  have hs5_mem : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil uh1MemNilPostCall s4 _
  set rest := unrankHalf0 w b (H - 1) (u - b) r0
  have hrest_spec := Carry1.unrankHalf0_spec w b (H - 1) (u - b) r0 hr0_lt
  obtain ⟨s6, hstSh, hs6_pc, hs6_reg, hs6_mem_out, hs6_byte_out, hs6_lo, hs6_hi⟩ :=
    uh1_sh_loop hcode hsubSh0 hsubSh1 hsubSh2 hlbuCode hsb23 H pos hgeom.2.1 hpos_lt outPtr hout
      rest hrest_spec.1 (H - 1 - pos) s5 (by omega) hs5_pc
      (by simp only [s5, SymState.toState_getReg, uh1SymPostCall.res, RegFile.get, E.eval, BinOp.eval, hs4_s2]
          rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg,
            bv_ofNat_sub_nat (by omega)]; congr 1; omega)
      ((hs5_reg .x8 (by decide)).trans hs4_s0) ((hs5_reg .x9 (by decide)).trans hs4_s1)
      (fun i hi => by simp only [MachineState.getByte, hs5_mem]; exact hs4_byte_wr i (by omega))
      (fun i hi1 hi2 => by omega)
  -- Phase 5: words 26..27 (t1 = s1 + s0, t2 = a6 - 2) + word 28 (sb t2, 0(t1)) -> s8 at word 29
  have hstIns0 := symRun_reloc uh1SymIns0 uh1IndepIns0 hsubIns0 s6 hs6_pc trivial
  set s7 := uh1SymIns0.res.st.toState s6 (uh1SymIns0.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 28) := by
    simp only [s7, SymState.toState_pc, uh1SymIns0.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 8#64
  have hs7_reg : RegsPreserved [.x6, .x7] s6 s7 := SymState.regsPreserved uh1PresIns0 s6 _
  have hs7_mem : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil uh1MemNilIns0 s6 _
  have hs6_s0 : s6.getReg .x8 = BitVec.ofNat 64 pos := (hs6_reg .x8 (by decide)).trans ((hs5_reg .x8 (by decide)).trans hs4_s0)
  have hs6_s1 : s6.getReg .x9 = outPtr := (hs6_reg .x9 (by decide)).trans ((hs5_reg .x9 (by decide)).trans hs4_s1)
  have hs6_a6 : s6.getReg .x16 = BitVec.ofNat 64 w :=
    (hs6_reg .x16 (by decide)).trans ((hs5_reg .x16 (by decide)).trans
      ((hs4_reg0 .x16 (by decide)).trans (by simp [s3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne,
        (hs2_reg .x16 (by decide)).trans ((hs1_reg .x16 (by decide)).trans ha6)])))
  have hs7_x6 : s7.getReg .x6 = outPtr + BitVec.ofNat 64 pos := by
    simp only [s7, SymState.toState_getReg, uh1SymIns0.res, RegFile.get, E.eval, BinOp.eval, hs6_s1, hs6_s0]
  have hs7_x7 : s7.getReg .x7 = BitVec.ofNat 64 b := by
    simp only [s7, SymState.toState_getReg, uh1SymIns0.res, RegFile.get, E.eval, BinOp.eval, hs6_a6]
    rw [show (0xfffffffffffffffe#64 : Word) = -2#64 by decide, ← BitVec.sub_eq_add_neg,
      bv_ofNat_sub_nat (by omega)]; congr 1; omega
  have haddr28 : s7.getReg .x6 + signExtend12 0#12 = outPtr + BitVec.ofNat 64 pos := by
    rw [hs7_x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hval_pos : accessValid (s7.getReg .x6 + signExtend12 0#12) 1 = true := by
    rw [haddr28]; apply accessValid_of_nat _ 1
    · rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by have := hout.2; omega)]
      unfold MEMORY_BYTES; have := hout.2; omega
    · exact Nat.mod_one _
  have htrunc_b : (s7.getReg .x7).truncate 8 = BitVec.ofNat 8 b := by
    rw [hs7_x7]; apply BitVec.eq_of_toNat_eq
    have : b < 65 := by by_cases hg : g = 0 <;> simp [b, wotsGrpB, hg]
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hf28 : fetch image s7 = some (.base (.SB .x6 .x7 0#12)) := by
    rw [CodeAt.fetch_at hcode 28 _ hsb28 s7 hs7_pc, decode_sb_x7_x6_0]
  have hpc29 : s7.pc + 4#64 = base + BitVec.ofNat 64 (4 * 29) := by rw [hs7_pc, BitVec.add_assoc]; rfl
  have hst28 : Steps image s7 1 1
      ((s7.setByte (outPtr + BitVec.ofNat 64 pos) (BitVec.ofNat 8 b)).setPC (base + BitVec.ofNat 64 (4 * 29))) := by
    have h := Steps.of_sb hf28 hval_pos
    rwa [haddr28, htrunc_b, hpc29] at h
  set s8 := (s7.setByte (outPtr + BitVec.ofNat 64 pos) (BitVec.ofNat 8 b)).setPC (base + BitVec.ofNat 64 (4 * 29))
  -- Phase 6: Epilogue (words 29..34) + ret (word 35)
  have hreg_18 : RegsPreserved (unrankHalfClob ++ [.x1, .x8, .x9, .x18]) s1 s8 := by
    intro r hr
    have hnc : r ∉ unrankHalfClob := fun h => hr (List.mem_append_left _ h)
    have hns : r ∉ ([.x1, .x8, .x9, .x18] : List Reg) := fun h => hr (List.mem_append_right _ h)
    have h2 : r ∉ ([.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x18, .x28] : List Reg) := by
      cases r <;> first | exact absurd hnc (by decide) | exact absurd hns (by decide) | decide
    have h5 : r ∉ ([.x5] : List Reg) := fun h => hnc (by simp at h; subst h; decide)
    have h6 : r ∉ ([.x5, .x6, .x7] : List Reg) := by
      cases r <;> first | exact absurd hnc (by decide) | decide
    have h7 : r ∉ ([.x6, .x7] : List Reg) := by
      cases r <;> first | exact absurd hnc (by decide) | decide
    have hne1 : r ≠ .x1 := fun h => hns (by simp [h])
    dsimp only [s8]; rw [MachineState.getReg_setPC]
    change s7.getReg r = s1.getReg r
    rw [hs7_reg r h7, hs6_reg r h6, hs5_reg r h5, hs4_reg0 r hnc]
    dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 _ _ _ hne1.symm, hs2_reg r h2]
  have hmem_18 : MemEqOutside [(0x1300, 0x1318)] s1 s8 := by
    have hpos_tn : (outPtr + BitVec.ofNat 64 pos).toNat = outPtr.toNat + pos := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by have := hout.2; have := hpos_lt; omega)]
    have hlo_p : 0x1300 ≤ (outPtr + BitVec.ofNat 64 pos).toNat := by
      rw [hpos_tn]; exact Nat.le_trans hout.1 (Nat.le_add_right _ _)
    have hhi_p : (outPtr + BitVec.ofNat 64 pos).toNat < 0x1318 := by
      rw [hpos_tn]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos_lt _) hout.2
    have hal := alignToDword_in_digits hlo_p hhi_p
    intro a ha
    dsimp only [s8]; rw [MachineState.getMem_setPC]
    rw [setByte_memEqOutside s7 _ _
          (fun addr haddr => by have := haddr (0x1300, 0x1318) (by simp); intro heq; subst heq; omega) a ha,
        hs7_mem, hs6_mem_out a ha, hs5_mem, hs4_mem_out a ha]
    dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs2_mem]
  have hs8_sp : s8.getReg .x2 = sp + 0xffffffffffffffe0#64 := (hreg_18 .x2 (by decide)).trans hs1_sp
  have hs8_s0 : s8.getReg .x8 = BitVec.ofNat 64 pos := by
    dsimp only [s8]; rw [MachineState.getReg_setPC]; exact (hs7_reg .x8 (by decide)).trans hs6_s0
  have hsp_slot : ∀ off ≤ 24, off % 8 = 0 →
      (sp + 0xffffffffffffffe0#64) + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 (32 - off) := by
    intro off hoff _
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    apply congrArg (sp + ·)
    apply BitVec.eq_of_toNat_eq
    have h32 : (0xffffffffffffffe0#64 : Word).toNat = 2 ^ 64 - 32 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_neg, h32, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hne : 32 - off ≠ 0 := by omega
    simp [hne]; omega
  have hsp32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := by rw [BitVec.sub_eq_add_neg]; congr 1
  have hoblEpil : uh1SymEpil.res.obligs s8 := by
    simp only [Result.obligs, uh1SymEpil.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs8_sp, BitVec.add_zero, and_true, true_and]
    rw [hsp_slot 24 (by omega) (by omega), hsp_slot 16 (by omega) (by omega),
        hsp_slot 8 (by omega) (by omega), hsp32]
    exact ⟨hsp_valid 8 (by omega) (by omega), hsp_valid 16 (by omega) (by omega),
           hsp_valid 24 (by omega) (by omega), hsp_valid 32 (by omega) (by omega)⟩
  have hstEpil := symRun_reloc uh1SymEpil uh1IndepEpil hsubEpil s8 rfl hoblEpil
  set s9 := uh1SymEpil.res.st.toState s8 (uh1SymEpil.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
  have hs9_pc : s9.pc = base + BitVec.ofNat 64 (4 * 35) := by
    simp only [s9, SymState.toState_pc, uh1SymEpil.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) 24#64
  have hsp_mem_eq : ∀ k ≤ 32, s8.getMem (sp - BitVec.ofNat 64 k) = s1.getMem (sp - BitVec.ofNat 64 k) := by
    intro k hk
    exact hmem_18 _ (by intro rng hrng; simp at hrng; subst hrng
                        rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hs9_reg' : RegsPreserved [.x1, .x2, .x8, .x9, .x10, .x18] s8 s9 := SymState.regsPreserved uh1PresEpil s8 _
  have hs9_ra : s9.getReg .x1 = s.getReg .x1 := by
    simp only [s9, SymState.toState_getReg, uh1SymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hs8_sp, BitVec.add_zero, hsp32, hsp_mem_eq 32 (by omega)]; exact hs1_saved.1
  have hreg_all : RegsPreserved unrankHalfClob s s9 := by
    have hsp_add : (sp + 0xffffffffffffffe0#64) + 32#64 = sp := by
      rw [BitVec.add_assoc, show (0xffffffffffffffe0#64 : Word) + 32#64 = 0#64 by decide, BitVec.add_zero]
    intro r hr
    by_cases h1 : r = .x1; · subst h1; exact hs9_ra
    by_cases h2 : r = .x2; · subst h2; simp only [s9, SymState.toState_getReg, uh1SymEpil.res, RegFile.get, E.eval, BinOp.eval, hs8_sp, hsp_add, sp]
    by_cases h8 : r = .x8; · subst h8; simp only [s9, SymState.toState_getReg, uh1SymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs8_sp, hsp_slot 8 (by omega) (by omega), hsp_mem_eq 24 (by omega)]; exact hs1_saved.2.1
    by_cases h9 : r = .x9; · subst h9; simp only [s9, SymState.toState_getReg, uh1SymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs8_sp, hsp_slot 16 (by omega) (by omega), hsp_mem_eq 16 (by omega)]; exact hs1_saved.2.2.1
    by_cases h18 : r = .x18; · subst h18; simp only [s9, SymState.toState_getReg, uh1SymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs8_sp, hsp_slot 24 (by omega) (by omega), hsp_mem_eq 8 (by omega)]; exact hs1_saved.2.2.2
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    have hr' : r ∉ ([.x1, .x2, .x8, .x9, .x10, .x18] : List Reg) := by simp [h1, h2, h8, h9, h10, h18]
    have hr18 : r ∉ (unrankHalfClob ++ [.x1, .x8, .x9, .x18]) := by simp [List.mem_append, hr, h1, h8, h9, h18]
    have hr2 : r ∉ ([.x2] : List Reg) := by simp [h2]
    exact (hs9_reg' r hr').trans ((hreg_18 r hr18).trans (hs1_reg r hr2))
  have hstRet := Steps.of_ret hcode 35 hretCode s9 hs9_pc
  set t := s9.setPC (s9.getReg .x1 &&& ~~~1#64)
  have ht_mem8 : ∀ a, t.getMem a = s8.getMem a := fun a => by
    dsimp only [t]; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil uh1MemNilEpil s8 _ a
  have hstAll := (((((hstProl.trans hstSet).trans hstJal).trans hst0).trans (Steps.of_eq hstPost rfl rfl)).trans
    hstSh).trans (((Steps.of_eq hstIns0 rfl rfl).trans hst28).trans (Steps.of_eq (hstEpil.trans hstRet) rfl rfl))
  have hstPost_v : uh1SymPostCall.res.steps = 1 := rfl
  have hcyPost_v : uh1SymPostCall.res.cycles = 1 := rfl
  have hstIns0_v : uh1SymIns0.res.steps = 2 := rfl
  have hcyIns0_v : uh1SymIns0.res.cycles = 2 := rfl
  have hstEpil_v : uh1SymEpil.res.steps = 6 := rfl
  have hcyEpil_v : uh1SymEpil.res.cycles = 6 := rfl
  have hH1_eq : (H - 1) + 1 = H := Nat.sub_add_cancel (by have := hgeom.1; omega)
  have hsub_le : H - 1 - pos ≤ H - 1 := Nat.sub_le _ _
  have hub_le : u - b ≤ u := Nat.sub_le _ _
  refine ⟨5 + 13 + 1 + st0 + 1 + (6 * (H - 1 - pos) + 1) + 2 + 1 + 7,
          5 + 22 + 1 + cy0 + 1 + (6 * (H - 1 - pos) + 1) + 2 + 1 + 7, t,
    by omega,
    by omega,
    Steps.of_eq hstAll (by simp only [hstPost_v, hstIns0_v, hstEpil_v]; try omega)
                       (by simp only [hcyPost_v, hcyIns0_v, hcyEpil_v]; try omega),
    by change s9.getReg .x1 &&& ~~~1#64 = _; rw [hs9_ra],
    by dsimp only [t]; rw [MachineState.getReg_setPC]
       simp only [s9, SymState.toState_getReg, uh1SymEpil.res, RegFile.get, E.eval, BinOp.eval, hs8_s0, BitVec.add_zero]
       rfl,
    fun r hr => by dsimp only [t]; rw [MachineState.getReg_setPC]; exact hreg_all r hr,
    fun a ha => by
      have h1 := ha (0x1300, 0x1318) (by simp)
      have h2 := ha (sp.toNat - 32, sp.toNat) (by simp)
      rw [ht_mem8, hmem_18 a (by intro r hr; simp at hr; subst hr; exact h1),
          hs1_mem_out a (by intro r hr; simp at hr; subst hr; exact h2)],
    ?_, ?_⟩
  · intro a ha1 ha2 ha_out
    have hne : a ≠ outPtr + BitVec.ofNat 64 pos := by
      intro heq; subst heq
      have hposH : pos < H := hpos_lt
      have hpos_tn : (outPtr + BitVec.ofNat 64 pos).toNat = outPtr.toNat + pos := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by have := hout.2; omega)]
      rw [hpos_tn] at ha_out
      omega
    have h1 : t.getByte a = s7.getByte a := by
      simp only [MachineState.getByte, ht_mem8]
      have := getByte_setByte_ne s7 (outPtr + BitVec.ofNat 64 pos) a (BitVec.ofNat 8 b) hne
      simpa [s8, MachineState.getByte, MachineState.getMem_setPC] using this
    rw [h1, show s7.getByte a = s6.getByte a by simp [MachineState.getByte, hs7_mem],
        hs6_byte_out a ha_out, show s5.getByte a = s4.getByte a by simp [MachineState.getByte, hs5_mem],
        hs4_byte_out a (by omega)]
    have hal := alignToDword_in_digits ha1 ha2
    simp only [MachineState.getByte, s3, MachineState.getMem_setPC, MachineState.getMem_setReg, hs2_mem]
    rw [hs1_mem_out _ (by intro rng hrng; simp at hrng; subst hrng; omega)]
  · intro i hi
    have hdig : (unrankHalf1 w b H u r).getD i 0 =
        if i < pos then rest.getD i 0 else if i = pos then b else rest.getD (i - 1) 0 := by
      change (rest.take pos ++ b :: rest.drop pos).getD i 0 = _
      have hlen_rest : rest.length = H - 1 := hrest_spec.1
      have hposH : pos < H := hpos_lt
      have hlen_tk : (rest.take pos).length = pos := by simp [List.length_take, hlen_rest]; omega
      simp only [List.getD_eq_getElem?_getD]
      by_cases hlt : i < pos
      · rw [if_pos hlt, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
      · rw [if_neg hlt, List.getElem?_append_right (by omega), hlen_tk]
        by_cases heq : i = pos
        · subst heq; simp
        · rw [if_neg heq, show i - pos = (i - pos - 1) + 1 by omega, List.getElem?_cons_succ,
            List.getElem?_drop, show pos + (i - pos - 1) = i - 1 by omega]
    rw [hdig]
    by_cases heq : i = pos
    · subst heq; rw [if_neg (Nat.lt_irrefl _), if_pos rfl]
      simp only [MachineState.getByte, ht_mem8]
      exact getByte_setByte_eq s7 _ _
    · have hne : outPtr + BitVec.ofNat 64 i ≠ outPtr + BitVec.ofNat 64 pos := by
        intro hq; have h := congrArg BitVec.toNat hq
        rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          Nat.mod_eq_of_lt (by have := hout.2; omega), Nat.mod_eq_of_lt (by have := hout.2; omega)] at h
        omega
      have h1 : t.getByte (outPtr + BitVec.ofNat 64 i) = s6.getByte (outPtr + BitVec.ofNat 64 i) := by
        simp only [MachineState.getByte, ht_mem8]
        have := getByte_setByte_ne s7 (outPtr + BitVec.ofNat 64 pos) (outPtr + BitVec.ofNat 64 i) (BitVec.ofNat 8 b) hne
        simpa [s8, MachineState.getByte, MachineState.getMem_setPC, hs7_mem] using this
      rw [h1]
      by_cases hlt : i < pos
      · rw [if_pos hlt]; exact hs6_lo i hlt
      · rw [if_neg hlt, if_neg heq]; exact hs6_hi i (by omega) hi

/-! ## Section 4: `wots_unrank` (`178` words)

Complete MitM WOTS+C unranker: given layer `l < 4` in `a0`, 128-bit `rank < N_HTX l` in `(a1, a2)`,
`WotsDpTableAt (wotsGrpOfLayer l) s`, and `HT_PARAMS[l].N_HTX_{lo,hi}` at
`ADDR_HT_PARAMS + 128*l + {32, 40}`, writes `Carry1.unrankWots l rank` bytes to
`[ADDR_DIGITS, ADDR_DIGITS + htL l)` and returns `SchemeCodec.step1Idx l (unrankWots l rank)` in `a0`. -/

/-- Registers clobbered by `wots_unrank` (all callee-saved registers `ra, sp, s0..s11` are preserved). -/
def wotsUnrankClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Stack-pointer safety precondition for `wots_unrank` (`96` bytes total: `64` own + `32` in `unrank_half1`). -/
def SpWotsUnrankOk (sp : Word) : Prop :=
  0x1f0040 ≤ sp.toNat ∧ sp.toNat ≤ SEL_LO ∧ sp.toNat % 8 = 0

/-- Tight cycle upper bound for `wots_unrank` on layer `l`. -/
def wotsUnrankMaxCycles (l : Nat) : Nat :=
  if l < 2 then 4985 else 4192

theorem wotsUnrank_cycles_le (l : Nat) : wotsUnrankMaxCycles l ≤ 5500 := by
  unfold wotsUnrankMaxCycles; split <;> omega

/-- The bounds sit under the donor's (`5,200` on layers 0, 1; `4,400` on layers 2, 3). -/
theorem wotsUnrank_cycles_le_donor (l : Nat) :
    wotsUnrankMaxCycles l ≤ if l < 2 then 5200 else 4400 := by
  unfold wotsUnrankMaxCycles; split <;> omega

/-! ### Pure MitM symmetry & `step1Idx` helper lemmas -/

private theorem mitmCnt_symm (w b H V sA : Nat) (hsA : sA ≤ V) :
    mitmCnt w b H V (V - sA) = mitmCnt w b H V sA := by
  unfold mitmCnt mitmCnt0 mitmCnt1; dsimp only
  have hsub : V - (V - sA) = sA := Nat.sub_sub_self hsA
  rw [hsub, Nat.mul_add, Nat.mul_add]
  have h1 : dpCnt w b H 0 (V - sA) * dpCnt w b H 0 sA = dpCnt w b H 0 sA * dpCnt w b H 0 (V - sA) := Nat.mul_comm _ _
  have h2 : dpCnt w b H 0 (V - sA) * dp1H w b H sA = dp1H w b H sA * dpCnt w b H 0 (V - sA) := Nat.mul_comm _ _
  have h3 : dp1H w b H (V - sA) * dpCnt w b H 0 sA = dpCnt w b H 0 sA * dp1H w b H (V - sA) := Nat.mul_comm _ _
  rw [h1, h2, h3]; omega

private theorem mitmPref_symm (w b H V : Nat) :
    ∀ k ≤ V + 1, mitmPref w b H V k + mitmPref w b H V (V + 1 - k) = mitmPref w b H V (V + 1) := by
  intro k
  induction k with
  | zero => intro _; simp [mitmPref]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have h1 : V + 1 - k = (V + 1 - (k + 1)) + 1 := by omega
    rw [h1, mitmPref] at hprev
    rw [mitmPref]
    have hsym : mitmCnt w b H V (V + 1 - (k + 1)) = mitmCnt w b H V k := by
      rw [show V + 1 - (k + 1) = V - k by omega]; exact mitmCnt_symm w b H V k (by omega)
    omega

private theorem mitmPref_mono (w b H V : Nat) :
    ∀ i j, i ≤ j → mitmPref w b H V i ≤ mitmPref w b H V j := by
  intro i j hij
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases h : i ≤ j
    · exact Nat.le_trans (ih h) (by rw [mitmPref]; exact Nat.le_add_right _ _)
    · rw [show i = j + 1 by omega]

private theorem mitmFindSA_from_eq {w b H V sA : Nat} (hsA : sA ≤ V) :
    ∀ k r, k ≤ sA → mitmPref w b H V sA ≤ mitmPref w b H V k + r →
      mitmPref w b H V k + r < mitmPref w b H V (sA + 1) →
      mitmFindSA w b H V r k = (sA, mitmPref w b H V k + r - mitmPref w b H V sA) := by
  intro k
  induction hrem : sA - k generalizing k with
  | zero =>
    intro r hk h1 h2
    have hkeq : k = sA := by omega
    subst hkeq
    rw [mitmFindSA, if_pos hsA]
    have hrc : r < mitmCnt w b H V k := by rw [mitmPref] at h2; omega
    rw [if_pos hrc]; exact Prod.ext rfl (by omega)
  | succ m ih =>
    intro r hk h1 h2
    have hkl : k ≤ V := by omega
    rw [mitmFindSA, if_pos hkl]
    have hm : mitmPref w b H V (k + 1) ≤ mitmPref w b H V sA := mitmPref_mono w b H V (k + 1) sA (by omega)
    rw [mitmPref] at hm
    have hge : ¬ r < mitmCnt w b H V k := by omega
    rw [if_neg hge]
    have hpr : mitmPref w b H V (k + 1) + (r - mitmCnt w b H V k) = mitmPref w b H V k + r := by
      rw [mitmPref]; omega
    rw [ih (k + 1) (by omega) (r - mitmCnt w b H V k) (by omega) (by omega) (by omega), hpr]

private theorem mitmFindSA_eq_of_bounds {w b H V r sA : Nat}
    (hsA : sA ≤ V) (h1 : mitmPref w b H V sA ≤ r) (h2 : r < mitmPref w b H V (sA + 1)) :
    mitmFindSA w b H V r 0 = (sA, r - mitmPref w b H V sA) := by
  have h := mitmFindSA_from_eq (w := w) (b := b) (H := H) (V := V) hsA 0 r (Nat.zero_le _)
    (by simp [mitmPref]; exact h1) (by simp [mitmPref]; exact h2)
  simpa [mitmPref] using h

private theorem list_range_find_eq_some :
    ∀ (n k : Nat) (p : Nat → Bool),
      k < n → (∀ i < k, p i = false) → p k = true → (List.range n).find? p = some k := by
  intro n
  induction n with
  | zero => intro _ _ hk; omega
  | succ n ih =>
    intro k p hk hlt heq
    rw [List.range_succ, List.find?_append]
    by_cases hkn : k < n
    · rw [ih k p hkn hlt heq]; rfl
    · have hkeq : k = n := by omega
      subst hkeq
      have hnone : (List.range k).find? p = none := by
        rw [List.find?_eq_none]
        intro x hx; rw [List.mem_range] at hx; simp [hlt x hx]
      rw [hnone]; simp [heq]

private theorem list_range_find_eq_none :
    ∀ (n : Nat) (p : Nat → Bool),
      (∀ i < n, p i = false) → (List.range n).find? p = none := by
  intro n p hall
  rw [List.find?_eq_none]
  intro x hx; rw [List.mem_range] at hx; simp [hall x hx]

private theorem wotsLayerParams (l : Nat) (hl : l < 4) :
    let g := wotsGrpOfLayer l
    htW l = wotsGrpW g ∧
    htW l - 2 = wotsGrpB g ∧
    htHalfL l = wotsGrpH g ∧
    htV l = wotsGrpV g ∧
    htL l = 2 * wotsGrpH g ∧
    N_HTX l = mitmPref (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) (wotsGrpV g) (wotsGrpV g + 1) ∧
    0 < N_HTX l % 2 ^ 64 ∧
    N_HTX l < 2 ^ 128 := by
  have h0 : 0 < N_HTX_0 % 2 ^ 64 ∧ N_HTX_0 < 2 ^ 128 := by unfold N_HTX_0; omega
  have h2 : 0 < N_HTX_2 % 2 ^ 64 ∧ N_HTX_2 < 2 ^ 128 := by unfold N_HTX_2; omega
  have h3 : 0 < N_HTX_3 % 2 ^ 64 ∧ N_HTX_3 < 2 ^ 128 := by unfold N_HTX_3; omega
  have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl_cases with rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, (Carry1.mitmPref_total 0).symm, h0.1, h0.2⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, (Carry1.mitmPref_total 1).symm, h0.1, h0.2⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, (Carry1.mitmPref_total 2).symm, h2.1, h2.2⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, (Carry1.mitmPref_total 3).symm, h3.1, h3.2⟩

private theorem unrankHalf1_getD_b {w b H u r : Nat} (hb : b < w) (hH : 2 ≤ H) (hr : r < dp1H w b H u) :
    let pos := r / dpCnt w b (H - 1) 0 (u - b)
    let digits := unrankHalf1 w b H u r
    pos < H ∧ digits.length = H ∧
    (∀ i < H, digits.getD i 0 < w) ∧
    digits.getD pos 0 = b ∧
    (∀ i < H, i ≠ pos → digits.getD i 0 ≠ b) := by
  have hbu : b ≤ u := by
    by_contra hlt
    have : dp1H w b H u = 0 := by unfold dp1H; simp [hlt]
    omega
  have hr_mul : r < H * dpCnt w b (H - 1) 0 (u - b) := by
    unfold dp1H at hr; simp [hbu, show 0 < H by omega] at hr; exact hr
  have hdenom_pos : 0 < dpCnt w b (H - 1) 0 (u - b) := by
    by_contra h0; have : dpCnt w b (H - 1) 0 (u - b) = 0 := by omega
    rw [this, Nat.mul_zero] at hr_mul; omega
  set denom := dpCnt w b (H - 1) 0 (u - b)
  set pos := r / denom
  set r0 := r % denom
  have hpos : pos < H := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr0 : r0 < denom := Nat.mod_lt r hdenom_pos
  set rest := unrankHalf0 w b (H - 1) (u - b) r0
  have hrest := Carry1.unrankHalf0_spec w b (H - 1) (u - b) r0 hr0
  have hlen_rest : rest.length = H - 1 := hrest.1
  have hlen_tk : (rest.take pos).length = pos := by simp [List.length_take, hlen_rest]; omega
  have hlen : (unrankHalf1 w b H u r).length = H := by
    change (rest.take pos ++ b :: rest.drop pos).length = H
    simp [List.length_append, List.length_take, List.length_drop, hlen_rest]; omega
  have hget : ∀ i < H, (unrankHalf1 w b H u r).getD i 0 =
      if i < pos then rest.getD i 0 else if i = pos then b else rest.getD (i - 1) 0 := by
    intro i hi
    change (rest.take pos ++ b :: rest.drop pos).getD i 0 = _
    simp only [List.getD_eq_getElem?_getD]
    by_cases hlt : i < pos
    · rw [if_pos hlt, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
    · rw [if_neg hlt, List.getElem?_append_right (by omega), hlen_tk]
      by_cases heq : i = pos
      · subst heq; simp
      · rw [if_neg heq, show i - pos = (i - pos - 1) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_drop, show pos + (i - pos - 1) = i - 1 by omega]
  have hrest_get : ∀ j < H - 1, rest.getD j 0 < w ∧ rest.getD j 0 ≠ b := by
    intro j hj
    have hj' : j < rest.length := by omega
    have hmem : rest[j] ∈ rest := List.getElem_mem hj'
    have hgd : rest.getD j 0 = rest[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; rfl
    rw [hgd]; exact hrest.2.2.1 _ hmem
  refine ⟨hpos, hlen, ?_, ?_, ?_⟩
  · intro i hi; rw [hget i hi]
    split
    · exact (hrest_get i (by omega)).1
    · split
      · exact hb
      · exact (hrest_get (i - 1) (by omega)).1
  · rw [hget pos hpos, if_neg (Nat.lt_irrefl _), if_pos rfl]
  · intro i hi hne; rw [hget i hi]
    by_cases hlt : i < pos
    · rw [if_pos hlt]; exact (hrest_get i (by omega)).2
    · rw [if_neg hlt, if_neg hne]; exact (hrest_get (i - 1) (by omega)).2

private theorem unrankHalf0_getD_props {w b H u r : Nat} (hr : r < dpCnt w b H 0 u) :
    let digits := unrankHalf0 w b H u r
    digits.length = H ∧ ∀ i < H, digits.getD i 0 < w ∧ digits.getD i 0 ≠ b := by
  have hspec := Carry1.unrankHalf0_spec w b H u r hr
  refine ⟨hspec.1, fun i hi => ?_⟩
  have hi' : i < (unrankHalf0 w b H u r).length := by omega
  have hgd : (unrankHalf0 w b H u r).getD i 0 = (unrankHalf0 w b H u r)[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
  rw [hgd]; exact hspec.2.2.1 _ (List.getElem_mem hi')

/-! ### `wots_unrank` symbolic blocks (`178` words) -/

private def wuBlkProl    : List (BitVec 32) := (wotsUnrankCode.drop 0).take 9
private def wuBlkHdr     : List (BitVec 32) := (wotsUnrankCode.drop 9).take 10
private def wuBlkG0      : List (BitVec 32) := (wotsUnrankCode.drop 19).take 10
private def wuBlkG1      : List (BitVec 32) := (wotsUnrankCode.drop 29).take 8
private def wuBlkSym0    : List (BitVec 32) := (wotsUnrankCode.drop 37).take 6
private def wuBlkSym1    : List (BitVec 32) := (wotsUnrankCode.drop 43).take 1
private def wuBlkSym2    : List (BitVec 32) := (wotsUnrankCode.drop 44).take 1
private def wuBlkMkBack  : List (BitVec 32) := (wotsUnrankCode.drop 45).take 6
private def wuBlkBsInit  : List (BitVec 32) := (wotsUnrankCode.drop 51).take 2
private def wuBlkBs0     : List (BitVec 32) := (wotsUnrankCode.drop 53).take 1
private def wuBlkBs1     : List (BitVec 32) := (wotsUnrankCode.drop 54).take 7
private def wuBlkBs2     : List (BitVec 32) := (wotsUnrankCode.drop 61).take 1
private def wuBlkBs3     : List (BitVec 32) := (wotsUnrankCode.drop 62).take 2
private def wuBlkBsLo    : List (BitVec 32) := (wotsUnrankCode.drop 64).take 2
private def wuBlkBsHi    : List (BitVec 32) := (wotsUnrankCode.drop 66).take 2
private def wuBlkBsDone  : List (BitVec 32) := (wotsUnrankCode.drop 68).take 1
private def wuBlkFront   : List (BitVec 32) := (wotsUnrankCode.drop 69).take 9
private def wuBlkFixBack : List (BitVec 32) := (wotsUnrankCode.drop 78).take 13
private def wuBlkHaveSA0 : List (BitVec 32) := (wotsUnrankCode.drop 91).take 25
private def wuBlkHaveSA1 : List (BitVec 32) := (wotsUnrankCode.drop 116).take 1
private def wuBlkHaveSA2 : List (BitVec 32) := (wotsUnrankCode.drop 117).take 1
private def wuBlkC1Pre   : List (BitVec 32) := (wotsUnrankCode.drop 118).take 6
private def wuBlkC1Mid   : List (BitVec 32) := (wotsUnrankCode.drop 125).take 10
private def wuBlkC1Post  : List (BitVec 32) := (wotsUnrankCode.drop 136).take 5
private def wuBlkC1End   : List (BitVec 32) := (wotsUnrankCode.drop 142).take 2
private def wuBlkC0Pre   : List (BitVec 32) := (wotsUnrankCode.drop 144).take 2
private def wuBlkC0Mid   : List (BitVec 32) := (wotsUnrankCode.drop 147).take 9
private def wuBlkC0Post  : List (BitVec 32) := (wotsUnrankCode.drop 157).take 4
private def wuBlkC0Sub   : List (BitVec 32) := (wotsUnrankCode.drop 161).take 1
private def wuBlkC0End   : List (BitVec 32) := (wotsUnrankCode.drop 163).take 2
private def wuBlkC00Pre  : List (BitVec 32) := (wotsUnrankCode.drop 165).take 1
private def wuBlkC00End  : List (BitVec 32) := (wotsUnrankCode.drop 167).take 1
private def wuBlkEpil    : List (BitVec 32) := (wotsUnrankCode.drop 168).take 9

shrincs_block wuSymProl := symRun {} wuBlkProl 0x1000#64 wuBlkProl.length
shrincs_block wuSymHdr := symRun {} wuBlkHdr 0x1000#64 wuBlkHdr.length
shrincs_block wuSymG0 := symRun {} wuBlkG0 0x1000#64 wuBlkG0.length
shrincs_block wuSymG1 := symRun {} wuBlkG1 0x1000#64 wuBlkG1.length
shrincs_block wuSymSym0 := symRun {} wuBlkSym0 0x1000#64 wuBlkSym0.length
shrincs_block wuSymSym1 := symRun {} wuBlkSym1 0x1000#64 wuBlkSym1.length
shrincs_block wuSymSym2 := symRun {} wuBlkSym2 0x1000#64 wuBlkSym2.length
shrincs_block wuSymMkBack := symRun {} wuBlkMkBack 0x1000#64 wuBlkMkBack.length
shrincs_block wuSymBsInit := symRun {} wuBlkBsInit 0x1000#64 wuBlkBsInit.length
shrincs_block wuSymBs0 := symRun {} wuBlkBs0 0x1000#64 wuBlkBs0.length
shrincs_block wuSymBs1 := symRun {} wuBlkBs1 0x1000#64 wuBlkBs1.length
shrincs_block wuSymBs2 := symRun {} wuBlkBs2 0x1000#64 wuBlkBs2.length
shrincs_block wuSymBs3 := symRun {} wuBlkBs3 0x1000#64 wuBlkBs3.length
shrincs_block wuSymBsLo := symRun {} wuBlkBsLo 0x1000#64 wuBlkBsLo.length
shrincs_block wuSymBsHi := symRun {} wuBlkBsHi 0x1000#64 wuBlkBsHi.length
shrincs_block wuSymBsDone := symRun {} wuBlkBsDone 0x1000#64 wuBlkBsDone.length
shrincs_block wuSymFront := symRun {} wuBlkFront 0x1000#64 wuBlkFront.length
shrincs_block wuSymFixBack := symRun {} wuBlkFixBack 0x1000#64 wuBlkFixBack.length
shrincs_block wuSymHaveSA0 := symRun {} wuBlkHaveSA0 0x1000#64 wuBlkHaveSA0.length
shrincs_block wuSymHaveSA1 := symRun {} wuBlkHaveSA1 0x1000#64 wuBlkHaveSA1.length
shrincs_block wuSymHaveSA2 := symRun {} wuBlkHaveSA2 0x1000#64 wuBlkHaveSA2.length
shrincs_block wuSymC1Pre := symRun {} wuBlkC1Pre 0x1000#64 wuBlkC1Pre.length
shrincs_block wuSymC1Mid := symRun {} wuBlkC1Mid 0x1000#64 wuBlkC1Mid.length
shrincs_block wuSymC1Post := symRun {} wuBlkC1Post 0x1000#64 wuBlkC1Post.length
shrincs_block wuSymC1End := symRun {} wuBlkC1End 0x1000#64 wuBlkC1End.length
shrincs_block wuSymC0Pre := symRun {} wuBlkC0Pre 0x1000#64 wuBlkC0Pre.length
shrincs_block wuSymC0Mid := symRun {} wuBlkC0Mid 0x1000#64 wuBlkC0Mid.length
shrincs_block wuSymC0Post := symRun {} wuBlkC0Post 0x1000#64 wuBlkC0Post.length
shrincs_block wuSymC0Sub := symRun {} wuBlkC0Sub 0x1000#64 wuBlkC0Sub.length
shrincs_block wuSymC0End := symRun {} wuBlkC0End 0x1000#64 wuBlkC0End.length
shrincs_block wuSymC00Pre := symRun {} wuBlkC00Pre 0x1000#64 wuBlkC00Pre.length
shrincs_block wuSymC00End := symRun {} wuBlkC00End 0x1000#64 wuBlkC00End.length
shrincs_block wuSymEpil := symRun {} wuBlkEpil 0x1000#64 wuBlkEpil.length

private theorem wuIndepProl : allPcIndep wuBlkProl = true := rfl
private theorem wuIndepHdr : allPcIndep wuBlkHdr = true := rfl
private theorem wuIndepG0 : allPcIndep wuBlkG0 = true := rfl
private theorem wuIndepG1 : allPcIndep wuBlkG1 = true := rfl
private theorem wuIndepSym0 : allPcIndep wuBlkSym0 = true := rfl
private theorem wuIndepSym1 : allPcIndep wuBlkSym1 = true := rfl
private theorem wuIndepSym2 : allPcIndep wuBlkSym2 = true := rfl
private theorem wuIndepMkBack : allPcIndep wuBlkMkBack = true := rfl
private theorem wuIndepBsInit : allPcIndep wuBlkBsInit = true := rfl
private theorem wuIndepBs0 : allPcIndep wuBlkBs0 = true := rfl
private theorem wuIndepBs1 : allPcIndep wuBlkBs1 = true := rfl
private theorem wuIndepBs2 : allPcIndep wuBlkBs2 = true := rfl
private theorem wuIndepBs3 : allPcIndep wuBlkBs3 = true := rfl
private theorem wuIndepBsLo : allPcIndep wuBlkBsLo = true := rfl
private theorem wuIndepBsHi : allPcIndep wuBlkBsHi = true := rfl
private theorem wuIndepBsDone : allPcIndep wuBlkBsDone = true := rfl
private theorem wuIndepFront : allPcIndep wuBlkFront = true := rfl
private theorem wuIndepFixBack : allPcIndep wuBlkFixBack = true := rfl
private theorem wuIndepHaveSA0 : allPcIndep wuBlkHaveSA0 = true := rfl
private theorem wuIndepHaveSA1 : allPcIndep wuBlkHaveSA1 = true := rfl
private theorem wuIndepHaveSA2 : allPcIndep wuBlkHaveSA2 = true := rfl
private theorem wuIndepC1Pre : allPcIndep wuBlkC1Pre = true := rfl
private theorem wuIndepC1Mid : allPcIndep wuBlkC1Mid = true := rfl
private theorem wuIndepC1Post : allPcIndep wuBlkC1Post = true := rfl
private theorem wuIndepC1End : allPcIndep wuBlkC1End = true := rfl
private theorem wuIndepC0Pre : allPcIndep wuBlkC0Pre = true := rfl
private theorem wuIndepC0Mid : allPcIndep wuBlkC0Mid = true := rfl
private theorem wuIndepC0Post : allPcIndep wuBlkC0Post = true := rfl
private theorem wuIndepC0Sub : allPcIndep wuBlkC0Sub = true := rfl
private theorem wuIndepC0End : allPcIndep wuBlkC0End = true := rfl
private theorem wuIndepC00Pre : allPcIndep wuBlkC00Pre = true := rfl
private theorem wuIndepC00End : allPcIndep wuBlkC00End = true := rfl
private theorem wuIndepEpil : allPcIndep wuBlkEpil = true := rfl

private theorem wuPresProl : regFilePreserved [.x2] wuSymProl.res.st.regs = true := rfl
private theorem wuPresHdr : regFilePreserved [.x5, .x6, .x14, .x15, .x19] wuSymHdr.res.st.regs = true := rfl
private theorem wuPresG0 : regFilePreserved [.x8, .x9, .x18, .x20, .x21, .x22, .x30] wuSymG0.res.st.regs = true := rfl
private theorem wuPresG1 : regFilePreserved [.x8, .x9, .x18, .x20, .x21, .x22, .x30] wuSymG1.res.st.regs = true := rfl
private theorem wuPresSym0 : regFilePreserved [.x13, .x28, .x29, .x31] wuSymSym0.res.st.regs = true := rfl
private theorem wuPresSym1 : regFilePreserved [] wuSymSym1.res.st.regs = true := rfl
private theorem wuPresSym2 : regFilePreserved [] wuSymSym2.res.st.regs = true := rfl
private theorem wuPresMkBack : regFilePreserved [.x5, .x7, .x11, .x12, .x13] wuSymMkBack.res.st.regs = true := rfl
private theorem wuPresBsInit : regFilePreserved [.x5, .x6] wuSymBsInit.res.st.regs = true := rfl
private theorem wuPresBs0 : regFilePreserved [] wuSymBs0.res.st.regs = true := rfl
private theorem wuPresBs1 : regFilePreserved [.x7, .x28, .x29] wuSymBs1.res.st.regs = true := rfl
private theorem wuPresBs2 : regFilePreserved [] wuSymBs2.res.st.regs = true := rfl
private theorem wuPresBs3 : regFilePreserved [.x29] wuSymBs3.res.st.regs = true := rfl
private theorem wuPresBsLo : regFilePreserved [.x5] wuSymBsLo.res.st.regs = true := rfl
private theorem wuPresBsHi : regFilePreserved [.x6] wuSymBsHi.res.st.regs = true := rfl
private theorem wuPresBsDone : regFilePreserved [] wuSymBsDone.res.st.regs = true := rfl
private theorem wuPresFront : regFilePreserved [.x7, .x11, .x12, .x28, .x29, .x31] wuSymFront.res.st.regs = true := rfl
private theorem wuPresFixBack : regFilePreserved [.x5, .x7, .x11, .x12, .x28, .x29, .x31] wuSymFixBack.res.st.regs = true := rfl
private theorem wuPresHaveSA0 : regFilePreserved [.x6, .x7, .x9, .x15, .x16, .x17, .x22, .x28, .x29, .x30, .x31] wuSymHaveSA0.res.st.regs = true := rfl
private theorem wuPresHaveSA1 : regFilePreserved [] wuSymHaveSA1.res.st.regs = true := rfl
private theorem wuPresHaveSA2 : regFilePreserved [] wuSymHaveSA2.res.st.regs = true := rfl
private theorem wuPresC1Pre : regFilePreserved [.x7, .x10, .x11, .x12] wuSymC1Pre.res.st.regs = true := rfl
private theorem wuPresC1Mid : regFilePreserved [.x5, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] wuSymC1Mid.res.st.regs = true := rfl
private theorem wuPresC1Post : regFilePreserved [.x10, .x11, .x12, .x13, .x17] wuSymC1Post.res.st.regs = true := rfl
private theorem wuPresC1End : regFilePreserved [.x10] wuSymC1End.res.st.regs = true := rfl
private theorem wuPresC0Pre : regFilePreserved [.x10, .x12] wuSymC0Pre.res.st.regs = true := rfl
private theorem wuPresC0Mid : regFilePreserved [.x5, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16] wuSymC0Mid.res.st.regs = true := rfl
private theorem wuPresC0Post : regFilePreserved [.x10, .x11, .x13] wuSymC0Post.res.st.regs = true := rfl
private theorem wuPresC0Sub : regFilePreserved [.x12] wuSymC0Sub.res.st.regs = true := rfl
private theorem wuPresC0End : regFilePreserved [.x10] wuSymC0End.res.st.regs = true := rfl
private theorem wuPresC00Pre : regFilePreserved [.x12] wuSymC00Pre.res.st.regs = true := rfl
private theorem wuPresC00End : regFilePreserved [.x10] wuSymC00End.res.st.regs = true := rfl
private theorem wuPresEpil : regFilePreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22] wuSymEpil.res.st.regs = true := rfl

private theorem wuMemNilHdr     : wuSymHdr.res.st.mem     = [] := rfl
private theorem wuMemNilG0      : wuSymG0.res.st.mem      = [] := rfl
private theorem wuMemNilG1      : wuSymG1.res.st.mem      = [] := rfl
private theorem wuMemNilSym0    : wuSymSym0.res.st.mem    = [] := rfl
private theorem wuMemNilSym1    : wuSymSym1.res.st.mem    = [] := rfl
private theorem wuMemNilSym2    : wuSymSym2.res.st.mem    = [] := rfl
private theorem wuMemNilMkBack  : wuSymMkBack.res.st.mem  = [] := rfl
private theorem wuMemNilBsInit  : wuSymBsInit.res.st.mem  = [] := rfl
private theorem wuMemNilBs0     : wuSymBs0.res.st.mem     = [] := rfl
private theorem wuMemNilBs1     : wuSymBs1.res.st.mem     = [] := rfl
private theorem wuMemNilBs2     : wuSymBs2.res.st.mem     = [] := rfl
private theorem wuMemNilBs3     : wuSymBs3.res.st.mem     = [] := rfl
private theorem wuMemNilBsLo    : wuSymBsLo.res.st.mem    = [] := rfl
private theorem wuMemNilBsHi    : wuSymBsHi.res.st.mem    = [] := rfl
private theorem wuMemNilBsDone  : wuSymBsDone.res.st.mem  = [] := rfl
private theorem wuMemNilFront   : wuSymFront.res.st.mem   = [] := rfl
private theorem wuMemNilFixBack : wuSymFixBack.res.st.mem = [] := rfl
private theorem wuMemNilHaveSA0 : wuSymHaveSA0.res.st.mem = [] := rfl
private theorem wuMemNilHaveSA1 : wuSymHaveSA1.res.st.mem = [] := rfl
private theorem wuMemNilHaveSA2 : wuSymHaveSA2.res.st.mem = [] := rfl
private theorem wuMemNilC1Pre   : wuSymC1Pre.res.st.mem   = [] := rfl
private theorem wuMemNilC1Mid   : wuSymC1Mid.res.st.mem   = [] := rfl
private theorem wuMemNilC1Post  : wuSymC1Post.res.st.mem  = [] := rfl
private theorem wuMemNilC1End   : wuSymC1End.res.st.mem   = [] := rfl
private theorem wuMemNilC0Pre   : wuSymC0Pre.res.st.mem   = [] := rfl
private theorem wuMemNilC0Mid   : wuSymC0Mid.res.st.mem   = [] := rfl
private theorem wuMemNilC0Post  : wuSymC0Post.res.st.mem  = [] := rfl
private theorem wuMemNilC0Sub   : wuSymC0Sub.res.st.mem   = [] := rfl
private theorem wuMemNilC0End   : wuSymC0End.res.st.mem   = [] := rfl
private theorem wuMemNilC00Pre  : wuSymC00Pre.res.st.mem  = [] := rfl
private theorem wuMemNilC00End  : wuSymC00End.res.st.mem  = [] := rfl
private theorem wuMemNilEpil    : wuSymEpil.res.st.mem    = [] := rfl

/-! ### Binary search loop (`words 53..67` -> `w68`) -/

private theorem wu_bs_loop {image : Image} {base : Word}
    (hsubBs0 : CodeAt image (base + BitVec.ofNat 64 (4 * 53)) wuBlkBs0)
    (hsubBs1 : CodeAt image (base + BitVec.ofNat 64 (4 * 54)) wuBlkBs1)
    (hsubBs2 : CodeAt image (base + BitVec.ofNat 64 (4 * 61)) wuBlkBs2)
    (hsubBs3 : CodeAt image (base + BitVec.ofNat 64 (4 * 62)) wuBlkBs3)
    (hsubLo  : CodeAt image (base + BitVec.ofNat 64 (4 * 64)) wuBlkBsLo)
    (hsubHi  : CodeAt image (base + BitVec.ofNat 64 (4 * 66)) wuBlkBsHi)
    (g target : Nat) (htgt128 : target < 2 ^ 128) :
    ∀ fuel lo hi (s : MachineState),
      lo ≤ hi → hi < wotsGrpNHalf g → hi - lo < 2 ^ fuel →
      mitmPref (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) (wotsGrpV g) lo ≤ target →
      target < mitmPref (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) (wotsGrpV g) (hi + 1) →
      WotsDpTableAt g s →
      s.pc = base + BitVec.ofNat 64 (4 * 53) →
      s.getReg .x5 = BitVec.ofNat 64 lo →
      s.getReg .x6 = BitVec.ofNat 64 hi →
      s.getReg .x11 = BitVec.ofNat 64 (target % 2 ^ 64) →
      s.getReg .x12 = BitVec.ofNat 64 (target / 2 ^ 64) →
      s.getReg .x30 = BitVec.ofNat 64 (wotsGrpPrefBase g) →
      ∃ st cy t t0,
        st ≤ 13 * fuel + 1 ∧ cy ≤ 13 * fuel + 1 ∧
        Steps image s st cy t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 68) ∧
        t0 < wotsGrpNHalf g ∧
        mitmPref (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) (wotsGrpV g) t0 ≤ target ∧
        target < mitmPref (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) (wotsGrpV g) (t0 + 1) ∧
        t.getReg .x5 = BitVec.ofNat 64 t0 ∧
        RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  set w := wotsGrpW g
  set b := wotsGrpB g
  set H := wotsGrpH g
  set V := wotsGrpV g
  set nHalf := wotsGrpNHalf g
  set prefBase := wotsGrpPrefBase g
  have hgeom : nHalf ≤ 265 ∧ nHalf ≤ V + 1 ∧ prefBase % 8 = 0 ∧ prefBase + 16 * nHalf + 16 ≤ 0x60000 := by
    by_cases hg : g = 0 <;> simp [nHalf, V, prefBase, wotsGrpNHalf, wotsGrpV, wotsGrpPrefBase, hg]
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi s hle hhi hdiff hlo_le hhi_gt hdp hpc hx5 hx6 hx11 hx12 hx30
    have heq : lo = hi := by omega
    subst heq
    have hge_true : (!BitVec.slt (BitVec.ofNat 64 lo) (BitVec.ofNat 64 lo)) = true := by
      rw [BitVec.slt_eq_decide]; simp
    have hst0 := symRun_reloc wuSymBs0 wuIndepBs0 hsubBs0 s hpc trivial
    set s1 := wuSymBs0.res.st.toState s (wuSymBs0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 53) - 0x1000#64))
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 68) := by
      simp only [s1, SymState.toState_pc, wuSymBs0.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hge_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 53)) 60#64
    have hs1_reg : RegsPreserved [] s s1 := SymState.regsPreserved wuPresBs0 s _
    refine ⟨1, 1, s1, lo, by omega, by omega, Steps.of_eq hst0 rfl rfl, hs1_pc, hhi, hlo_le, hhi_gt,
      (hs1_reg .x5 (by decide)).trans hx5, fun r _ => hs1_reg r (by simp), SymState.memEq_of_nil wuMemNilBs0 s _⟩
  | succ fuel ih =>
    intro lo hi s hle hhi hdiff hlo_le hhi_gt hdp hpc hx5 hx6 hx11 hx12 hx30
    by_cases heq : lo = hi
    · subst heq
      have hge_true : (!BitVec.slt (BitVec.ofNat 64 lo) (BitVec.ofNat 64 lo)) = true := by
        rw [BitVec.slt_eq_decide]; simp
      have hst0 := symRun_reloc wuSymBs0 wuIndepBs0 hsubBs0 s hpc trivial
      set s1 := wuSymBs0.res.st.toState s (wuSymBs0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 53) - 0x1000#64))
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 68) := by
        simp only [s1, SymState.toState_pc, wuSymBs0.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hge_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 53)) 60#64
      have hs1_reg : RegsPreserved [] s s1 := SymState.regsPreserved wuPresBs0 s _
      refine ⟨1, 1, s1, lo, by omega, by omega, Steps.of_eq hst0 rfl rfl, hs1_pc, hhi, hlo_le, hhi_gt,
        (hs1_reg .x5 (by decide)).trans hx5, fun r _ => hs1_reg r (by simp), SymState.memEq_of_nil wuMemNilBs0 s _⟩
    · have hlt : lo < hi := by omega
      have hge_false : (!BitVec.slt (BitVec.ofNat 64 lo) (BitVec.ofNat 64 hi)) = false := by
        have hlt_s : BitVec.slt (BitVec.ofNat 64 lo) (BitVec.ofNat 64 hi) = true := by
          rw [BitVec.slt_eq_decide]
          have h1 : (BitVec.ofNat 64 lo).toInt = (lo : Int) := by
            rw [BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega), if_pos (by omega)]
          have h2 : (BitVec.ofNat 64 hi).toInt = (hi : Int) := by
            rw [BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega), if_pos (by omega)]
          rw [h1, h2]; simp [hlt]
        simp [hlt_s]
      -- Word 53: bge not taken -> s1 at word 54
      have hst0 := symRun_reloc wuSymBs0 wuIndepBs0 hsubBs0 s hpc trivial
      set s1 := wuSymBs0.res.st.toState s (wuSymBs0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 53) - 0x1000#64))
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 54) := by
        simp only [s1, SymState.toState_pc, wuSymBs0.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hge_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 53)) 4#64
      have hs1_reg : RegsPreserved [] s s1 := SymState.regsPreserved wuPresBs0 s _
      have hs1_mem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wuMemNilBs0 s _
      -- Words 54..60: mid = (lo + hi + 1) / 2, load pref[mid].hi, bltu a2, t4
      set mid := (lo + hi + 1) / 2
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid ≤ hi := by omega
      have hmid_bv : ((BitVec.ofNat 64 lo + BitVec.ofNat 64 hi) + 1#64) >>> ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 mid := by
        rw [show (1#64 : Word).toNat % 64 = 1 by decide,
            show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
            Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have hmid16 : BitVec.ofNat 64 mid <<< ((4#64 : Word).toNat % 64) = BitVec.ofNat 64 (16 * mid) := by
        rw [show (4#64 : Word).toNat % 64 = 4 by decide]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
            Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
      have haddr_lo : BitVec.ofNat 64 prefBase + BitVec.ofNat 64 (16 * mid) = BitVec.ofNat 64 (prefBase + 16 * mid) := by
        rw [← BitVec.ofNat_add]
      have haddr_hi : BitVec.ofNat 64 (prefBase + 16 * mid) + 8#64 = BitVec.ofNat 64 (prefBase + 16 * mid + 8) := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      set pMid := mitmPref w b H V mid
      have hpMid128 : pMid < 2 ^ 128 := grp_mitmPref_lt_2_128 g mid (by omega)
      have hmem_lo : s1.getMem (BitVec.ofNat 64 (prefBase + 16 * mid)) = BitVec.ofNat 64 (pMid % 2 ^ 64) := by
        rw [hs1_mem]; exact (hdp.2.2 mid (by omega)).1
      have hmem_hi : s1.getMem (BitVec.ofNat 64 (prefBase + 16 * mid + 8)) = BitVec.ofNat 64 (pMid / 2 ^ 64) := by
        rw [hs1_mem]; exact (hdp.2.2 mid (by omega)).2
      have hobl1 : wuSymBs1.res.obligs s1 := by
        simp only [Result.obligs, wuSymBs1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          (hs1_reg .x5 (by decide)).trans hx5, (hs1_reg .x6 (by decide)).trans hx6,
          (hs1_reg .x30 (by decide)).trans hx30, hmid_bv, hmid16, haddr_lo, haddr_hi, and_true, true_and]
        exact accessValid_wbdAddr _ (by omega) (by omega)
      have hst1 := symRun_reloc wuSymBs1 wuIndepBs1 hsubBs1 s1 hs1_pc hobl1
      set s2 := wuSymBs1.res.st.toState s1 (wuSymBs1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 54) - 0x1000#64))
      have hs2_reg : RegsPreserved [.x7, .x28, .x29] s s2 :=
        hs1_reg.trans (SymState.regsPreserved wuPresBs1 s1 _) (by decide) (fun _ h => h)
      have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil wuMemNilBs1 s1 _ a).trans (hs1_mem a)
      have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 mid := by
        simp only [s2, SymState.toState_getReg, wuSymBs1.res, RegFile.get, E.eval, BinOp.eval,
          (hs1_reg .x5 (by decide)).trans hx5, (hs1_reg .x6 (by decide)).trans hx6, hmid_bv]
      have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 (prefBase + 16 * mid) := by
        simp only [s2, SymState.toState_getReg, wuSymBs1.res, RegFile.get, E.eval, BinOp.eval,
          (hs1_reg .x5 (by decide)).trans hx5, (hs1_reg .x6 (by decide)).trans hx6,
          (hs1_reg .x30 (by decide)).trans hx30, hmid_bv, hmid16, haddr_lo]
      have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 (pMid / 2 ^ 64) := by
        simp only [s2, SymState.toState_getReg, wuSymBs1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          (hs1_reg .x5 (by decide)).trans hx5, (hs1_reg .x6 (by decide)).trans hx6,
          (hs1_reg .x30 (by decide)).trans hx30, hmid_bv, hmid16, haddr_lo, haddr_hi, hmem_hi]
      -- Helper to finish the two branches: goHi (s_go at w66) vs goLo (s_go at w64)
      have finish_hi : ∀ (stM cyM : Nat) (sM : MachineState),
          stM ≤ 11 → cyM ≤ 11 →
          Steps image s stM cyM sM →
          sM.pc = base + BitVec.ofNat 64 (4 * 66) →
          sM.getReg .x7 = BitVec.ofNat 64 mid →
          RegsPreserved [.x7, .x28, .x29] s sM →
          (∀ a, sM.getMem a = s.getMem a) →
          target < pMid →
          ∃ st cy t t0,
            st ≤ 13 * (fuel + 1) + 1 ∧ cy ≤ 13 * (fuel + 1) + 1 ∧
            Steps image s st cy t ∧ t.pc = base + BitVec.ofNat 64 (4 * 68) ∧
            t0 < nHalf ∧ mitmPref w b H V t0 ≤ target ∧ target < mitmPref w b H V (t0 + 1) ∧
            t.getReg .x5 = BitVec.ofNat 64 t0 ∧ RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
            (∀ a, t.getMem a = s.getMem a) := by
        intro stM cyM sM hstM_le hcyM_le hstM hsM_pc hsM_x7 hsM_reg hsM_mem htgt_lt
        have hstHi := symRun_reloc wuSymBsHi wuIndepBsHi hsubHi sM hsM_pc trivial
        set sN := wuSymBsHi.res.st.toState sM (wuSymBsHi.res.pc.eval sM + (base + BitVec.ofNat 64 (4 * 66) - 0x1000#64))
        have hsN_pc : sN.pc = base + BitVec.ofNat 64 (4 * 53) := by
          simp only [sN, SymState.toState_pc, wuSymBsHi.res, E.eval, BinOp.eval, CmpOp.eval]
          have h1 : (0x0fcc#64 : Word) = 0x1000#64 + (-52#64) := by decide
          rw [h1]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 66)) (-52#64)
        have hsN_reg' : RegsPreserved [.x6] sM sN := SymState.regsPreserved wuPresBsHi sM _
        have hsN_reg : RegsPreserved [.x6, .x7, .x28, .x29] s sN := hsM_reg.trans hsN_reg' (by decide) (by decide)
        have hsN_mem : ∀ a, sN.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil wuMemNilBsHi sM _ a).trans (hsM_mem a)
        have hsN_x6 : sN.getReg .x6 = BitVec.ofNat 64 (mid - 1) := by
          simp only [sN, SymState.toState_getReg, wuSymBsHi.res, RegFile.get, E.eval, BinOp.eval, hsM_x7]
          rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg, bv_ofNat_sub_nat (by omega)]
        have hdpN : WotsDpTableAt g sN := hdp.of_getMem_eq (fun a _ _ => hsN_mem a)
        obtain ⟨stR, cyR, t, t0, hstR_le, hcyR_le, hstR, htpc, ht0_lt, ht0_lo, ht0_hi, ht_x5, ht_reg, ht_mem⟩ :=
          ih lo (mid - 1) sN (by omega) (by omega) (by omega) hlo_le (by rwa [Nat.sub_add_cancel (by omega)])
            hdpN hsN_pc ((hsN_reg .x5 (by decide)).trans hx5) hsN_x6
            ((hsN_reg .x11 (by decide)).trans hx11) ((hsN_reg .x12 (by decide)).trans hx12)
            ((hsN_reg .x30 (by decide)).trans hx30)
        refine ⟨stM + 2 + stR, cyM + 2 + cyR, t, t0, by omega, by omega,
          (hstM.trans (Steps.of_eq hstHi rfl rfl)).trans hstR, htpc, ht0_lt, ht0_lo, ht0_hi, ht_x5,
          hsN_reg.trans ht_reg (by decide) (fun _ h => h), fun a => (ht_mem a).trans (hsN_mem a)⟩
      have finish_lo : ∀ (stM cyM : Nat) (sM : MachineState),
          stM ≤ 11 → cyM ≤ 11 →
          Steps image s stM cyM sM →
          sM.pc = base + BitVec.ofNat 64 (4 * 64) →
          sM.getReg .x7 = BitVec.ofNat 64 mid →
          RegsPreserved [.x7, .x28, .x29] s sM →
          (∀ a, sM.getMem a = s.getMem a) →
          pMid ≤ target →
          ∃ st cy t t0,
            st ≤ 13 * (fuel + 1) + 1 ∧ cy ≤ 13 * (fuel + 1) + 1 ∧
            Steps image s st cy t ∧ t.pc = base + BitVec.ofNat 64 (4 * 68) ∧
            t0 < nHalf ∧ mitmPref w b H V t0 ≤ target ∧ target < mitmPref w b H V (t0 + 1) ∧
            t.getReg .x5 = BitVec.ofNat 64 t0 ∧ RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
            (∀ a, t.getMem a = s.getMem a) := by
        intro stM cyM sM hstM_le hcyM_le hstM hsM_pc hsM_x7 hsM_reg hsM_mem htgt_ge
        have hstLo := symRun_reloc wuSymBsLo wuIndepBsLo hsubLo sM hsM_pc trivial
        set sN := wuSymBsLo.res.st.toState sM (wuSymBsLo.res.pc.eval sM + (base + BitVec.ofNat 64 (4 * 64) - 0x1000#64))
        have hsN_pc : sN.pc = base + BitVec.ofNat 64 (4 * 53) := by
          simp only [sN, SymState.toState_pc, wuSymBsLo.res, E.eval, BinOp.eval, CmpOp.eval]
          have h1 : (0x0fd4#64 : Word) = 0x1000#64 + (-44#64) := by decide
          rw [h1]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 64)) (-44#64)
        have hsN_reg' : RegsPreserved [.x5] sM sN := SymState.regsPreserved wuPresBsLo sM _
        have hsN_reg : RegsPreserved [.x5, .x7, .x28, .x29] s sN := hsM_reg.trans hsN_reg' (by decide) (by decide)
        have hsN_mem : ∀ a, sN.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil wuMemNilBsLo sM _ a).trans (hsM_mem a)
        have hsN_x5 : sN.getReg .x5 = BitVec.ofNat 64 mid := by
          simp only [sN, SymState.toState_getReg, wuSymBsLo.res, RegFile.get, E.eval, BinOp.eval, hsM_x7, BitVec.add_zero]
        have hdpN : WotsDpTableAt g sN := hdp.of_getMem_eq (fun a _ _ => hsN_mem a)
        obtain ⟨stR, cyR, t, t0, hstR_le, hcyR_le, hstR, htpc, ht0_lt, ht0_lo, ht0_hi, ht_x5, ht_reg, ht_mem⟩ :=
          ih mid hi sN (by omega) hhi (by omega) htgt_ge hhi_gt
            hdpN hsN_pc hsN_x5 ((hsN_reg .x6 (by decide)).trans hx6)
            ((hsN_reg .x11 (by decide)).trans hx11) ((hsN_reg .x12 (by decide)).trans hx12)
            ((hsN_reg .x30 (by decide)).trans hx30)
        refine ⟨stM + 2 + stR, cyM + 2 + cyR, t, t0, by omega, by omega,
          (hstM.trans (Steps.of_eq hstLo rfl rfl)).trans hstR, htpc, ht0_lt, ht0_lo, ht0_hi, ht_x5,
          hsN_reg.trans ht_reg (by decide) (fun _ h => h), fun a => (ht_mem a).trans (hsN_mem a)⟩
      -- Case split on target / 2^64 vs pMid / 2^64
      have hult_hi : BitVec.ult (BitVec.ofNat 64 (target / 2 ^ 64)) (BitVec.ofNat 64 (pMid / 2 ^ 64)) =
          decide (target / 2 ^ 64 < pMid / 2 ^ 64) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hhi_lt : target / 2 ^ 64 < pMid / 2 ^ 64
      · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 66) := by
          simp only [s2, SymState.toState_pc, wuSymBs1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
            (hs1_reg .x5 (by decide)).trans hx5, (hs1_reg .x6 (by decide)).trans hx6,
            (hs1_reg .x12 (by decide)).trans hx12, (hs1_reg .x30 (by decide)).trans hx30,
            hmid_bv, hmid16, haddr_lo, haddr_hi, hmem_hi, hult_hi, hhi_lt, decide_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 54)) 48#64
        exact finish_hi 8 8 s2 (by omega) (by omega) ((Steps.of_eq hst0 rfl rfl).trans (Steps.of_eq hst1 rfl rfl))
          hs2_pc hs2_x7 hs2_reg hs2_mem (by omega)
      · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 61) := by
          simp only [s2, SymState.toState_pc, wuSymBs1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
            (hs1_reg .x5 (by decide)).trans hx5, (hs1_reg .x6 (by decide)).trans hx6,
            (hs1_reg .x12 (by decide)).trans hx12, (hs1_reg .x30 (by decide)).trans hx30,
            hmid_bv, hmid16, haddr_lo, haddr_hi, hmem_hi, hult_hi, hhi_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 54)) 28#64
        -- Word 61: bne a2, t4, +12 (-> w64)
        have hst2 := symRun_reloc wuSymBs2 wuIndepBs2 hsubBs2 s2 hs2_pc trivial
        set s3 := wuSymBs2.res.st.toState s2 (wuSymBs2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 61) - 0x1000#64))
        have hs3_reg : RegsPreserved [.x7, .x28, .x29] s s3 :=
          hs2_reg.trans (SymState.regsPreserved wuPresBs2 s2 _) (fun _ h => h) (by decide)
        have hs3_mem : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil wuMemNilBs2 s2 _ a).trans (hs2_mem a)
        have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 mid :=
          (SymState.regsPreserved wuPresBs2 s2 _ .x7 (by decide)).trans hs2_x7
        by_cases hhi_eq : target / 2 ^ 64 = pMid / 2 ^ 64
        · have hne_false : (BitVec.ofNat 64 (target / 2 ^ 64) != BitVec.ofNat 64 (pMid / 2 ^ 64)) = false := by
            rw [hhi_eq]; simp
          have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 62) := by
            simp only [s3, SymState.toState_pc, wuSymBs2.res, E.eval, BinOp.eval, CmpOp.eval,
              (hs2_reg .x12 (by decide)).trans hx12, hs2_x29, hne_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 61)) 4#64
          -- Words 62..63: ld t4, 0(t3); bltu a1, t4, +12 (-> w66)
          have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (prefBase + 16 * mid) :=
            (SymState.regsPreserved wuPresBs2 s2 _ .x28 (by decide)).trans hs2_x28
          have hmem_lo3 : s3.getMem (BitVec.ofNat 64 (prefBase + 16 * mid)) = BitVec.ofNat 64 (pMid % 2 ^ 64) := by
            rw [hs3_mem]; exact (hdp.2.2 mid (by omega)).1
          have hobl3 : wuSymBs3.res.obligs s3 := by
            simp only [Result.obligs, wuSymBs3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hs3_x28, BitVec.add_zero, and_true, true_and]
            exact accessValid_wbdAddr _ (by omega) (by omega)
          have hst3 := symRun_reloc wuSymBs3 wuIndepBs3 hsubBs3 s3 hs3_pc hobl3
          set s4 := wuSymBs3.res.st.toState s3 (wuSymBs3.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 62) - 0x1000#64))
          have hs4_reg : RegsPreserved [.x7, .x28, .x29] s s4 :=
            hs3_reg.trans (SymState.regsPreserved wuPresBs3 s3 _) (fun _ h => h) (by decide)
          have hs4_mem : ∀ a, s4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil wuMemNilBs3 s3 _ a).trans (hs3_mem a)
          have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 mid :=
            (SymState.regsPreserved wuPresBs3 s3 _ .x7 (by decide)).trans hs3_x7
          have hult_lo : BitVec.ult (BitVec.ofNat 64 (target % 2 ^ 64)) (BitVec.ofNat 64 (pMid % 2 ^ 64)) =
              decide (target % 2 ^ 64 < pMid % 2 ^ 64) := by
            rw [bv_ult_eq, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
          by_cases hlo_lt : target % 2 ^ 64 < pMid % 2 ^ 64
          · have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 66) := by
              simp only [s4, SymState.toState_pc, wuSymBs3.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
                (hs3_reg .x11 (by decide)).trans hx11, hs3_x28, BitVec.add_zero, hmem_lo3, hult_lo, hlo_lt, decide_true, ↓reduceIte]
              exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 62)) 16#64
            exact finish_hi 11 11 s4 (by omega) (by omega)
              ((((Steps.of_eq hst0 rfl rfl).trans (Steps.of_eq hst1 rfl rfl)).trans (Steps.of_eq hst2 rfl rfl)).trans (Steps.of_eq hst3 rfl rfl))
              hs4_pc hs4_x7 hs4_reg hs4_mem (by omega)
          · have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 64) := by
              simp only [s4, SymState.toState_pc, wuSymBs3.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
                (hs3_reg .x11 (by decide)).trans hx11, hs3_x28, BitVec.add_zero, hmem_lo3, hult_lo, hlo_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 62)) 8#64
            exact finish_lo 11 11 s4 (by omega) (by omega)
              ((((Steps.of_eq hst0 rfl rfl).trans (Steps.of_eq hst1 rfl rfl)).trans (Steps.of_eq hst2 rfl rfl)).trans (Steps.of_eq hst3 rfl rfl))
              hs4_pc hs4_x7 hs4_reg hs4_mem (by omega)
        · have hne_true : (BitVec.ofNat 64 (target / 2 ^ 64) != BitVec.ofNat 64 (pMid / 2 ^ 64)) = true := by
            have hne_bv : BitVec.ofNat 64 (target / 2 ^ 64) ≠ BitVec.ofNat 64 (pMid / 2 ^ 64) := by
              intro h; have := congrArg BitVec.toNat h
              rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hhi_eq this
            simp only [bne_iff_ne]; exact hne_bv
          have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 64) := by
            simp only [s3, SymState.toState_pc, wuSymBs2.res, E.eval, BinOp.eval, CmpOp.eval,
              (hs2_reg .x12 (by decide)).trans hx12, hs2_x29, hne_true, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 61)) 12#64
          exact finish_lo 9 9 s3 (by omega) (by omega)
            (((Steps.of_eq hst0 rfl rfl).trans (Steps.of_eq hst1 rfl rfl)).trans (Steps.of_eq hst2 rfl rfl))
            hs3_pc hs3_x7 hs3_reg hs3_mem (by omega)

/-! ### `wots_unrank` epilogue helper (`words 168..177`) -/

private theorem wu_epilogue {image : Image} {base : Word}
    (hcode : CodeAt image base wotsUnrankCode)
    (hsubEpil : CodeAt image (base + BitVec.ofNat 64 (4 * 168)) wuBlkEpil)
    (hretCode : wotsUnrankCode[177]? = some 0x00008067#32)
    (sp : Word) (hsp : SpWotsUnrankOk sp)
    (s0 sE : MachineState)
    (hsp0 : s0.getReg .x2 = sp)
    (hpc : sE.pc = base + BitVec.ofNat 64 (4 * 168))
    (hspE : sE.getReg .x2 = sp + 0xffffffffffffffc0#64)
    (hsaved :
      sE.getMem (sp - 64#64) = s0.getReg .x1 ∧
      sE.getMem (sp - 56#64) = s0.getReg .x8 ∧
      sE.getMem (sp - 48#64) = s0.getReg .x9 ∧
      sE.getMem (sp - 40#64) = s0.getReg .x18 ∧
      sE.getMem (sp - 32#64) = s0.getReg .x19 ∧
      sE.getMem (sp - 24#64) = s0.getReg .x20 ∧
      sE.getMem (sp - 16#64) = s0.getReg .x21 ∧
      sE.getMem (sp - 8#64)  = s0.getReg .x22)
    (hreg_mid : RegsPreserved (wotsUnrankClob ++ [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22]) s0 sE) :
    ∃ t,
      Steps image sE 10 10 t ∧
      t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = sE.getReg .x10 ∧
      RegsPreserved wotsUnrankClob s0 t ∧
      (∀ a, t.getMem a = sE.getMem a) := by
  have hsp_valid : ∀ k ≤ 64, k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk hk8
    apply accessValid_of_nat _ 8
    · rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]
      have h1 := hsp.1; have h2 := hsp.2.1; unfold SEL_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]
      have h1 := hsp.1; have h3 := hsp.2.2; omega
  have hsp_slot : ∀ off ≤ 56, off % 8 = 0 →
      (sp + 0xffffffffffffffc0#64) + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 (64 - off) := by
    intro off hoff _
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    apply congrArg (sp + ·)
    apply BitVec.eq_of_toNat_eq
    have h64 : (0xffffffffffffffc0#64 : Word).toNat = 2 ^ 64 - 64 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_neg, h64, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hne : 64 - off ≠ 0 := by omega
    simp [hne]; omega
  have hsp64 : sp + 0xffffffffffffffc0#64 = sp - 64#64 := by
    have h := hsp_slot 0 (by omega) (by omega)
    simpa [BitVec.add_zero] using h
  have hobl : wuSymEpil.res.obligs sE := by
    simp only [Result.obligs, wuSymEpil.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hspE, BitVec.add_zero, and_true, true_and]
    rw [hsp_slot 56 (by omega) (by omega), hsp_slot 48 (by omega) (by omega),
        hsp_slot 40 (by omega) (by omega), hsp_slot 32 (by omega) (by omega),
        hsp_slot 24 (by omega) (by omega), hsp_slot 16 (by omega) (by omega),
        hsp_slot 8 (by omega) (by omega), hsp64]
    exact ⟨hsp_valid 8 (by omega) (by omega), hsp_valid 16 (by omega) (by omega),
           hsp_valid 24 (by omega) (by omega), hsp_valid 32 (by omega) (by omega),
           hsp_valid 40 (by omega) (by omega), hsp_valid 48 (by omega) (by omega),
           hsp_valid 56 (by omega) (by omega), hsp_valid 64 (by omega) (by omega)⟩
  have hstE := symRun_reloc wuSymEpil wuIndepEpil hsubEpil sE hpc hobl
  set s1 := wuSymEpil.res.st.toState sE (wuSymEpil.res.pc.eval sE + (base + BitVec.ofNat 64 (4 * 168) - 0x1000#64))
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 177) := by
    simp only [s1, SymState.toState_pc, wuSymEpil.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 168)) 36#64
  have hs1_reg' : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22] sE s1 :=
    SymState.regsPreserved wuPresEpil sE _
  have hs1_mem : ∀ a, s1.getMem a = sE.getMem a := SymState.memEq_of_nil wuMemNilEpil sE _
  have hs1_ra : s1.getReg .x1 = s0.getReg .x1 := by
    simp only [s1, SymState.toState_getReg, wuSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hspE, BitVec.add_zero, hsp64]; exact hsaved.1
  have hsp_add : (sp + 0xffffffffffffffc0#64) + 64#64 = sp := by
    rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 : Word) + 64#64 = 0#64 by decide, BitVec.add_zero]
  have hstRet := Steps.of_ret hcode 177 hretCode s1 hs1_pc
  set t := s1.setPC (s1.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq ((Steps.of_eq hstE rfl rfl).trans hstRet) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hs1_ra],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; exact hs1_reg' .x10 (by decide),
    ?_, fun a => by dsimp only [t]; rw [MachineState.getMem_setPC]; exact hs1_mem a⟩
  intro r hr
  dsimp only [t]; rw [MachineState.getReg_setPC]
  by_cases h1 : r = .x1; · subst h1; exact hs1_ra
  by_cases h2 : r = .x2; · subst h2; simp only [s1, SymState.toState_getReg, wuSymEpil.res, RegFile.get, E.eval, BinOp.eval, hspE, hsp_add, hsp0]
  by_cases h8 : r = .x8; · subst h8; simp only [s1, SymState.toState_getReg, wuSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hspE, hsp_slot 8 (by omega) (by omega)]; exact hsaved.2.1
  by_cases h9 : r = .x9; · subst h9; simp only [s1, SymState.toState_getReg, wuSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hspE, hsp_slot 16 (by omega) (by omega)]; exact hsaved.2.2.1
  by_cases h18 : r = .x18; · subst h18; simp only [s1, SymState.toState_getReg, wuSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hspE, hsp_slot 24 (by omega) (by omega)]; exact hsaved.2.2.2.1
  by_cases h19 : r = .x19; · subst h19; simp only [s1, SymState.toState_getReg, wuSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hspE, hsp_slot 32 (by omega) (by omega)]; exact hsaved.2.2.2.2.1
  by_cases h20 : r = .x20; · subst h20; simp only [s1, SymState.toState_getReg, wuSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hspE, hsp_slot 40 (by omega) (by omega)]; exact hsaved.2.2.2.2.2.1
  by_cases h21 : r = .x21; · subst h21; simp only [s1, SymState.toState_getReg, wuSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hspE, hsp_slot 48 (by omega) (by omega)]; exact hsaved.2.2.2.2.2.2.1
  by_cases h22 : r = .x22; · subst h22; simp only [s1, SymState.toState_getReg, wuSymEpil.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hspE, hsp_slot 56 (by omega) (by omega)]; exact hsaved.2.2.2.2.2.2.2
  have hr' : r ∉ ([.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22] : List Reg) := by
    simp [h1, h2, h8, h9, h18, h19, h20, h21, h22]
  have hr_mid : r ∉ (wotsUnrankClob ++ [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22]) := by
    simp [List.mem_append, hr, hr']
  exact (hs1_reg' r hr').trans (hreg_mid r hr_mid)

/-! ### `wots_unrank` helper lemmas: `sub128_ofNat_eq`, aligned return PC, `step1Idx`, and branches -/

private theorem sub128_ofNat_eq {a b : Nat} (ha : a < 2 ^ 128) (hge : b ≤ a) :
    let a0 := BitVec.ofNat 64 (a % 2 ^ 64)
    let a1 := BitVec.ofNat 64 (a / 2 ^ 64)
    let b0 := BitVec.ofNat 64 (b % 2 ^ 64)
    let b1 := BitVec.ofNat 64 (b / 2 ^ 64)
    a0 - b0 = BitVec.ofNat 64 ((a - b) % 2 ^ 64) ∧
    a1 - b1 - (if BitVec.ult a0 b0 then 1#64 else 0#64) = BitVec.ofNat 64 ((a - b) / 2 ^ 64) := by
  have hb : b < 2 ^ 128 := lt_of_le_of_lt hge ha
  have h := sub128_eq (a0 := BitVec.ofNat 64 (a % 2 ^ 64)) (a1 := BitVec.ofNat 64 (a / 2 ^ 64))
    (b0 := BitVec.ofNat 64 (b % 2 ^ 64)) (b1 := BitVec.ofNat 64 (b / 2 ^ 64)) (by
      rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), bv_ofNat_toNat_of_lt (by omega),
          bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), bv_ofNat_toNat_of_lt (by omega)]; omega)
  dsimp only at h
  rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), bv_ofNat_toNat_of_lt (by omega)] at h
  have heq : (BitVec.ofNat 64 (a % 2 ^ 64) - BitVec.ofNat 64 (b % 2 ^ 64)).toNat +
      (BitVec.ofNat 64 (a / 2 ^ 64) - BitVec.ofNat 64 (b / 2 ^ 64) -
        (if BitVec.ult (BitVec.ofNat 64 (a % 2 ^ 64)) (BitVec.ofNat 64 (b % 2 ^ 64)) then 1#64 else 0#64)).toNat * 2 ^ 64 = a - b := by
    omega
  have hlo_lt := (BitVec.ofNat 64 (a % 2 ^ 64) - BitVec.ofNat 64 (b % 2 ^ 64)).isLt
  have hhi_lt := (BitVec.ofNat 64 (a / 2 ^ 64) - BitVec.ofNat 64 (b / 2 ^ 64) -
        (if BitVec.ult (BitVec.ofNat 64 (a % 2 ^ 64)) (BitVec.ofNat 64 (b % 2 ^ 64)) then 1#64 else 0#64)).isLt
  exact ⟨BitVec.eq_of_toNat_eq (by rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]; omega),
         BitVec.eq_of_toNat_eq (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩

private theorem bv_pc_align_even {base : Word} (h4 : base.toNat % 4 = 0) (k : Nat) (hk : 4 * k < 2 ^ 64) :
    (base + BitVec.ofNat 64 (4 * k)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero, Nat.one_mod, show (0 : Nat) < 64 by decide, decide_true,
      Bool.true_and, Bool.not_true, Bool.and_false]
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero,
      BitVec.toNat_add, bv_ofNat_toNat_of_lt hk]
    have h2 : (base.toNat + 4 * k) % 2 ^ 64 % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]; omega
    simp [h2]; omega
  | succ i' =>
    have h1 : (1 : Nat).testBit (i' + 1) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (by decide : 1 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le i'))))
    simp [hi, h1]

private theorem htVf_listToWotsDigits {u : List Nat} {i : Nat}
    (hi : i < 24) (hbound : u.getD i 0 < 80) :
    htVf (Carry1.listToWotsDigits u) i = u.getD i 0 := by
  unfold htVf Carry1.listToWotsDigits
  simp only [hi, ↓reduceDIte]
  rw [dif_pos hbound]

private theorem list_append_getD {uA uB : List Nat} {H i : Nat} (hA : uA.length = H) :
    (uA ++ uB).getD i 0 = if i < H then uA.getD i 0 else uB.getD (i - H) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hlt : i < H
  · rw [if_pos hlt, List.getElem?_append_left (by omega)]
  · rw [if_neg hlt, List.getElem?_append_right (by omega), hA]

private theorem step1Idx_of_left_b {l : Nat} (hl : l < 4) {uA uB : List Nat} {pA : Nat}
    (hA_len : uA.length = wotsGrpH (wotsGrpOfLayer l))
    (hA_lt : ∀ i < wotsGrpH (wotsGrpOfLayer l), uA.getD i 0 < wotsGrpW (wotsGrpOfLayer l))
    (hpA_lt : pA < wotsGrpH (wotsGrpOfLayer l))
    (hpA_eq : uA.getD pA 0 = wotsGrpB (wotsGrpOfLayer l))
    (hpA_ne : ∀ i < wotsGrpH (wotsGrpOfLayer l), i ≠ pA → uA.getD i 0 ≠ wotsGrpB (wotsGrpOfLayer l)) :
    step1Idx l (Carry1.listToWotsDigits (uA ++ uB)) = pA := by
  have hp := wotsLayerParams l hl
  set g := wotsGrpOfLayer l
  set H := wotsGrpH g
  set w := wotsGrpW g
  set b := wotsGrpB g
  have hH_le : 2 * H ≤ 24 := by by_cases hg : g = 0 <;> simp [H, wotsGrpH, hg]
  have hw_lt : w < 80 := by by_cases hg : g = 0 <;> simp [w, wotsGrpW, hg]
  unfold step1Idx
  rw [hp.2.2.2.2.1, hp.2.1]
  have hfind : (List.range (2 * H)).find? (fun ci => htVf (Carry1.listToWotsDigits (uA ++ uB)) ci == b) = some pA := by
    apply list_range_find_eq_some (2 * H) pA _ (by omega)
    · intro i hi
      have hgd : (uA ++ uB).getD i 0 = uA.getD i 0 := by rw [list_append_getD hA_len, if_pos (by omega)]
      rw [htVf_listToWotsDigits (by omega) (by rw [hgd]; have := hA_lt i (by omega); omega), hgd]
      simp only [beq_eq_false_iff_ne, ne_eq]; exact hpA_ne i (by omega) (by omega)
    · have hgd : (uA ++ uB).getD pA 0 = uA.getD pA 0 := by rw [list_append_getD hA_len, if_pos hpA_lt]
      rw [htVf_listToWotsDigits (by omega) (by rw [hgd]; have := hA_lt pA hpA_lt; omega), hgd, hpA_eq]
      simp
  rw [hfind]; rfl

private theorem step1Idx_of_right_b {l : Nat} (hl : l < 4) {uA uB : List Nat} {pB : Nat}
    (hA_len : uA.length = wotsGrpH (wotsGrpOfLayer l))
    (hA_lt : ∀ i < wotsGrpH (wotsGrpOfLayer l), uA.getD i 0 < wotsGrpW (wotsGrpOfLayer l))
    (hA_ne : ∀ i < wotsGrpH (wotsGrpOfLayer l), uA.getD i 0 ≠ wotsGrpB (wotsGrpOfLayer l))
    (hB_lt : ∀ i < wotsGrpH (wotsGrpOfLayer l), uB.getD i 0 < wotsGrpW (wotsGrpOfLayer l))
    (hpB_lt : pB < wotsGrpH (wotsGrpOfLayer l))
    (hpB_eq : uB.getD pB 0 = wotsGrpB (wotsGrpOfLayer l))
    (hpB_ne : ∀ i < wotsGrpH (wotsGrpOfLayer l), i ≠ pB → uB.getD i 0 ≠ wotsGrpB (wotsGrpOfLayer l)) :
    step1Idx l (Carry1.listToWotsDigits (uA ++ uB)) = wotsGrpH (wotsGrpOfLayer l) + pB := by
  have hp := wotsLayerParams l hl
  set g := wotsGrpOfLayer l
  set H := wotsGrpH g
  set w := wotsGrpW g
  set b := wotsGrpB g
  have hH_le : 2 * H ≤ 24 := by by_cases hg : g = 0 <;> simp [H, wotsGrpH, hg]
  have hw_lt : w < 80 := by by_cases hg : g = 0 <;> simp [w, wotsGrpW, hg]
  unfold step1Idx
  rw [hp.2.2.2.2.1, hp.2.1]
  have hfind : (List.range (2 * H)).find? (fun ci => htVf (Carry1.listToWotsDigits (uA ++ uB)) ci == b) = some (H + pB) := by
    apply list_range_find_eq_some (2 * H) (H + pB) _ (by omega)
    · intro i hi
      by_cases hlt : i < H
      · have hgd : (uA ++ uB).getD i 0 = uA.getD i 0 := by rw [list_append_getD hA_len, if_pos hlt]
        rw [htVf_listToWotsDigits (by omega) (by rw [hgd]; have := hA_lt i hlt; omega), hgd]
        simp only [beq_eq_false_iff_ne, ne_eq]; exact hA_ne i hlt
      · have hgd : (uA ++ uB).getD i 0 = uB.getD (i - H) 0 := by rw [list_append_getD hA_len, if_neg hlt]
        rw [htVf_listToWotsDigits (by omega) (by rw [hgd]; have := hB_lt (i - H) (by omega); omega), hgd]
        simp only [beq_eq_false_iff_ne, ne_eq]; exact hpB_ne (i - H) (by omega) (by omega)
    · have hgd : (uA ++ uB).getD (H + pB) 0 = uB.getD pB 0 := by
        rw [list_append_getD hA_len, if_neg (by omega), Nat.add_sub_cancel_left]
      rw [htVf_listToWotsDigits (by omega) (by rw [hgd]; have := hB_lt pB hpB_lt; omega), hgd, hpB_eq]
      simp
  rw [hfind]; rfl

private theorem step1Idx_of_no_b {l : Nat} (hl : l < 4) {uA uB : List Nat}
    (hA_len : uA.length = wotsGrpH (wotsGrpOfLayer l))
    (hA_lt : ∀ i < wotsGrpH (wotsGrpOfLayer l), uA.getD i 0 < wotsGrpW (wotsGrpOfLayer l))
    (hA_ne : ∀ i < wotsGrpH (wotsGrpOfLayer l), uA.getD i 0 ≠ wotsGrpB (wotsGrpOfLayer l))
    (hB_lt : ∀ i < wotsGrpH (wotsGrpOfLayer l), uB.getD i 0 < wotsGrpW (wotsGrpOfLayer l))
    (hB_ne : ∀ i < wotsGrpH (wotsGrpOfLayer l), uB.getD i 0 ≠ wotsGrpB (wotsGrpOfLayer l)) :
    step1Idx l (Carry1.listToWotsDigits (uA ++ uB)) = 0 := by
  have hp := wotsLayerParams l hl
  set g := wotsGrpOfLayer l
  set H := wotsGrpH g
  set w := wotsGrpW g
  set b := wotsGrpB g
  have hH_le : 2 * H ≤ 24 := by by_cases hg : g = 0 <;> simp [H, wotsGrpH, hg]
  have hw_lt : w < 80 := by by_cases hg : g = 0 <;> simp [w, wotsGrpW, hg]
  unfold step1Idx
  rw [hp.2.2.2.2.1, hp.2.1]
  have hfind : (List.range (2 * H)).find? (fun ci => htVf (Carry1.listToWotsDigits (uA ++ uB)) ci == b) = none := by
    apply list_range_find_eq_none
    intro i hi
    by_cases hlt : i < H
    · have hgd : (uA ++ uB).getD i 0 = uA.getD i 0 := by rw [list_append_getD hA_len, if_pos hlt]
      rw [htVf_listToWotsDigits (by omega) (by rw [hgd]; have := hA_lt i hlt; omega), hgd]
      simp only [beq_eq_false_iff_ne, ne_eq]; exact hA_ne i hlt
    · have hgd : (uA ++ uB).getD i 0 = uB.getD (i - H) 0 := by rw [list_append_getD hA_len, if_neg hlt]
      rw [htVf_listToWotsDigits (by omega) (by rw [hgd]; have := hB_lt (i - H) (by omega); omega), hgd]
      simp only [beq_eq_false_iff_ne, ne_eq]; exact hB_ne (i - H) (by omega)
  rw [hfind]; rfl

private theorem decode_jal_ra_m780 : decodeInstruction 0xcf5ff0ef#32 = some (.base (.JAL .x1 (-780#21))) := rfl
private theorem decode_jal_ra_m684 : decodeInstruction 0xd55ff0ef#32 = some (.base (.JAL .x1 (-684#21))) := rfl
private theorem decode_jal_ra_m788 : decodeInstruction 0xcedff0ef#32 = some (.base (.JAL .x1 (-788#21))) := rfl
private theorem decode_jal_ra_m868 : decodeInstruction 0xc9dff0ef#32 = some (.base (.JAL .x1 (-868#21))) := rfl
private theorem decode_jal_ra_m848 : decodeInstruction 0xcb1ff0ef#32 = some (.base (.JAL .x1 (-848#21))) := rfl
private theorem decode_jal_ra_m792 : decodeInstruction 0xce9ff0ef#32 = some (.base (.JAL .x1 (-792#21))) := rfl
private theorem decode_jal_ra_m888 : decodeInstruction 0xc89ff0ef#32 = some (.base (.JAL .x1 (-888#21))) := rfl

/-- Branch `wu_c1` (`words 118..143` -> `w168`): `rem ≥ cnt0`, calls `divmod128_64`, `unrank_half1`, `unrank_half0`. -/
private theorem wu_branch_c1 {image : Image} {base : Word}
    (hcode   : CodeAt image base wotsUnrankCode)
    (hcodeDm : CodeAt image (base - 284#64) divmod128_64Code)
    (hcodeH0 : CodeAt image (base - 224#64) unrankHalf0Code)
    (hcodeH1 : CodeAt image (base - 144#64) unrankHalf1Code)
    (l sA rem : Nat) (hl : l < 4)
    (hsA : sA ≤ wotsGrpV (wotsGrpOfLayer l))
    (hrem_ge : mitmCnt0 (wotsGrpW (wotsGrpOfLayer l)) (wotsGrpB (wotsGrpOfLayer l)) (wotsGrpH (wotsGrpOfLayer l)) (wotsGrpV (wotsGrpOfLayer l)) sA ≤ rem)
    (hrem_lt : rem < mitmCnt (wotsGrpW (wotsGrpOfLayer l)) (wotsGrpB (wotsGrpOfLayer l)) (wotsGrpH (wotsGrpOfLayer l)) (wotsGrpV (wotsGrpOfLayer l)) sA)
    (sM : MachineState) (hdp : WotsDpTableAt (wotsGrpOfLayer l) sM)
    (hsp' : 0x1f0000 ≤ (sM.getReg .x2).toNat ∧ (sM.getReg .x2).toNat ≤ SEL_LO ∧ (sM.getReg .x2).toNat % 8 = 0)
    (hpc : sM.pc = base + BitVec.ofNat 64 (4 * 118))
    (hs0 : sM.getReg .x8 = BitVec.ofNat 64 (wotsGrpH (wotsGrpOfLayer l)))
    (hs1 : sM.getReg .x9 = BitVec.ofNat 64 sA)
    (ha1 : sM.getReg .x11 = BitVec.ofNat 64 (rem % 2 ^ 64))
    (ha2 : sM.getReg .x12 = BitVec.ofNat 64 (rem / 2 ^ 64))
    (ha7 : sM.getReg .x17 = BitVec.ofNat 64 (dpCnt (wotsGrpW (wotsGrpOfLayer l)) (wotsGrpB (wotsGrpOfLayer l)) (wotsGrpH (wotsGrpOfLayer l)) 0 (wotsGrpV (wotsGrpOfLayer l) - sA)))
    (hs2 : sM.getReg .x18 = BitVec.ofNat 64 (wotsGrpW (wotsGrpOfLayer l)))
    (hs3 : sM.getReg .x19 = ADDR_DIGITS)
    (hs4 : sM.getReg .x20 = BitVec.ofNat 64 (wotsGrpDpPtr (wotsGrpOfLayer l)))
    (hs5 : sM.getReg .x21 = BitVec.ofNat 64 (wotsGrpStride (wotsGrpOfLayer l)))
    (hs6 : sM.getReg .x22 = BitVec.ofNat 64 (wotsGrpV (wotsGrpOfLayer l) - sA))
    (ht5 : sM.getReg .x30 = BitVec.ofNat 64 (mitmCnt0 (wotsGrpW (wotsGrpOfLayer l)) (wotsGrpB (wotsGrpOfLayer l)) (wotsGrpH (wotsGrpOfLayer l)) (wotsGrpV (wotsGrpOfLayer l)) sA % 2 ^ 64))
    (ht6 : sM.getReg .x31 = BitVec.ofNat 64 (mitmCnt0 (wotsGrpW (wotsGrpOfLayer l)) (wotsGrpB (wotsGrpOfLayer l)) (wotsGrpH (wotsGrpOfLayer l)) (wotsGrpV (wotsGrpOfLayer l)) sA / 2 ^ 64)) :
    let g := wotsGrpOfLayer l
    let w := wotsGrpW g; let b := wotsGrpB g; let H := wotsGrpH g; let V := wotsGrpV g
    let sB := V - sA
    let cnt0 := mitmCnt0 w b H V sA
    let dB0 := dpCnt w b H 0 sB
    let rem1 := rem - cnt0
    let uA := unrankHalf1 w b H sA (rem1 / dB0)
    let uB := unrankHalf0 w b H sB (rem1 % dB0)
    ∃ st cy sE,
      st ≤ 712 + 40 * H + 7 * V ∧ cy ≤ 712 + 40 * H + 7 * V ∧
      Steps image sM st cy sE ∧
      sE.pc = base + BitVec.ofNat 64 (4 * 168) ∧
      sE.getReg .x10 = BitVec.ofNat 64 (step1Idx l (Carry1.listToWotsDigits (uA ++ uB))) ∧
      RegsPreserved (wotsUnrankClob ++ [.x1, .x9]) sM sE ∧
      MemEqOutside [(0x1300, 0x1318), ((sM.getReg .x2).toNat - 32, (sM.getReg .x2).toNat)] sM sE ∧
      (∀ i < 2 * H, sE.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = BitVec.ofNat 8 ((uA ++ uB).getD i 0)) := by
  set g := wotsGrpOfLayer l
  set w := wotsGrpW g; set b := wotsGrpB g; set H := wotsGrpH g; set V := wotsGrpV g
  set dpPtr := wotsGrpDpPtr g; set stride := wotsGrpStride g
  set sB := V - sA
  set cnt0 := mitmCnt0 w b H V sA
  set dB0 := dpCnt w b H 0 sB
  set rem1 := rem - cnt0
  set q := rem1 / dB0
  set rB := rem1 % dB0
  set uA := unrankHalf1 w b H sA q
  set uB := unrankHalf0 w b H sB rB
  set sp' := sM.getReg .x2
  have hgeom : 2 ≤ H ∧ H ≤ 11 ∧ b < w ∧ V < wotsGrpQMax g := by
    by_cases hg : g = 0 <;> simp [H, w, b, V, wotsGrpH, wotsGrpW, wotsGrpB, wotsGrpV, wotsGrpQMax, hg]
  have hrem1_lt : rem1 < dp1H w b H sA * dB0 := by
    have hlt1 : rem < cnt0 + dp1H w b H sA * dB0 := hrem_lt
    omega
  have hdB0_pos : 0 < dB0 := by
    by_contra h0; have : dB0 = 0 := by omega
    rw [this, Nat.mul_zero] at hrem1_lt; omega
  have hdB0_lt63 : dB0 < 2 ^ 63 := lt_trans (grp_dpCnt_lt_2_62 g H le_rfl sB) (by decide)
  have hdp1A_lt63 : dp1H w b H sA < 2 ^ 63 := by
    have hsumA : dpCnt w b H 0 sA + dp1H w b H sA < 2 ^ 63 := grp_sumB_lt_2_63 g sA; omega
  have hrem_lt128 : rem < 2 ^ 128 := by
    have hcnt : mitmCnt w b H V sA ≤ mitmPref w b H V (sA + 1) := by rw [mitmPref]; exact Nat.le_add_left _ _
    have hpf : mitmPref w b H V (sA + 1) < 2 ^ 128 := grp_mitmPref_lt_2_128 g (sA + 1) (by omega); omega
  have hrem1_hi_lt : rem1 / 2 ^ 64 < dB0 := by
    have h1 : dp1H w b H sA * dB0 < 2 ^ 64 * dB0 := Nat.mul_lt_mul_of_pos_right (lt_trans hdp1A_lt63 (by decide)) hdB0_pos
    exact Nat.div_lt_of_lt_mul (lt_trans hrem1_lt h1)
  have hq_lt : q < dp1H w b H sA := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem1_lt)
  have hrB_lt : rB < dB0 := Nat.mod_lt rem1 hdB0_pos
  have hsubPre  : CodeAt image (base + BitVec.ofNat 64 (4 * 118)) wuBlkC1Pre  := CodeAt.sub hcode 118 6 (by decide)
  have hsubMid  : CodeAt image (base + BitVec.ofNat 64 (4 * 125)) wuBlkC1Mid  := CodeAt.sub hcode 125 10 (by decide)
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 136)) wuBlkC1Post := CodeAt.sub hcode 136 5 (by decide)
  have hsubEnd  : CodeAt image (base + BitVec.ofNat 64 (4 * 142)) wuBlkC1End  := CodeAt.sub hcode 142 2 (by decide)
  have hjal124  : wotsUnrankCode[124]? = some 0xcf5ff0ef#32 := rfl
  have hjal135  : wotsUnrankCode[135]? = some 0xd55ff0ef#32 := rfl
  have hjal141  : wotsUnrankCode[141]? = some 0xcedff0ef#32 := rfl
  -- Phase 1: wuBlkC1Pre (118..123) -> opaque s1 at w124
  obtain ⟨s1, hst1, hs1_pc, hs1_a0, hs1_a1, hs1_a2, hs1_reg, hs1_mem⟩ :
      ∃ s1, Steps image sM 6 6 s1 ∧
        s1.pc = base + BitVec.ofNat 64 (4 * 124) ∧
        s1.getReg .x10 = BitVec.ofNat 64 (rem1 / 2 ^ 64) ∧
        s1.getReg .x11 = BitVec.ofNat 64 (rem1 % 2 ^ 64) ∧
        s1.getReg .x12 = BitVec.ofNat 64 dB0 ∧
        RegsPreserved [.x7, .x10, .x11, .x12] sM s1 ∧
        (∀ a, s1.getMem a = sM.getMem a) := by
    have hst := symRun_reloc wuSymC1Pre wuIndepC1Pre hsubPre sM hpc trivial
    have hsub := sub128_ofNat_eq hrem_lt128 hrem_ge
    refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_,
      SymState.regsPreserved wuPresC1Pre sM _, SymState.memEq_of_nil wuMemNilC1Pre sM _⟩
    · simp only [SymState.toState_pc, wuSymC1Pre.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 118)) 24#64
    · simp only [SymState.toState_getReg, wuSymC1Pre.res, RegFile.get, E.eval, BinOp.eval,
        ha1, ha2, ht5, ht6, BitVec.add_zero]
      exact hsub.2
    · simp only [SymState.toState_getReg, wuSymC1Pre.res, RegFile.get, E.eval, BinOp.eval, ha1, ht5]
      exact hsub.1
    · simp only [SymState.toState_getReg, wuSymC1Pre.res, RegFile.get, E.eval, BinOp.eval, ha7, BitVec.add_zero]
  -- Phase 2: jal divmod128_64 at w124 -> opaque s2 at w125
  obtain ⟨stDm, cyDm, s2, hstDm_le, hcyDm_le, hstDm, hs2_pc, hs2_a0, hs2_a1, hs2_reg, hs2_mem⟩ :
      ∃ stDm cyDm s2, stDm ≤ 645 ∧ cyDm ≤ 645 ∧ Steps image s1 (1 + stDm) (1 + cyDm) s2 ∧
        s2.pc = base + BitVec.ofNat 64 (4 * 125) ∧
        s2.getReg .x10 = BitVec.ofNat 64 q ∧
        s2.getReg .x11 = BitVec.ofNat 64 rB ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11] s1 s2 ∧
        (∀ a, s2.getMem a = s1.getMem a) := by
    have hf : fetch image s1 = some (.base (.JAL .x1 (-780#21))) := by
      rw [CodeAt.fetch_at hcode 124 _ hjal124 s1 hs1_pc, decode_jal_ra_m780]
    have hjal := Steps.of_jal_ra hf
    have hret : s1.pc + 4#64 = base + BitVec.ofNat 64 (4 * 125) := by rw [hs1_pc, BitVec.add_assoc]; rfl
    have htgt : s1.pc + signExtend21 (-780#21) = base - 284#64 := by rw [hs1_pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]; congr 1
    rw [hret, htgt] at hjal
    set s1' := (s1.setReg .x1 (base + BitVec.ofNat 64 (4 * 125))).setPC (base - 284#64)
    obtain ⟨stD, cyD, s2, hstD_le, hcyD_le, hstD, hs2_pc', hs2_a0', hs2_a1', hs2_reg', hs2_mem'⟩ :=
      divmod128_64_spec hcodeDm (rem1 / 2 ^ 64) (rem1 % 2 ^ 64) dB0 hrem1_hi_lt hdB0_lt63 (Nat.mod_lt _ (by decide)) s1' rfl
        (by dsimp only [s1']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x10 _ (by decide)]; exact hs1_a0)
        (by dsimp only [s1']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x11 _ (by decide)]; exact hs1_a1)
        (by dsimp only [s1']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x12 _ (by decide)]; exact hs1_a2)
    have hrem1_eq : rem1 / 2 ^ 64 * 2 ^ 64 + rem1 % 2 ^ 64 = rem1 := by omega
    rw [hrem1_eq] at hs2_a0' hs2_a1'
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 125) := by
      rw [hs2_pc']; dsimp only [s1']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_pc_align_even hcode.2.1 125 (by omega)
    refine ⟨stD, cyD, s2, hstD_le, hcyD_le, hjal.trans hstD, hs2_pc, hs2_a0', hs2_a1', ?_, fun a => by
      rw [hs2_mem']; dsimp only [s1']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]⟩
    intro r hr
    have hnc : r ∉ ([.x5, .x6, .x7, .x10, .x11] : List Reg) := by
      cases r <;> first | exact absurd hr (by decide) | decide
    have hne1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
    rw [hs2_reg' r hnc]; dsimp only [s1']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 r _ hne1]
  -- Phase 3: wuBlkC1Mid (125..134) -> opaque s3 at w135
  have hs2_regM : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12] sM s2 :=
    hs1_reg.trans hs2_reg (by decide) (by decide)
  have hs2_memM : ∀ a, s2.getMem a = sM.getMem a := fun a => (hs2_mem a).trans (hs1_mem a)
  obtain ⟨s3, hst3, hs3_pc, hs3_a0, hs3_a1, hs3_a2, hs3_a3, hs3_a4, hs3_a5, hs3_a6, hs3_s1, hs3_reg, hs3_mem⟩ :
      ∃ s3, Steps image s2 10 10 s3 ∧
        s3.pc = base + BitVec.ofNat 64 (4 * 135) ∧
        s3.getReg .x10 = BitVec.ofNat 64 H ∧
        s3.getReg .x11 = BitVec.ofNat 64 sA ∧
        s3.getReg .x12 = BitVec.ofNat 64 q ∧
        s3.getReg .x13 = ADDR_DIGITS ∧
        s3.getReg .x14 = BitVec.ofNat 64 dpPtr ∧
        s3.getReg .x15 = BitVec.ofNat 64 stride ∧
        s3.getReg .x16 = BitVec.ofNat 64 w ∧
        s3.getReg .x9 = BitVec.ofNat 64 rB ∧
        RegsPreserved [.x5, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s2 s3 ∧
        (∀ a, s3.getMem a = s2.getMem a) := by
    have hst := symRun_reloc wuSymC1Mid wuIndepC1Mid hsubMid s2 hs2_pc trivial
    refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      SymState.regsPreserved wuPresC1Mid s2 _, SymState.memEq_of_nil wuMemNilC1Mid s2 _⟩
    · simp only [SymState.toState_pc, wuSymC1Mid.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 125)) 40#64
    · simp only [SymState.toState_getReg, wuSymC1Mid.res, RegFile.get, E.eval, BinOp.eval, (hs2_regM .x8 (by decide)).trans hs0, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC1Mid.res, RegFile.get, E.eval, BinOp.eval, (hs2_regM .x9 (by decide)).trans hs1, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC1Mid.res, RegFile.get, E.eval, BinOp.eval, hs2_a0, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC1Mid.res, RegFile.get, E.eval, BinOp.eval, (hs2_regM .x19 (by decide)).trans hs3, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC1Mid.res, RegFile.get, E.eval, BinOp.eval, (hs2_regM .x20 (by decide)).trans hs4, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC1Mid.res, RegFile.get, E.eval, BinOp.eval, (hs2_regM .x21 (by decide)).trans hs5, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC1Mid.res, RegFile.get, E.eval, BinOp.eval, (hs2_regM .x18 (by decide)).trans hs2, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC1Mid.res, RegFile.get, E.eval, BinOp.eval, hs2_a1, BitVec.add_zero]
  -- Phase 4: jal unrank_half1 at w135 -> opaque s4 at w136
  have hs3_regM : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] sM s3 :=
    hs2_regM.trans hs3_reg (by decide) (by decide)
  have hs3_memM : ∀ a, s3.getMem a = sM.getMem a := fun a => (hs3_mem a).trans (hs2_memM a)
  set pA := q / dpCnt w b (H - 1) 0 (sA - b)
  obtain ⟨stH1, cyH1, s4, hstH1_le, hcyH1_le, hstH1, hs4_pc, hs4_a0, hs4_reg, hs4_mem_out, hs4_wr⟩ :
      ∃ stH1 cyH1 s4, stH1 ≤ 28 + 20 * H + 7 * sA ∧ cyH1 ≤ 37 + 23 * H + 7 * sA ∧
        Steps image s3 (1 + stH1) (1 + cyH1) s4 ∧
        s4.pc = base + BitVec.ofNat 64 (4 * 136) ∧
        s4.getReg .x10 = BitVec.ofNat 64 pA ∧
        RegsPreserved (unrankHalfClob ++ [.x1]) s3 s4 ∧
        MemEqOutside [(0x1300, 0x1318), (sp'.toNat - 32, sp'.toNat)] s3 s4 ∧
        (∀ i < H, s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = BitVec.ofNat 8 (uA.getD i 0)) := by
    have hf : fetch image s3 = some (.base (.JAL .x1 (-684#21))) := by
      rw [CodeAt.fetch_at hcode 135 _ hjal135 s3 hs3_pc, decode_jal_ra_m684]
    have hjal := Steps.of_jal_ra hf
    have hret : s3.pc + 4#64 = base + BitVec.ofNat 64 (4 * 136) := by rw [hs3_pc, BitVec.add_assoc]; rfl
    have htgt : s3.pc + signExtend21 (-684#21) = base - 144#64 := by rw [hs3_pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]; congr 1
    rw [hret, htgt] at hjal
    set s3' := (s3.setReg .x1 (base + BitVec.ofNat 64 (4 * 136))).setPC (base - 144#64)
    have hcode0' : CodeAt image ((base - 144#64) - 80#64) unrankHalf0Code := by
      rwa [show (base - 144#64) - 80#64 = base - 224#64 by rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; congr 1]
    have hdp3' : WotsDpTableAt g s3' := hdp.of_getMem_eq fun a _ _ => by
      dsimp only [s3']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs3_memM]
    have hsp3' : s3'.getReg .x2 = sp' := by
      dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x2 _ (by decide)]
      exact hs3_regM .x2 (by decide)
    have houtA : OutBufOk ADDR_DIGITS H := by
      refine ⟨by decide, ?_⟩; rw [show ADDR_DIGITS.toNat = 0x1300 by decide]; omega
    obtain ⟨st1, cy1, s4, hst1_le, hcy1_le, hst1, hs4_pc', hs4_a0', hs4_reg', hs4_mem', _, hs4_wr'⟩ :=
      unrankHalf1_spec hcodeH1 hcode0' g sA q hsA hq_lt ADDR_DIGITS houtA s3' rfl hdp3' (by rw [hsp3']; exact ⟨hsp'.1, hsp'.2.1, hsp'.2.2⟩)
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x10 _ (by decide)]; exact hs3_a0)
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x11 _ (by decide)]; exact hs3_a1)
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x12 _ (by decide)]; exact hs3_a2)
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x13 _ (by decide)]; exact hs3_a3)
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x14 _ (by decide)]; exact hs3_a4)
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x15 _ (by decide)]; exact hs3_a5)
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x16 _ (by decide)]; exact hs3_a6)
    have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 136) := by
      rw [hs4_pc']; dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_pc_align_even hcode.2.1 136 (by omega)
    refine ⟨st1, cy1, s4,
      by have hH2 : 2 ≤ H := hgeom.1; have hsub : sA - b ≤ sA := Nat.sub_le _ _
         change st1 ≤ 34 + 20 * (H - 1) + 7 * (sA - b) at hst1_le; omega,
      by have hH2 : 2 ≤ H := hgeom.1; have hsub : sA - b ≤ sA := Nat.sub_le _ _
         change cy1 ≤ 43 + 23 * (H - 1) + 7 * (sA - b) at hcy1_le; omega,
      hjal.trans hst1, hs4_pc, hs4_a0', ?_, ?_, hs4_wr'⟩
    · intro r hr
      have hnc : r ∉ unrankHalfClob := fun h => hr (List.mem_append_left _ h)
      have hne1 : Reg.x1 ≠ r := fun h => hr (List.mem_append_right _ (by simp [h]))
      rw [hs4_reg' r hnc]; dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 r _ hne1]
    · intro a ha; rw [hsp3'] at hs4_mem'; rw [hs4_mem' a ha]; dsimp only [s3']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- Phase 5: wuBlkC1Post (136..140) -> opaque s5 at w141
  obtain ⟨s5, hst5, hs5_pc, hs5_a0, hs5_a1, hs5_a2, hs5_a3, hs5_a7, hs5_reg, hs5_mem⟩ :
      ∃ s5, Steps image s4 5 5 s5 ∧
        s5.pc = base + BitVec.ofNat 64 (4 * 141) ∧
        s5.getReg .x10 = BitVec.ofNat 64 H ∧
        s5.getReg .x11 = BitVec.ofNat 64 sB ∧
        s5.getReg .x12 = BitVec.ofNat 64 rB ∧
        s5.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 H ∧
        s5.getReg .x17 = BitVec.ofNat 64 pA ∧
        RegsPreserved [.x10, .x11, .x12, .x13, .x17] s4 s5 ∧
        (∀ a, s5.getMem a = s4.getMem a) := by
    have hst := symRun_reloc wuSymC1Post wuIndepC1Post hsubPost s4 hs4_pc trivial
    refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
      SymState.regsPreserved wuPresC1Post s4 _, SymState.memEq_of_nil wuMemNilC1Post s4 _⟩
    · simp only [SymState.toState_pc, wuSymC1Post.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 136)) 20#64
    · simp only [SymState.toState_getReg, wuSymC1Post.res, RegFile.get, E.eval, BinOp.eval,
        (hs4_reg .x8 (by decide)).trans ((hs3_regM .x8 (by decide)).trans hs0), BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC1Post.res, RegFile.get, E.eval, BinOp.eval,
        (hs4_reg .x22 (by decide)).trans ((hs3_regM .x22 (by decide)).trans hs6), BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC1Post.res, RegFile.get, E.eval, BinOp.eval,
        (hs4_reg .x9 (by decide)).trans hs3_s1, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC1Post.res, RegFile.get, E.eval, BinOp.eval,
        (hs4_reg .x19 (by decide)).trans ((hs3_regM .x19 (by decide)).trans hs3),
        (hs4_reg .x8 (by decide)).trans ((hs3_regM .x8 (by decide)).trans hs0)]
    · simp only [SymState.toState_getReg, wuSymC1Post.res, RegFile.get, E.eval, BinOp.eval, hs4_a0, BitVec.add_zero]
  -- Phase 6: jal unrank_half0 at w141 -> opaque s6 at w142
  obtain ⟨stH0, cyH0, s6, hstH0_le, hcyH0_le, hstH0, hs6_pc, hs6_reg, hs6_mem_out, hs6_byte_out, hs6_wr⟩ :
      ∃ stH0 cyH0 s6, stH0 ≤ 3 + 14 * H + 7 * sB ∧ cyH0 ≤ 3 + 17 * H + 7 * sB ∧
        Steps image s5 (1 + stH0) (1 + cyH0) s6 ∧
        s6.pc = base + BitVec.ofNat 64 (4 * 142) ∧
        RegsPreserved (unrankHalfClob ++ [.x1]) s5 s6 ∧
        MemEqOutside [(0x1300, 0x1318)] s5 s6 ∧
        (∀ a : Word, a.toNat < (ADDR_DIGITS + BitVec.ofNat 64 H).toNat ∨ (ADDR_DIGITS + BitVec.ofNat 64 H).toNat + H ≤ a.toNat → s6.getByte a = s5.getByte a) ∧
        (∀ i < H, s6.getByte ((ADDR_DIGITS + BitVec.ofNat 64 H) + BitVec.ofNat 64 i) = BitVec.ofNat 8 (uB.getD i 0)) := by
    have hf : fetch image s5 = some (.base (.JAL .x1 (-788#21))) := by
      rw [CodeAt.fetch_at hcode 141 _ hjal141 s5 hs5_pc, decode_jal_ra_m788]
    have hjal := Steps.of_jal_ra hf
    have hret : s5.pc + 4#64 = base + BitVec.ofNat 64 (4 * 142) := by rw [hs5_pc, BitVec.add_assoc]; rfl
    have htgt : s5.pc + signExtend21 (-788#21) = base - 224#64 := by rw [hs5_pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]; congr 1
    rw [hret, htgt] at hjal
    set s5' := (s5.setReg .x1 (base + BitVec.ofNat 64 (4 * 142))).setPC (base - 224#64)
    have hdp5' : WotsDpTableAt g s5' := by
      have hdp4 : WotsDpTableAt g s4 := hdp.of_memEqOutside (fun a ha => (hs4_mem_out a ha).trans (hs3_memM a)) (by
        intro rng hrng; simp at hrng; rcases hrng with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; by_cases hg : g = 0 <;> simp [wotsGrpDpBase, hg]
        · right; have := hsp'.1; by_cases hg : g = 0 <;> simp [wotsGrpEnd, hg] <;> omega)
      exact hdp4.of_getMem_eq fun a _ _ => by
        dsimp only [s5']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs5_mem]
    have hH_tn : (ADDR_DIGITS + BitVec.ofNat 64 H).toNat = 0x1300 + H := by
      rw [BitVec.toNat_add, show ADDR_DIGITS.toNat = 0x1300 by decide, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have houtB : OutBufOk (ADDR_DIGITS + BitVec.ofNat 64 H) H := ⟨by omega, by omega⟩
    obtain ⟨st0, cy0, s6, hst0_le, hcy0_le, hst0, hs6_pc', hs6_reg', hs6_mem', hs6_bo', hs6_wr'⟩ :=
      unrankHalf0_spec hcodeH0 g H sB rB le_rfl (by omega) hrB_lt (ADDR_DIGITS + BitVec.ofNat 64 H) houtB s5' rfl hdp5'
        (by dsimp only [s5']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s5 .x1 .x10 _ (by decide)]; exact hs5_a0)
        (by dsimp only [s5']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s5 .x1 .x11 _ (by decide)]; exact hs5_a1)
        (by dsimp only [s5']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s5 .x1 .x12 _ (by decide)]; exact hs5_a2)
        (by dsimp only [s5']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s5 .x1 .x13 _ (by decide)]; exact hs5_a3)
        (by dsimp only [s5']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s5 .x1 .x14 _ (by decide)]
            exact (hs5_reg .x14 (by decide)).trans ((hs4_reg .x14 (by decide)).trans hs3_a4))
        (by dsimp only [s5']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s5 .x1 .x15 _ (by decide)]
            exact (hs5_reg .x15 (by decide)).trans ((hs4_reg .x15 (by decide)).trans hs3_a5))
        (by dsimp only [s5']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s5 .x1 .x16 _ (by decide)]
            exact (hs5_reg .x16 (by decide)).trans ((hs4_reg .x16 (by decide)).trans hs3_a6))
    have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 142) := by
      rw [hs6_pc']; dsimp only [s5']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_pc_align_even hcode.2.1 142 (by omega)
    refine ⟨st0, cy0, s6, hst0_le, hcy0_le, hjal.trans hst0, hs6_pc, ?_, ?_, ?_, hs6_wr'⟩
    · intro r hr
      have hnc : r ∉ unrankHalfClob := fun h => hr (List.mem_append_left _ h)
      have hne1 : Reg.x1 ≠ r := fun h => hr (List.mem_append_right _ (by simp [h]))
      rw [hs6_reg' r hnc]; dsimp only [s5']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s5 .x1 r _ hne1]
    · intro a ha; rw [hs6_mem' a ha]; dsimp only [s5']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    · intro a ha; rw [hs6_bo' a ha]; dsimp only [MachineState.getByte, s5']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- Phase 7: wuBlkC1End (142..143) -> sE at w168
  have hstEnd := symRun_reloc wuSymC1End wuIndepC1End hsubEnd s6 hs6_pc trivial
  set sE := wuSymC1End.res.st.toState s6 (wuSymC1End.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 142) - 0x1000#64))
  have hsE_pc : sE.pc = base + BitVec.ofNat 64 (4 * 168) := by
    simp only [sE, SymState.toState_pc, wuSymC1End.res, E.eval, BinOp.eval, CmpOp.eval]
    have h1 : (0x1068#64 : Word) = 0x1000#64 + 104#64 := by decide
    rw [h1]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 142)) 104#64
  have hsE_reg' : RegsPreserved [.x10] s6 sE := SymState.regsPreserved wuPresC1End s6 _
  have hsE_mem6 : ∀ a, sE.getMem a = s6.getMem a := SymState.memEq_of_nil wuMemNilC1End s6 _
  have hsE_a0 : sE.getReg .x10 = BitVec.ofNat 64 pA := by
    simp only [sE, SymState.toState_getReg, wuSymC1End.res, RegFile.get, E.eval, BinOp.eval,
      (hs6_reg .x17 (by decide)).trans hs5_a7, BitVec.add_zero]
  have huA_p := unrankHalf1_getD_b hgeom.2.2.1 hgeom.1 hq_lt
  have hstep1 : step1Idx l (Carry1.listToWotsDigits (uA ++ uB)) = pA :=
    step1Idx_of_left_b hl huA_p.2.1 huA_p.2.2.1 huA_p.1 huA_p.2.2.2.1 huA_p.2.2.2.2
  have hstEnd2 : Steps image s6 2 2 sE := Steps.of_eq hstEnd rfl rfl
  have hstAll := (((((hst1.trans hstDm).trans hst3).trans hstH1).trans hst5).trans hstH0).trans hstEnd2
  have hsAB : sA + sB = V := by omega
  refine ⟨6 + (1 + stDm) + 10 + (1 + stH1) + 5 + (1 + stH0) + 2,
          6 + (1 + cyDm) + 10 + (1 + cyH1) + 5 + (1 + cyH0) + 2, sE,
    by change _ ≤ 712 + 40 * H + 7 * V; omega,
    by change _ ≤ 712 + 40 * H + 7 * V; omega,
    Steps.of_eq hstAll (by omega) (by omega), hsE_pc, by rw [hstep1]; exact hsE_a0, ?_, ?_, ?_⟩
  · intro r hr
    have h1 : r ∉ ([.x10] : List Reg) := fun h => hr (by simp at h; subst h; decide)
    have h2 : r ∉ (unrankHalfClob ++ [.x1]) := by
      cases r <;> first | exact absurd hr (by decide) | decide
    have h3 : r ∉ ([.x10, .x11, .x12, .x13, .x17] : List Reg) := by
      cases r <;> first | exact absurd hr (by decide) | decide
    have h4 : r ∉ ([.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] : List Reg) := by
      cases r <;> first | exact absurd hr (by decide) | decide
    exact (hsE_reg' r h1).trans ((hs6_reg r h2).trans ((hs5_reg r h3).trans ((hs4_reg r h2).trans (hs3_regM r h4))))
  · intro a ha
    have h1 := ha (0x1300, 0x1318) (by simp)
    rw [hsE_mem6, hs6_mem_out a (by intro r hr; simp at hr; subst hr; exact h1), hs5_mem, hs4_mem_out a ha, hs3_memM]
  · intro i hi
    rw [list_append_getD huA_p.2.1]
    by_cases hlt : i < H
    · rw [if_pos hlt]
      have hH_tn : (ADDR_DIGITS + BitVec.ofNat 64 H).toNat = 0x1300 + H := by
        rw [BitVec.toNat_add, show ADDR_DIGITS.toNat = 0x1300 by decide, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hi_tn : (ADDR_DIGITS + BitVec.ofNat 64 i).toNat = 0x1300 + i := by
        rw [BitVec.toNat_add, show ADDR_DIGITS.toNat = 0x1300 by decide, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hbyteE : sE.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
        simp only [MachineState.getByte, hsE_mem6]
      rw [hbyteE, hs6_byte_out _ (by omega)]
      have hbyte5 : s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
        simp only [MachineState.getByte, hs5_mem]
      rw [hbyte5]; exact hs4_wr i hlt
    · rw [if_neg hlt]
      have haddr : ADDR_DIGITS + BitVec.ofNat 64 i = (ADDR_DIGITS + BitVec.ofNat 64 H) + BitVec.ofNat 64 (i - H) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
      have hbyteE : sE.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
        simp only [MachineState.getByte, hsE_mem6]
      rw [hbyteE, haddr]; exact hs6_wr (i - H) (by omega)

/-- Branch `wu_c0` (`words 144..167` -> `w168`): `rem < cnt0`, calls `divmod128_64`, `unrank_half0`,
    and then either `unrank_half1` (`rB ≥ dB0`) or `unrank_half0` (`rB < dB0`). -/
private theorem wu_branch_c0 {image : Image} {base : Word}
    (hcode   : CodeAt image base wotsUnrankCode)
    (hcodeDm : CodeAt image (base - 284#64) divmod128_64Code)
    (hcodeH0 : CodeAt image (base - 224#64) unrankHalf0Code)
    (hcodeH1 : CodeAt image (base - 144#64) unrankHalf1Code)
    (l sA rem : Nat) (hl : l < 4)
    (hsA : sA ≤ wotsGrpV (wotsGrpOfLayer l))
    (hrem_lt : rem < mitmCnt0 (wotsGrpW (wotsGrpOfLayer l)) (wotsGrpB (wotsGrpOfLayer l)) (wotsGrpH (wotsGrpOfLayer l)) (wotsGrpV (wotsGrpOfLayer l)) sA)
    (sM : MachineState) (hdp : WotsDpTableAt (wotsGrpOfLayer l) sM)
    (hsp' : 0x1f0000 ≤ (sM.getReg .x2).toNat ∧ (sM.getReg .x2).toNat ≤ SEL_LO ∧ (sM.getReg .x2).toNat % 8 = 0)
    (hpc : sM.pc = base + BitVec.ofNat 64 (4 * 144))
    (hs0 : sM.getReg .x8 = BitVec.ofNat 64 (wotsGrpH (wotsGrpOfLayer l)))
    (hs1 : sM.getReg .x9 = BitVec.ofNat 64 sA)
    (ha1 : sM.getReg .x11 = BitVec.ofNat 64 (rem % 2 ^ 64))
    (ha2 : sM.getReg .x12 = BitVec.ofNat 64 (rem / 2 ^ 64))
    (ha7 : sM.getReg .x17 = BitVec.ofNat 64 (dpCnt (wotsGrpW (wotsGrpOfLayer l)) (wotsGrpB (wotsGrpOfLayer l)) (wotsGrpH (wotsGrpOfLayer l)) 0 (wotsGrpV (wotsGrpOfLayer l) - sA)))
    (hs2 : sM.getReg .x18 = BitVec.ofNat 64 (wotsGrpW (wotsGrpOfLayer l)))
    (hs3 : sM.getReg .x19 = ADDR_DIGITS)
    (hs4 : sM.getReg .x20 = BitVec.ofNat 64 (wotsGrpDpPtr (wotsGrpOfLayer l)))
    (hs5 : sM.getReg .x21 = BitVec.ofNat 64 (wotsGrpStride (wotsGrpOfLayer l)))
    (hs6 : sM.getReg .x22 = BitVec.ofNat 64 (wotsGrpV (wotsGrpOfLayer l) - sA))
    (ht3 : sM.getReg .x28 = BitVec.ofNat 64 (dpCnt (wotsGrpW (wotsGrpOfLayer l)) (wotsGrpB (wotsGrpOfLayer l)) (wotsGrpH (wotsGrpOfLayer l)) 0 (wotsGrpV (wotsGrpOfLayer l) - sA) + dp1H (wotsGrpW (wotsGrpOfLayer l)) (wotsGrpB (wotsGrpOfLayer l)) (wotsGrpH (wotsGrpOfLayer l)) (wotsGrpV (wotsGrpOfLayer l) - sA))) :
    let g := wotsGrpOfLayer l
    let w := wotsGrpW g; let b := wotsGrpB g; let H := wotsGrpH g; let V := wotsGrpV g
    let sB := V - sA
    let dB0 := dpCnt w b H 0 sB
    let sumB := dB0 + dp1H w b H sB
    let q := rem / sumB
    let rB := rem % sumB
    let uA := unrankHalf0 w b H sA q
    let uB := if rB < dB0 then unrankHalf0 w b H sB rB else unrankHalf1 w b H sB (rB - dB0)
    ∃ st cy sE,
      st ≤ 712 + 40 * H + 7 * V ∧ cy ≤ 712 + 40 * H + 7 * V ∧
      Steps image sM st cy sE ∧
      sE.pc = base + BitVec.ofNat 64 (4 * 168) ∧
      sE.getReg .x10 = BitVec.ofNat 64 (step1Idx l (Carry1.listToWotsDigits (uA ++ uB))) ∧
      RegsPreserved (wotsUnrankClob ++ [.x1, .x9]) sM sE ∧
      MemEqOutside [(0x1300, 0x1318), ((sM.getReg .x2).toNat - 32, (sM.getReg .x2).toNat)] sM sE ∧
      (∀ i < 2 * H, sE.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = BitVec.ofNat 8 ((uA ++ uB).getD i 0)) := by
  set g := wotsGrpOfLayer l
  set w := wotsGrpW g; set b := wotsGrpB g; set H := wotsGrpH g; set V := wotsGrpV g
  set dpPtr := wotsGrpDpPtr g; set stride := wotsGrpStride g
  set sB := V - sA
  set dA0 := dpCnt w b H 0 sA
  set dB0 := dpCnt w b H 0 sB
  set sumB := dB0 + dp1H w b H sB
  set q := rem / sumB
  set rB := rem % sumB
  set uA := unrankHalf0 w b H sA q
  set uB := if rB < dB0 then unrankHalf0 w b H sB rB else unrankHalf1 w b H sB (rB - dB0)
  set sp' := sM.getReg .x2
  have hgeom : 2 ≤ H ∧ H ≤ 11 ∧ b < w ∧ V < wotsGrpQMax g := by
    by_cases hg : g = 0 <;> simp [H, w, b, V, wotsGrpH, wotsGrpW, wotsGrpB, wotsGrpV, wotsGrpQMax, hg]
  have hrem_mul : rem < dA0 * sumB := hrem_lt
  have hsumB_pos : 0 < sumB := by
    by_contra h0; have : sumB = 0 := by omega
    rw [this, Nat.mul_zero] at hrem_mul; omega
  have hsumB_lt63 : sumB < 2 ^ 63 := grp_sumB_lt_2_63 g sB
  have hdA0_lt62 : dA0 < 2 ^ 62 := grp_dpCnt_lt_2_62 g H le_rfl sA
  have hrem_hi_lt : rem / 2 ^ 64 < sumB := by
    have h1 : dA0 * sumB < 2 ^ 64 * sumB := Nat.mul_lt_mul_of_pos_right (lt_trans hdA0_lt62 (by decide)) hsumB_pos
    exact Nat.div_lt_of_lt_mul (lt_trans hrem_mul h1)
  have hq_lt : q < dA0 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem_mul)
  have hrB_lt : rB < sumB := Nat.mod_lt rem hsumB_pos
  have hsubPre   : CodeAt image (base + BitVec.ofNat 64 (4 * 144)) wuBlkC0Pre  := CodeAt.sub hcode 144 2 (by decide)
  have hsubMid   : CodeAt image (base + BitVec.ofNat 64 (4 * 147)) wuBlkC0Mid  := CodeAt.sub hcode 147 9 (by decide)
  have hsubPost  : CodeAt image (base + BitVec.ofNat 64 (4 * 157)) wuBlkC0Post := CodeAt.sub hcode 157 4 (by decide)
  have hsubSub   : CodeAt image (base + BitVec.ofNat 64 (4 * 161)) wuBlkC0Sub  := CodeAt.sub hcode 161 1 (by decide)
  have hsubEnd   : CodeAt image (base + BitVec.ofNat 64 (4 * 163)) wuBlkC0End  := CodeAt.sub hcode 163 2 (by decide)
  have hsub00Pre : CodeAt image (base + BitVec.ofNat 64 (4 * 165)) wuBlkC00Pre := CodeAt.sub hcode 165 1 (by decide)
  have hsub00End : CodeAt image (base + BitVec.ofNat 64 (4 * 167)) wuBlkC00End := CodeAt.sub hcode 167 1 (by decide)
  have hjal146   : wotsUnrankCode[146]? = some 0xc9dff0ef#32 := rfl
  have hjal156   : wotsUnrankCode[156]? = some 0xcb1ff0ef#32 := rfl
  have hjal162   : wotsUnrankCode[162]? = some 0xce9ff0ef#32 := rfl
  have hjal166   : wotsUnrankCode[166]? = some 0xc89ff0ef#32 := rfl
  -- Phase 1: wuBlkC0Pre (144..145) -> opaque s1 at w146
  obtain ⟨s1, hst1, hs1_pc, hs1_a0, hs1_a1, hs1_a2, hs1_reg, hs1_mem⟩ :
      ∃ s1, Steps image sM 2 2 s1 ∧
        s1.pc = base + BitVec.ofNat 64 (4 * 146) ∧
        s1.getReg .x10 = BitVec.ofNat 64 (rem / 2 ^ 64) ∧
        s1.getReg .x11 = BitVec.ofNat 64 (rem % 2 ^ 64) ∧
        s1.getReg .x12 = BitVec.ofNat 64 sumB ∧
        RegsPreserved [.x10, .x12] sM s1 ∧
        (∀ a, s1.getMem a = sM.getMem a) := by
    have hst := symRun_reloc wuSymC0Pre wuIndepC0Pre hsubPre sM hpc trivial
    set s1 := wuSymC0Pre.res.st.toState sM (wuSymC0Pre.res.pc.eval sM + (base + BitVec.ofNat 64 (4 * 144) - 0x1000#64))
    have hreg : RegsPreserved [.x10, .x12] sM s1 := SymState.regsPreserved wuPresC0Pre sM _
    refine ⟨s1, Steps.of_eq hst rfl rfl, ?_, ?_, (hreg .x11 (by decide)).trans ha1, ?_, hreg,
      SymState.memEq_of_nil wuMemNilC0Pre sM _⟩
    · simp only [s1, SymState.toState_pc, wuSymC0Pre.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 144)) 8#64
    · simp only [s1, SymState.toState_getReg, wuSymC0Pre.res, RegFile.get, E.eval, BinOp.eval, ha2, BitVec.add_zero]
    · simp only [s1, SymState.toState_getReg, wuSymC0Pre.res, RegFile.get, E.eval, BinOp.eval, ht3, BitVec.add_zero]
  -- Phase 2: jal divmod128_64 at w146 -> opaque s2 at w147
  obtain ⟨stDm, cyDm, s2, hstDm_le, hcyDm_le, hstDm, hs2_pc, hs2_a0, hs2_a1, hs2_reg, hs2_mem⟩ :
      ∃ stDm cyDm s2, stDm ≤ 645 ∧ cyDm ≤ 645 ∧ Steps image s1 (1 + stDm) (1 + cyDm) s2 ∧
        s2.pc = base + BitVec.ofNat 64 (4 * 147) ∧
        s2.getReg .x10 = BitVec.ofNat 64 q ∧
        s2.getReg .x11 = BitVec.ofNat 64 rB ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11] s1 s2 ∧
        (∀ a, s2.getMem a = s1.getMem a) := by
    have hf : fetch image s1 = some (.base (.JAL .x1 (-868#21))) := by
      rw [CodeAt.fetch_at hcode 146 _ hjal146 s1 hs1_pc, decode_jal_ra_m868]
    have hjal := Steps.of_jal_ra hf
    have hret : s1.pc + 4#64 = base + BitVec.ofNat 64 (4 * 147) := by rw [hs1_pc, BitVec.add_assoc]; rfl
    have htgt : s1.pc + signExtend21 (-868#21) = base - 284#64 := by rw [hs1_pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]; congr 1
    rw [hret, htgt] at hjal
    set s1' := (s1.setReg .x1 (base + BitVec.ofNat 64 (4 * 147))).setPC (base - 284#64)
    obtain ⟨stD, cyD, s2, hstD_le, hcyD_le, hstD, hs2_pc', hs2_a0', hs2_a1', hs2_reg', hs2_mem'⟩ :=
      divmod128_64_spec hcodeDm (rem / 2 ^ 64) (rem % 2 ^ 64) sumB hrem_hi_lt hsumB_lt63 (Nat.mod_lt _ (by decide)) s1' rfl
        (by dsimp only [s1']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x10 _ (by decide)]; exact hs1_a0)
        (by dsimp only [s1']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x11 _ (by decide)]; exact hs1_a1)
        (by dsimp only [s1']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x12 _ (by decide)]; exact hs1_a2)
    have hrem_eq : rem / 2 ^ 64 * 2 ^ 64 + rem % 2 ^ 64 = rem := by omega
    rw [hrem_eq] at hs2_a0' hs2_a1'
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 147) := by
      rw [hs2_pc']; dsimp only [s1']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_pc_align_even hcode.2.1 147 (by omega)
    refine ⟨stD, cyD, s2, hstD_le, hcyD_le, hjal.trans hstD, hs2_pc, hs2_a0', hs2_a1', ?_, fun a => by
      rw [hs2_mem']; dsimp only [s1']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]⟩
    intro r hr
    have hnc : r ∉ ([.x5, .x6, .x7, .x10, .x11] : List Reg) := by
      cases r <;> first | exact absurd hr (by decide) | decide
    have hne1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
    rw [hs2_reg' r hnc]; dsimp only [s1']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 r _ hne1]
  -- Phase 3: wuBlkC0Mid (147..155) -> opaque s3 at w156
  have hs2_regM : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12] sM s2 :=
    hs1_reg.trans hs2_reg (by decide) (by decide)
  have hs2_memM : ∀ a, s2.getMem a = sM.getMem a := fun a => (hs2_mem a).trans (hs1_mem a)
  obtain ⟨s3, hst3, hs3_pc, hs3_a0, hs3_a1, hs3_a2, hs3_a3, hs3_a4, hs3_a5, hs3_a6, hs3_s1, hs3_reg, hs3_mem⟩ :
      ∃ s3, Steps image s2 9 9 s3 ∧
        s3.pc = base + BitVec.ofNat 64 (4 * 156) ∧
        s3.getReg .x10 = BitVec.ofNat 64 H ∧
        s3.getReg .x11 = BitVec.ofNat 64 sA ∧
        s3.getReg .x12 = BitVec.ofNat 64 q ∧
        s3.getReg .x13 = ADDR_DIGITS ∧
        s3.getReg .x14 = BitVec.ofNat 64 dpPtr ∧
        s3.getReg .x15 = BitVec.ofNat 64 stride ∧
        s3.getReg .x16 = BitVec.ofNat 64 w ∧
        s3.getReg .x9 = BitVec.ofNat 64 rB ∧
        RegsPreserved [.x5, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s2 s3 ∧
        (∀ a, s3.getMem a = s2.getMem a) := by
    have hst := symRun_reloc wuSymC0Mid wuIndepC0Mid hsubMid s2 hs2_pc trivial
    refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      SymState.regsPreserved wuPresC0Mid s2 _, SymState.memEq_of_nil wuMemNilC0Mid s2 _⟩
    · simp only [SymState.toState_pc, wuSymC0Mid.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 147)) 36#64
    · simp only [SymState.toState_getReg, wuSymC0Mid.res, RegFile.get, E.eval, BinOp.eval, (hs2_regM .x8 (by decide)).trans hs0, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC0Mid.res, RegFile.get, E.eval, BinOp.eval, (hs2_regM .x9 (by decide)).trans hs1, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC0Mid.res, RegFile.get, E.eval, BinOp.eval, hs2_a0, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC0Mid.res, RegFile.get, E.eval, BinOp.eval, (hs2_regM .x19 (by decide)).trans hs3, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC0Mid.res, RegFile.get, E.eval, BinOp.eval, (hs2_regM .x20 (by decide)).trans hs4, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC0Mid.res, RegFile.get, E.eval, BinOp.eval, (hs2_regM .x21 (by decide)).trans hs5, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC0Mid.res, RegFile.get, E.eval, BinOp.eval, (hs2_regM .x18 (by decide)).trans hs2, BitVec.add_zero]
    · simp only [SymState.toState_getReg, wuSymC0Mid.res, RegFile.get, E.eval, BinOp.eval, hs2_a1, BitVec.add_zero]
  -- Phase 4: jal unrank_half0 at w156 -> opaque s4 at w157
  have hs3_regM : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16] sM s3 :=
    hs2_regM.trans hs3_reg (by decide) (by decide)
  have hs3_memM : ∀ a, s3.getMem a = sM.getMem a := fun a => (hs3_mem a).trans (hs2_memM a)
  obtain ⟨stH0A, cyH0A, s4, hstH0A_le, hcyH0A_le, hstH0A, hs4_pc, hs4_reg, hs4_mem_out, hs4_wr⟩ :
      ∃ stH0A cyH0A s4, stH0A ≤ 3 + 14 * H + 7 * sA ∧ cyH0A ≤ 3 + 17 * H + 7 * sA ∧
        Steps image s3 (1 + stH0A) (1 + cyH0A) s4 ∧
        s4.pc = base + BitVec.ofNat 64 (4 * 157) ∧
        RegsPreserved (unrankHalfClob ++ [.x1]) s3 s4 ∧
        MemEqOutside [(0x1300, 0x1318)] s3 s4 ∧
        (∀ i < H, s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = BitVec.ofNat 8 (uA.getD i 0)) := by
    have hf : fetch image s3 = some (.base (.JAL .x1 (-848#21))) := by
      rw [CodeAt.fetch_at hcode 156 _ hjal156 s3 hs3_pc, decode_jal_ra_m848]
    have hjal := Steps.of_jal_ra hf
    have hret : s3.pc + 4#64 = base + BitVec.ofNat 64 (4 * 157) := by rw [hs3_pc, BitVec.add_assoc]; rfl
    have htgt : s3.pc + signExtend21 (-848#21) = base - 224#64 := by rw [hs3_pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]; congr 1
    rw [hret, htgt] at hjal
    set s3' := (s3.setReg .x1 (base + BitVec.ofNat 64 (4 * 157))).setPC (base - 224#64)
    have hdp3' : WotsDpTableAt g s3' := hdp.of_getMem_eq fun a _ _ => by
      dsimp only [s3']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs3_memM]
    have houtA : OutBufOk ADDR_DIGITS H := ⟨by decide, by rw [show ADDR_DIGITS.toNat = 0x1300 by decide]; omega⟩
    obtain ⟨st0, cy0, s4, hst0_le, hcy0_le, hst0, hs4_pc', hs4_reg', hs4_mem', _, hs4_wr'⟩ :=
      unrankHalf0_spec hcodeH0 g H sA q le_rfl hsA hq_lt ADDR_DIGITS houtA s3' rfl hdp3'
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x10 _ (by decide)]; exact hs3_a0)
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x11 _ (by decide)]; exact hs3_a1)
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x12 _ (by decide)]; exact hs3_a2)
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x13 _ (by decide)]; exact hs3_a3)
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x14 _ (by decide)]; exact hs3_a4)
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x15 _ (by decide)]; exact hs3_a5)
        (by dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 .x16 _ (by decide)]; exact hs3_a6)
    have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 157) := by
      rw [hs4_pc']; dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_pc_align_even hcode.2.1 157 (by omega)
    refine ⟨st0, cy0, s4, hst0_le, hcy0_le, hjal.trans hst0, hs4_pc, ?_, ?_, hs4_wr'⟩
    · intro r hr
      have hnc : r ∉ unrankHalfClob := fun h => hr (List.mem_append_left _ h)
      have hne1 : Reg.x1 ≠ r := fun h => hr (List.mem_append_right _ (by simp [h]))
      rw [hs4_reg' r hnc]; dsimp only [s3']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x1 r _ hne1]
    · intro a ha; rw [hs4_mem' a ha]; dsimp only [s3']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- Phase 5: wuBlkC0Post (157..160) -> opaque s5 at w165 (rB < dB0) or w161 (rB ≥ dB0)
  have hs4_s1 : s4.getReg .x9 = BitVec.ofNat 64 rB := (hs4_reg .x9 (by decide)).trans hs3_s1
  have hs4_a7 : s4.getReg .x17 = BitVec.ofNat 64 dB0 := (hs4_reg .x17 (by decide)).trans ((hs3_regM .x17 (by decide)).trans ha7)
  have hult_rB : BitVec.ult (BitVec.ofNat 64 rB) (BitVec.ofNat 64 dB0) = decide (rB < dB0) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hdp4 : WotsDpTableAt g s4 := hdp.of_memEqOutside (fun a ha => (hs4_mem_out a ha).trans (hs3_memM a)) (by
    intro rng hrng; simp at hrng; subst hrng; left; by_cases hg : g = 0 <;> simp [wotsGrpDpBase, hg])
  have hH_tn : (ADDR_DIGITS + BitVec.ofNat 64 H).toNat = 0x1300 + H := by
    rw [BitVec.toNat_add, show ADDR_DIGITS.toNat = 0x1300 by decide, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have houtB : OutBufOk (ADDR_DIGITS + BitVec.ofNat 64 H) H := ⟨by omega, by omega⟩
  have huA_p := unrankHalf0_getD_props (w := w) (b := b) (H := H) (u := sA) (r := q) hq_lt
  have hstPost := symRun_reloc wuSymC0Post wuIndepC0Post hsubPost s4 hs4_pc trivial
  set s5 := wuSymC0Post.res.st.toState s4 (wuSymC0Post.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 157) - 0x1000#64))
  have hs5_reg : RegsPreserved [.x10, .x11, .x13] s4 s5 := SymState.regsPreserved wuPresC0Post s4 _
  have hs5_mem : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil wuMemNilC0Post s4 _
  have hs5_a0 : s5.getReg .x10 = BitVec.ofNat 64 H := by
    simp only [s5, SymState.toState_getReg, wuSymC0Post.res, RegFile.get, E.eval, BinOp.eval,
      (hs4_reg .x8 (by decide)).trans ((hs3_regM .x8 (by decide)).trans hs0), BitVec.add_zero]
  have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 sB := by
    simp only [s5, SymState.toState_getReg, wuSymC0Post.res, RegFile.get, E.eval, BinOp.eval,
      (hs4_reg .x22 (by decide)).trans ((hs3_regM .x22 (by decide)).trans hs6), BitVec.add_zero]
  have hs5_a3 : s5.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 H := by
    simp only [s5, SymState.toState_getReg, wuSymC0Post.res, RegFile.get, E.eval, BinOp.eval,
      (hs4_reg .x19 (by decide)).trans ((hs3_regM .x19 (by decide)).trans hs3),
      (hs4_reg .x8 (by decide)).trans ((hs3_regM .x8 (by decide)).trans hs0)]
  by_cases hrB_lt_dB0 : rB < dB0
  · -- Sub-branch wu_c00 (w165..167): both halves have no `b` -> step1Idx = 0
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 165) := by
      simp only [s5, SymState.toState_pc, wuSymC0Post.res, E.eval, BinOp.eval, CmpOp.eval,
        hs4_s1, hs4_a7, hult_rB, hrB_lt_dB0, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 157)) 32#64
    have hst00Pre := symRun_reloc wuSymC00Pre wuIndepC00Pre hsub00Pre s5 hs5_pc trivial
    set s6 := wuSymC00Pre.res.st.toState s5 (wuSymC00Pre.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 165) - 0x1000#64))
    have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 166) := by
      simp only [s6, SymState.toState_pc, wuSymC00Pre.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 165)) 4#64
    have hs6_reg : RegsPreserved [.x12] s5 s6 := SymState.regsPreserved wuPresC00Pre s5 _
    have hs6_mem : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil wuMemNilC00Pre s5 _
    have hs6_a2 : s6.getReg .x12 = BitVec.ofNat 64 rB := by
      simp only [s6, SymState.toState_getReg, wuSymC00Pre.res, RegFile.get, E.eval, BinOp.eval,
        (hs5_reg .x9 (by decide)).trans hs4_s1, BitVec.add_zero]
    have hf : fetch image s6 = some (.base (.JAL .x1 (-888#21))) := by
      rw [CodeAt.fetch_at hcode 166 _ hjal166 s6 hs6_pc, decode_jal_ra_m888]
    have hjal := Steps.of_jal_ra hf
    have hret : s6.pc + 4#64 = base + BitVec.ofNat 64 (4 * 167) := by rw [hs6_pc, BitVec.add_assoc]; rfl
    have htgt : s6.pc + signExtend21 (-888#21) = base - 224#64 := by rw [hs6_pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]; congr 1
    rw [hret, htgt] at hjal
    set s6' := (s6.setReg .x1 (base + BitVec.ofNat 64 (4 * 167))).setPC (base - 224#64)
    have hdp6' : WotsDpTableAt g s6' := hdp4.of_getMem_eq fun a _ _ => by
      dsimp only [s6']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs6_mem, hs5_mem]
    obtain ⟨st0B, cy0B, s7, hst0B_le, hcy0B_le, hst0B, hs7_pc', hs7_reg', hs7_mem', hs7_bo', hs7_wr'⟩ :=
      unrankHalf0_spec hcodeH0 g H sB rB le_rfl (by omega) hrB_lt_dB0 (ADDR_DIGITS + BitVec.ofNat 64 H) houtB s6' rfl hdp6'
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x10 _ (by decide)]; exact (hs6_reg .x10 (by decide)).trans hs5_a0)
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x11 _ (by decide)]; exact (hs6_reg .x11 (by decide)).trans hs5_a1)
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x12 _ (by decide)]; exact hs6_a2)
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x13 _ (by decide)]; exact (hs6_reg .x13 (by decide)).trans hs5_a3)
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x14 _ (by decide)]
            exact (hs6_reg .x14 (by decide)).trans ((hs5_reg .x14 (by decide)).trans ((hs4_reg .x14 (by decide)).trans hs3_a4)))
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x15 _ (by decide)]
            exact (hs6_reg .x15 (by decide)).trans ((hs5_reg .x15 (by decide)).trans ((hs4_reg .x15 (by decide)).trans hs3_a5)))
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x16 _ (by decide)]
            exact (hs6_reg .x16 (by decide)).trans ((hs5_reg .x16 (by decide)).trans ((hs4_reg .x16 (by decide)).trans hs3_a6)))
    have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 167) := by
      rw [hs7_pc']; dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_pc_align_even hcode.2.1 167 (by omega)
    have hst00End := symRun_reloc wuSymC00End wuIndepC00End hsub00End s7 hs7_pc trivial
    set sE := wuSymC00End.res.st.toState s7 (wuSymC00End.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 167) - 0x1000#64))
    have hsE_pc : sE.pc = base + BitVec.ofNat 64 (4 * 168) := by
      simp only [sE, SymState.toState_pc, wuSymC00End.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 167)) 4#64
    have hsE_reg' : RegsPreserved [.x10] s7 sE := SymState.regsPreserved wuPresC00End s7 _
    have hsE_mem7 : ∀ a, sE.getMem a = s7.getMem a := SymState.memEq_of_nil wuMemNilC00End s7 _
    have hsE_a0 : sE.getReg .x10 = BitVec.ofNat 64 0 := by
      simp only [sE, SymState.toState_getReg, wuSymC00End.res, RegFile.get, E.eval, BinOp.eval]
    have huB_eq : uB = unrankHalf0 w b H sB rB := if_pos hrB_lt_dB0
    have huB_p := unrankHalf0_getD_props (w := w) (b := b) (H := H) (u := sB) (r := rB) hrB_lt_dB0
    have hstep1 : step1Idx l (Carry1.listToWotsDigits (uA ++ uB)) = 0 := by
      rw [huB_eq]
      exact step1Idx_of_no_b hl huA_p.1 (fun i hi => (huA_p.2 i hi).1) (fun i hi => (huA_p.2 i hi).2)
        (fun i hi => (huB_p.2 i hi).1) (fun i hi => (huB_p.2 i hi).2)
    have hstPost4 : Steps image s4 4 4 s5 := Steps.of_eq hstPost rfl rfl
    have hst00Pre1 : Steps image s5 1 1 s6 := Steps.of_eq hst00Pre rfl rfl
    have hst00End1 : Steps image s7 1 1 sE := Steps.of_eq hst00End rfl rfl
    have hstAll := ((((((hst1.trans hstDm).trans hst3).trans hstH0A).trans hstPost4).trans
      hst00Pre1).trans (hjal.trans hst0B)).trans hst00End1
    have hsAB : sA + sB = V := by omega
    refine ⟨2 + (1 + stDm) + 9 + (1 + stH0A) + 4 + 1 + (1 + st0B) + 1,
            2 + (1 + cyDm) + 9 + (1 + cyH0A) + 4 + 1 + (1 + cy0B) + 1, sE,
      by change _ ≤ 712 + 40 * H + 7 * V; omega,
      by change _ ≤ 712 + 40 * H + 7 * V; omega,
      Steps.of_eq hstAll (by omega) (by omega), hsE_pc, by rw [hstep1]; exact hsE_a0, ?_, ?_, ?_⟩
    · intro r hr
      have h1 : r ∉ ([.x10] : List Reg) := fun h => hr (by simp at h; subst h; decide)
      have hnc : r ∉ unrankHalfClob := by cases r <;> first | exact absurd hr (by decide) | decide
      have hne1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
      have h2 : r ∉ (unrankHalfClob ++ [.x1]) := by cases r <;> first | exact absurd hr (by decide) | decide
      have h3 : r ∉ ([.x12] : List Reg) := fun h => hr (by simp at h; subst h; decide)
      have h4 : r ∉ ([.x10, .x11, .x13] : List Reg) := by cases r <;> first | exact absurd hr (by decide) | decide
      have h5 : r ∉ ([.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16] : List Reg) := by
        cases r <;> first | exact absurd hr (by decide) | decide
      rw [hsE_reg' r h1, hs7_reg' r hnc]; dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 r _ hne1]
      rw [hs6_reg r h3, hs5_reg r h4, hs4_reg r h2, hs3_regM r h5]
    · intro a ha
      have h1 := ha (0x1300, 0x1318) (by simp)
      rw [hsE_mem7, hs7_mem' a (by intro r hr; simp at hr; subst hr; exact h1)]
      dsimp only [s6']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs6_mem, hs5_mem,
        hs4_mem_out a (by intro r hr; simp at hr; subst hr; exact h1), hs3_memM]
    · intro i hi
      rw [list_append_getD huA_p.1]
      by_cases hlt : i < H
      · rw [if_pos hlt]
        have hi_tn : (ADDR_DIGITS + BitVec.ofNat 64 i).toNat = 0x1300 + i := by
          rw [BitVec.toNat_add, show ADDR_DIGITS.toNat = 0x1300 by decide, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hbyteE : sE.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
          simp only [MachineState.getByte, hsE_mem7]
        rw [hbyteE, hs7_bo' _ (by omega)]
        have hbyte6 : s6'.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
          dsimp only [MachineState.getByte, s6']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs6_mem, hs5_mem]
        rw [hbyte6]; exact hs4_wr i hlt
      · rw [if_neg hlt, if_pos hrB_lt_dB0]
        have haddr : ADDR_DIGITS + BitVec.ofNat 64 i = (ADDR_DIGITS + BitVec.ofNat 64 H) + BitVec.ofNat 64 (i - H) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
        have hbyteE : sE.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
          simp only [MachineState.getByte, hsE_mem7]
        rw [hbyteE, haddr]; exact hs7_wr' (i - H) (by omega)
  · -- Sub-branch wu_c01 (w161..164): uB = unrankHalf1 w b H sB (rB - dB0), step1Idx = H + pB
    have hrB_sub_lt : rB - dB0 < dp1H w b H sB := by omega
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 161) := by
      simp only [s5, SymState.toState_pc, wuSymC0Post.res, E.eval, BinOp.eval, CmpOp.eval,
        hs4_s1, hs4_a7, hult_rB, hrB_lt_dB0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 157)) 16#64
    have hstSub := symRun_reloc wuSymC0Sub wuIndepC0Sub hsubSub s5 hs5_pc trivial
    set s6 := wuSymC0Sub.res.st.toState s5 (wuSymC0Sub.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 161) - 0x1000#64))
    have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 162) := by
      simp only [s6, SymState.toState_pc, wuSymC0Sub.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 161)) 4#64
    have hs6_reg : RegsPreserved [.x12] s5 s6 := SymState.regsPreserved wuPresC0Sub s5 _
    have hs6_mem : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil wuMemNilC0Sub s5 _
    have hs6_a2 : s6.getReg .x12 = BitVec.ofNat 64 (rB - dB0) := by
      simp only [s6, SymState.toState_getReg, wuSymC0Sub.res, RegFile.get, E.eval, BinOp.eval,
        (hs5_reg .x9 (by decide)).trans hs4_s1, (hs5_reg .x17 (by decide)).trans hs4_a7]
      exact bv_ofNat_sub_nat (by omega)
    have hf : fetch image s6 = some (.base (.JAL .x1 (-792#21))) := by
      rw [CodeAt.fetch_at hcode 162 _ hjal162 s6 hs6_pc, decode_jal_ra_m792]
    have hjal := Steps.of_jal_ra hf
    have hret : s6.pc + 4#64 = base + BitVec.ofNat 64 (4 * 163) := by rw [hs6_pc, BitVec.add_assoc]; rfl
    have htgt : s6.pc + signExtend21 (-792#21) = base - 144#64 := by rw [hs6_pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]; congr 1
    rw [hret, htgt] at hjal
    set s6' := (s6.setReg .x1 (base + BitVec.ofNat 64 (4 * 163))).setPC (base - 144#64)
    have hcode0' : CodeAt image ((base - 144#64) - 80#64) unrankHalf0Code := by
      rwa [show (base - 144#64) - 80#64 = base - 224#64 by rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; congr 1]
    have hdp6' : WotsDpTableAt g s6' := hdp4.of_getMem_eq fun a _ _ => by
      dsimp only [s6']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs6_mem, hs5_mem]
    have hsp6' : s6'.getReg .x2 = sp' := by
      dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x2 _ (by decide)]
      exact (hs6_reg .x2 (by decide)).trans ((hs5_reg .x2 (by decide)).trans ((hs4_reg .x2 (by decide)).trans (hs3_regM .x2 (by decide))))
    set pB := (rB - dB0) / dpCnt w b (H - 1) 0 (sB - b)
    obtain ⟨st1B, cy1B, s7, hst1B_le, hcy1B_le, hst1B, hs7_pc', hs7_a0', hs7_reg', hs7_mem', hs7_bo', hs7_wr'⟩ :=
      unrankHalf1_spec hcodeH1 hcode0' g sB (rB - dB0) (by omega) hrB_sub_lt (ADDR_DIGITS + BitVec.ofNat 64 H) houtB s6' rfl hdp6' (by rw [hsp6']; exact ⟨hsp'.1, hsp'.2.1, hsp'.2.2⟩)
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x10 _ (by decide)]; exact (hs6_reg .x10 (by decide)).trans hs5_a0)
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x11 _ (by decide)]; exact (hs6_reg .x11 (by decide)).trans hs5_a1)
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x12 _ (by decide)]; exact hs6_a2)
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x13 _ (by decide)]; exact (hs6_reg .x13 (by decide)).trans hs5_a3)
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x14 _ (by decide)]
            exact (hs6_reg .x14 (by decide)).trans ((hs5_reg .x14 (by decide)).trans ((hs4_reg .x14 (by decide)).trans hs3_a4)))
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x15 _ (by decide)]
            exact (hs6_reg .x15 (by decide)).trans ((hs5_reg .x15 (by decide)).trans ((hs4_reg .x15 (by decide)).trans hs3_a5)))
        (by dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x16 _ (by decide)]
            exact (hs6_reg .x16 (by decide)).trans ((hs5_reg .x16 (by decide)).trans ((hs4_reg .x16 (by decide)).trans hs3_a6)))
    have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 163) := by
      rw [hs7_pc']; dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_pc_align_even hcode.2.1 163 (by omega)
    have hstEnd := symRun_reloc wuSymC0End wuIndepC0End hsubEnd s7 hs7_pc trivial
    set sE := wuSymC0End.res.st.toState s7 (wuSymC0End.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 163) - 0x1000#64))
    have hsE_pc : sE.pc = base + BitVec.ofNat 64 (4 * 168) := by
      simp only [sE, SymState.toState_pc, wuSymC0End.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 163)) 20#64
    have hsE_reg' : RegsPreserved [.x10] s7 sE := SymState.regsPreserved wuPresC0End s7 _
    have hsE_mem7 : ∀ a, sE.getMem a = s7.getMem a := SymState.memEq_of_nil wuMemNilC0End s7 _
    have hs7_s0 : s7.getReg .x8 = BitVec.ofNat 64 H := by
      rw [hs7_reg' .x8 (by decide)]; dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x8 _ (by decide)]
      exact (hs6_reg .x8 (by decide)).trans ((hs5_reg .x8 (by decide)).trans ((hs4_reg .x8 (by decide)).trans ((hs3_regM .x8 (by decide)).trans hs0)))
    have hsE_a0 : sE.getReg .x10 = BitVec.ofNat 64 (H + pB) := by
      simp only [sE, SymState.toState_getReg, wuSymC0End.res, RegFile.get, E.eval, BinOp.eval, hs7_a0', hs7_s0]
      rw [← BitVec.ofNat_add, Nat.add_comm]
    have huB_eq : uB = unrankHalf1 w b H sB (rB - dB0) := if_neg hrB_lt_dB0
    have huB_p := unrankHalf1_getD_b hgeom.2.2.1 hgeom.1 hrB_sub_lt
    have hstep1 : step1Idx l (Carry1.listToWotsDigits (uA ++ uB)) = H + pB := by
      rw [huB_eq]
      exact step1Idx_of_right_b hl huA_p.1 (fun i hi => (huA_p.2 i hi).1) (fun i hi => (huA_p.2 i hi).2)
        huB_p.2.2.1 huB_p.1 huB_p.2.2.2.1 huB_p.2.2.2.2
    have hstPost4 : Steps image s4 4 4 s5 := Steps.of_eq hstPost rfl rfl
    have hstSub1 : Steps image s5 1 1 s6 := Steps.of_eq hstSub rfl rfl
    have hstEnd2 : Steps image s7 2 2 sE := Steps.of_eq hstEnd rfl rfl
    have hstAll := ((((((hst1.trans hstDm).trans hst3).trans hstH0A).trans hstPost4).trans
      hstSub1).trans (hjal.trans hst1B)).trans hstEnd2
    have hst1B' : st1B ≤ 28 + 20 * H + 7 * sB := by
      have hH2 : 2 ≤ H := hgeom.1; have hsub : sB - b ≤ sB := Nat.sub_le _ _
      change st1B ≤ 34 + 20 * (H - 1) + 7 * (sB - b) at hst1B_le; omega
    have hcy1B' : cy1B ≤ 37 + 23 * H + 7 * sB := by
      have hH2 : 2 ≤ H := hgeom.1; have hsub : sB - b ≤ sB := Nat.sub_le _ _
      change cy1B ≤ 43 + 23 * (H - 1) + 7 * (sB - b) at hcy1B_le; omega
    have hsAB : sA + sB = V := by omega
    refine ⟨2 + (1 + stDm) + 9 + (1 + stH0A) + 4 + 1 + (1 + st1B) + 2,
            2 + (1 + cyDm) + 9 + (1 + cyH0A) + 4 + 1 + (1 + cy1B) + 2, sE,
      by change _ ≤ 712 + 40 * H + 7 * V; omega,
      by change _ ≤ 712 + 40 * H + 7 * V; omega,
      Steps.of_eq hstAll (by omega) (by omega), hsE_pc, by rw [hstep1]; exact hsE_a0, ?_, ?_, ?_⟩
    · intro r hr
      have h1 : r ∉ ([.x10] : List Reg) := fun h => hr (by simp at h; subst h; decide)
      have hnc : r ∉ unrankHalfClob := by cases r <;> first | exact absurd hr (by decide) | decide
      have hne1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
      have h2 : r ∉ (unrankHalfClob ++ [.x1]) := by cases r <;> first | exact absurd hr (by decide) | decide
      have h3 : r ∉ ([.x12] : List Reg) := fun h => hr (by simp at h; subst h; decide)
      have h4 : r ∉ ([.x10, .x11, .x13] : List Reg) := by cases r <;> first | exact absurd hr (by decide) | decide
      have h5 : r ∉ ([.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16] : List Reg) := by
        cases r <;> first | exact absurd hr (by decide) | decide
      rw [hsE_reg' r h1, hs7_reg' r hnc]; dsimp only [s6']; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 r _ hne1]
      rw [hs6_reg r h3, hs5_reg r h4, hs4_reg r h2, hs3_regM r h5]
    · intro a ha
      have h1 := ha (0x1300, 0x1318) (by simp)
      rw [hsp6'] at hs7_mem'
      rw [hsE_mem7, hs7_mem' a ha]
      dsimp only [s6']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs6_mem, hs5_mem,
        hs4_mem_out a (by intro r hr; simp at hr; subst hr; exact h1), hs3_memM]
    · intro i hi
      rw [list_append_getD huA_p.1]
      by_cases hlt : i < H
      · rw [if_pos hlt]
        have hi_tn : (ADDR_DIGITS + BitVec.ofNat 64 i).toNat = 0x1300 + i := by
          rw [BitVec.toNat_add, show ADDR_DIGITS.toNat = 0x1300 by decide, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hbyteE : sE.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
          simp only [MachineState.getByte, hsE_mem7]
        rw [hbyteE, hs7_bo' _ (by omega) (by omega) (by omega)]
        have hbyte6 : s6'.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
          dsimp only [MachineState.getByte, s6']; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs6_mem, hs5_mem]
        rw [hbyte6]; exact hs4_wr i hlt
      · rw [if_neg hlt, if_neg hrB_lt_dB0]
        have haddr : ADDR_DIGITS + BitVec.ofNat 64 i = (ADDR_DIGITS + BitVec.ofNat 64 H) + BitVec.ofNat 64 (i - H) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
        have hbyteE : sE.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
          simp only [MachineState.getByte, hsE_mem7]
        rw [hbyteE, haddr]; exact hs7_wr' (i - H) (by omega)

/-! ### Modular phases for `wots_unrank`: Prologue (`0..8`), Find-`sA` (`9..90`), Have-`sA` (`91..117`) -/

private theorem wu_phase_prol {image : Image} {base : Word}
    (hcode : CodeAt image base wotsUnrankCode)
    (s : MachineState) (hpc : s.pc = base) (hsp : SpWotsUnrankOk (s.getReg .x2)) :
    let sp := s.getReg .x2
    ∃ s1, Steps image s 9 9 s1 ∧
      s1.pc = base + BitVec.ofNat 64 (4 * 9) ∧
      s1.getReg .x2 = sp + 0xffffffffffffffc0#64 ∧
      RegsPreserved [.x2] s s1 ∧
      MemEqOutside [(sp.toNat - 64, sp.toNat)] s s1 ∧
      (s1.getMem (sp - 64#64) = s.getReg .x1 ∧
       s1.getMem (sp - 56#64) = s.getReg .x8 ∧
       s1.getMem (sp - 48#64) = s.getReg .x9 ∧
       s1.getMem (sp - 40#64) = s.getReg .x18 ∧
       s1.getMem (sp - 32#64) = s.getReg .x19 ∧
       s1.getMem (sp - 24#64) = s.getReg .x20 ∧
       s1.getMem (sp - 16#64) = s.getReg .x21 ∧
       s1.getMem (sp - 8#64)  = s.getReg .x22) := by
  set sp := s.getReg .x2
  have hsubProl : CodeAt image base wuBlkProl := by simpa [wuBlkProl] using CodeAt.sub hcode 0 9 (by decide)
  have hs8  : s.getReg .x2 + 18446744073709551608#64 = sp - 8#64  := by rw [BitVec.sub_eq_add_neg]; congr 1
  have hs16 : s.getReg .x2 + 18446744073709551600#64 = sp - 16#64 := by rw [BitVec.sub_eq_add_neg]; congr 1
  have hs24 : s.getReg .x2 + 18446744073709551592#64 = sp - 24#64 := by rw [BitVec.sub_eq_add_neg]; congr 1
  have hs32 : s.getReg .x2 + 18446744073709551584#64 = sp - 32#64 := by rw [BitVec.sub_eq_add_neg]; congr 1
  have hs40 : s.getReg .x2 + 18446744073709551576#64 = sp - 40#64 := by rw [BitVec.sub_eq_add_neg]; congr 1
  have hs48 : s.getReg .x2 + 18446744073709551568#64 = sp - 48#64 := by rw [BitVec.sub_eq_add_neg]; congr 1
  have hs56 : s.getReg .x2 + 18446744073709551560#64 = sp - 56#64 := by rw [BitVec.sub_eq_add_neg]; congr 1
  have hs64 : s.getReg .x2 + 18446744073709551552#64 = sp - 64#64 := by rw [BitVec.sub_eq_add_neg]; congr 1
  have hsp_v : ∀ k ≤ 64, k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk hk8; apply accessValid_of_nat _ 8
    · rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; have := hsp.1; have := hsp.2.1; unfold SEL_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; have := hsp.1; have := hsp.2.2; omega
  have hobl : wuSymProl.res.obligs s := by
    simp only [Result.obligs, wuSymProl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, and_true, true_and, hs8, hs16, hs24, hs32, hs40, hs48, hs56, hs64]
    exact ⟨hsp_v 8 (by omega) (by omega), hsp_v 16 (by omega) (by omega), hsp_v 24 (by omega) (by omega),
           hsp_v 32 (by omega) (by omega), hsp_v 40 (by omega) (by omega), hsp_v 48 (by omega) (by omega),
           hsp_v 56 (by omega) (by omega), hsp_v 64 (by omega) (by omega)⟩
  have hst := symRun_reloc wuSymProl wuIndepProl hsubProl s hpc hobl
  have hsub_inj : ∀ a b : Word, (sp - a = sp - b) ↔ a = b := by
    intro a b
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h1 := congrArg (fun x => sp - x) h
    have hc : ∀ x : Word, sp - (sp - x) = x := fun x => by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.neg_neg, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]
    simpa only [hc] using h1
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, SymState.regsPreserved wuPresProl s _, ?_, ?_⟩
  · simp only [SymState.toState_pc, wuSymProl.res, E.eval, BinOp.eval, CmpOp.eval]
    have hpc0 : base + 0#64 = base := BitVec.add_zero base
    have h := bv_reloc_pc base 0#64 36#64
    rw [hpc0] at h; exact h
  · simp only [SymState.toState_getReg, wuSymProl.res, RegFile.get, E.eval, BinOp.eval]; rfl
  · intro a ha
    have ha1 := ha (sp.toNat - 64, sp.toNat) (by simp)
    have hna : ∀ k : Nat, 8 ≤ k → k ≤ 64 → a ≠ sp - BitVec.ofNat 64 k := by
      intro k hk1 hk2 heq; subst heq; rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)] at ha1
      have := hsp.1; omega
    simp only [SymState.toState_getMem, wuSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero,
      hs8, hs16, hs24, hs32, hs40, hs48, hs56, hs64,
      hna 8 (by omega) (by omega), hna 16 (by omega) (by omega), hna 24 (by omega) (by omega),
      hna 32 (by omega) (by omega), hna 40 (by omega) (by omega), hna 48 (by omega) (by omega),
      hna 56 (by omega) (by omega), hna 64 (by omega) (by omega), ↓reduceIte]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [SymState.toState_getMem, wuSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero,
         hs8, hs16, hs24, hs32, hs40, hs48, hs56, hs64, hsub_inj]
       simp)

private theorem wu_phase_find_sa {image : Image} {base : Word}
    (hcode : CodeAt image base wotsUnrankCode)
    (l rank : Nat) (hl : l < 4) (hrank : rank < N_HTX l)
    (s1 : MachineState) (hpc : s1.pc = base + BitVec.ofNat 64 (4 * 9))
    (hdp1 : WotsDpTableAt (wotsGrpOfLayer l) s1)
    (hmNlo1 : s1.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 32#64) = BitVec.ofNat 64 (N_HTX l % 2 ^ 64))
    (hmNhi1 : s1.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64))
    (ha0 : s1.getReg .x10 = BitVec.ofNat 64 l)
    (ha1 : s1.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64))
    (ha2 : s1.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64)) :
    let g := wotsGrpOfLayer l
    let w := wotsGrpW g; let b := wotsGrpB g; let H := wotsGrpH g; let V := wotsGrpV g
    ∃ st cy s5 sA rem,
      st ≤ 168 ∧ cy ≤ 168 ∧
      Steps image s1 st cy s5 ∧
      s5.pc = base + BitVec.ofNat 64 (4 * 91) ∧
      sA ≤ V ∧ mitmFindSA w b H V rank 0 = (sA, rem) ∧ rem < mitmCnt w b H V sA ∧
      s5.getReg .x5 = BitVec.ofNat 64 sA ∧
      s5.getReg .x8 = BitVec.ofNat 64 H ∧
      s5.getReg .x9 = BitVec.ofNat 64 V ∧
      s5.getReg .x11 = BitVec.ofNat 64 (rem % 2 ^ 64) ∧
      s5.getReg .x12 = BitVec.ofNat 64 (rem / 2 ^ 64) ∧
      s5.getReg .x18 = BitVec.ofNat 64 w ∧
      s5.getReg .x19 = ADDR_DIGITS ∧
      s5.getReg .x20 = BitVec.ofNat 64 (wotsGrpDpPtr g) ∧
      s5.getReg .x21 = BitVec.ofNat 64 (wotsGrpStride g) ∧
      RegsPreserved (wotsUnrankClob ++ [.x8, .x9, .x18, .x19, .x20, .x21, .x22]) s1 s5 ∧
      (∀ a, s5.getMem a = s1.getMem a) := by
  set g := wotsGrpOfLayer l
  set w := wotsGrpW g; set b := wotsGrpB g; set H := wotsGrpH g; set V := wotsGrpV g
  set dpPtr := wotsGrpDpPtr g; set stride := wotsGrpStride g
  set nHalf := wotsGrpNHalf g; set prefBase := wotsGrpPrefBase g
  have hlp := wotsLayerParams l hl
  have hgeom : nHalf ≤ 265 ∧ V + 1 - nHalf ≤ nHalf ∧ 1 ≤ nHalf ∧ nHalf ≤ V + 1 ∧
      prefBase % 8 = 0 ∧ prefBase + 16 * nHalf + 16 ≤ 0x60000 := by
    by_cases hg : g = 0 <;> simp [V, nHalf, prefBase, wotsGrpV, wotsGrpNHalf, wotsGrpPrefBase, hg]
  have hN128 : N_HTX l < 2 ^ 128 := hlp.2.2.2.2.2.2.2
  have hNlo_pos : 0 < N_HTX l % 2 ^ 64 := hlp.2.2.2.2.2.2.1
  have hrank128 : rank < 2 ^ 128 := lt_trans hrank hN128
  have hsubHdr     : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) wuBlkHdr     := CodeAt.sub hcode 9 10 (by decide)
  have hsubG0      : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) wuBlkG0     := CodeAt.sub hcode 19 10 (by decide)
  have hsubG1      : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) wuBlkG1     := CodeAt.sub hcode 29 8 (by decide)
  have hsubSym0    : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) wuBlkSym0   := CodeAt.sub hcode 37 6 (by decide)
  have hsubSym1    : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) wuBlkSym1   := CodeAt.sub hcode 43 1 (by decide)
  have hsubSym2    : CodeAt image (base + BitVec.ofNat 64 (4 * 44)) wuBlkSym2   := CodeAt.sub hcode 44 1 (by decide)
  have hsubMkBack  : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) wuBlkMkBack := CodeAt.sub hcode 45 6 (by decide)
  have hsubBsInit  : CodeAt image (base + BitVec.ofNat 64 (4 * 51)) wuBlkBsInit := CodeAt.sub hcode 51 2 (by decide)
  have hsubBs0     : CodeAt image (base + BitVec.ofNat 64 (4 * 53)) wuBlkBs0    := CodeAt.sub hcode 53 1 (by decide)
  have hsubBs1     : CodeAt image (base + BitVec.ofNat 64 (4 * 54)) wuBlkBs1    := CodeAt.sub hcode 54 7 (by decide)
  have hsubBs2     : CodeAt image (base + BitVec.ofNat 64 (4 * 61)) wuBlkBs2    := CodeAt.sub hcode 61 1 (by decide)
  have hsubBs3     : CodeAt image (base + BitVec.ofNat 64 (4 * 62)) wuBlkBs3    := CodeAt.sub hcode 62 2 (by decide)
  have hsubBsLo    : CodeAt image (base + BitVec.ofNat 64 (4 * 64)) wuBlkBsLo   := CodeAt.sub hcode 64 2 (by decide)
  have hsubBsHi    : CodeAt image (base + BitVec.ofNat 64 (4 * 66)) wuBlkBsHi   := CodeAt.sub hcode 66 2 (by decide)
  have hsubBsDone  : CodeAt image (base + BitVec.ofNat 64 (4 * 68)) wuBlkBsDone := CodeAt.sub hcode 68 1 (by decide)
  have hsubFront   : CodeAt image (base + BitVec.ofNat 64 (4 * 69)) wuBlkFront  := CodeAt.sub hcode 69 9 (by decide)
  have hsubFixBack : CodeAt image (base + BitVec.ofNat 64 (4 * 78)) wuBlkFixBack := CodeAt.sub hcode 78 13 (by decide)
  -- Sub-phase A: Header + Group constants (words 9..36) -> opaque s2 at w37
  obtain ⟨st2, cy2, s2, hst2_le, hcy2_le, hst2, hs2_pc, hs2_a4, hs2_a5, hs2_s0, hs2_s1, hs2_s2, hs2_s3, hs2_s4, hs2_s5, hs2_s6, hs2_t5, hs2_reg, hs2_mem⟩ :
      ∃ st2 cy2 s2, st2 ≤ 20 ∧ cy2 ≤ 20 ∧ Steps image s1 st2 cy2 s2 ∧
        s2.pc = base + BitVec.ofNat 64 (4 * 37) ∧
        s2.getReg .x14 = BitVec.ofNat 64 (N_HTX l % 2 ^ 64) ∧
        s2.getReg .x15 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
        s2.getReg .x8  = BitVec.ofNat 64 H ∧
        s2.getReg .x9  = BitVec.ofNat 64 V ∧
        s2.getReg .x18 = BitVec.ofNat 64 w ∧
        s2.getReg .x19 = ADDR_DIGITS ∧
        s2.getReg .x20 = BitVec.ofNat 64 dpPtr ∧
        s2.getReg .x21 = BitVec.ofNat 64 stride ∧
        s2.getReg .x22 = BitVec.ofNat 64 nHalf ∧
        s2.getReg .x30 = BitVec.ofNat 64 prefBase ∧
        RegsPreserved [.x5, .x6, .x8, .x9, .x14, .x15, .x18, .x19, .x20, .x21, .x22, .x30] s1 s2 ∧
        (∀ a, s2.getMem a = s1.getMem a) := by
    have hht32_eq : (BitVec.ofNat 64 l <<< ((7#64 : Word).toNat % 64)) + 11296#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 32#64 := by
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
    have hht40_eq : (BitVec.ofNat 64 l <<< ((7#64 : Word).toNat % 64)) + 11304#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 40#64 := by
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
    have hht32_v : accessValid (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 32#64) 8 = true := by
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
    have hht40_v : accessValid (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 40#64) 8 = true := by
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
    have hoblH : wuSymHdr.res.obligs s1 := by
      simp only [Result.obligs, wuSymHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        ha0, hht32_eq, hht40_eq, hht32_v, hht40_v, and_true, true_and]
    have hstH := symRun_reloc wuSymHdr wuIndepHdr hsubHdr s1 hpc hoblH
    set s1h := wuSymHdr.res.st.toState s1 (wuSymHdr.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
    have hs1h_reg : RegsPreserved [.x5, .x6, .x14, .x15, .x19] s1 s1h := SymState.regsPreserved wuPresHdr s1 _
    have hs1h_mem : ∀ a, s1h.getMem a = s1.getMem a := SymState.memEq_of_nil wuMemNilHdr s1 _
    have hs1h_a4 : s1h.getReg .x14 = BitVec.ofNat 64 (N_HTX l % 2 ^ 64) := by
      simp only [s1h, SymState.toState_getReg, wuSymHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        ha0, hht32_eq, hmNlo1]
    have hs1h_a5 : s1h.getReg .x15 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) := by
      simp only [s1h, SymState.toState_getReg, wuSymHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        ha0, hht40_eq, hmNhi1]
    have hs1h_s3 : s1h.getReg .x19 = ADDR_DIGITS := by
      simp only [s1h, SymState.toState_getReg, wuSymHdr.res, RegFile.get, E.eval, BinOp.eval]; decide
    by_cases hl2 : l < 2
    · have hg0 : g = 0 := by simp [g, wotsGrpOfLayer, hl2]
      have hge_f : (!BitVec.slt (BitVec.ofNat 64 l) 2#64) = false := by
        rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> decide
      have hs1h_pc : s1h.pc = base + BitVec.ofNat 64 (4 * 19) := by
        simp only [s1h, SymState.toState_pc, wuSymHdr.res, E.eval, BinOp.eval, CmpOp.eval, ha0, hge_f, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 40#64
      have hstG := symRun_reloc wuSymG0 wuIndepG0 hsubG0 s1h hs1h_pc trivial
      set s2 := wuSymG0.res.st.toState s1h (wuSymG0.res.pc.eval s1h + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
      have hs2_reg' : RegsPreserved [.x8, .x9, .x18, .x20, .x21, .x22, .x30] s1h s2 := SymState.regsPreserved wuPresG0 s1h _
      refine ⟨20, 20, s2, le_rfl, le_rfl, (Steps.of_eq hstH rfl rfl).trans (Steps.of_eq hstG rfl rfl), ?_,
        (hs2_reg' .x14 (by decide)).trans hs1h_a4, (hs2_reg' .x15 (by decide)).trans hs1h_a5,
        ?_, ?_, ?_, (hs2_reg' .x19 (by decide)).trans hs1h_s3, ?_, ?_, ?_, ?_,
        hs1h_reg.trans hs2_reg' (by decide) (by decide),
        fun a => (SymState.memEq_of_nil wuMemNilG0 s1h _ a).trans (hs1h_mem a)⟩
      · simp only [s2, SymState.toState_pc, wuSymG0.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 72#64
      · simp only [s2, SymState.toState_getReg, wuSymG0.res, RegFile.get, E.eval, BinOp.eval, H, wotsGrpH, hg0]; decide
      · simp only [s2, SymState.toState_getReg, wuSymG0.res, RegFile.get, E.eval, BinOp.eval, V, wotsGrpV, hg0]; decide
      · simp only [s2, SymState.toState_getReg, wuSymG0.res, RegFile.get, E.eval, BinOp.eval, w, wotsGrpW, hg0]; decide
      · simp only [s2, SymState.toState_getReg, wuSymG0.res, RegFile.get, E.eval, BinOp.eval, dpPtr, wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad, hg0]; decide
      · simp only [s2, SymState.toState_getReg, wuSymG0.res, RegFile.get, E.eval, BinOp.eval, stride, wotsGrpStride, hg0]; decide
      · simp only [s2, SymState.toState_getReg, wuSymG0.res, RegFile.get, E.eval, BinOp.eval, nHalf, wotsGrpNHalf, hg0]; decide
      · simp only [s2, SymState.toState_getReg, wuSymG0.res, RegFile.get, E.eval, BinOp.eval, prefBase, wotsGrpPrefBase, hg0]; decide
    · have hg1 : g = 1 := by simp [g, wotsGrpOfLayer, hl2]
      have hge_t : (!BitVec.slt (BitVec.ofNat 64 l) 2#64) = true := by
        rcases (by omega : l = 2 ∨ l = 3) with rfl | rfl <;> decide
      have hs1h_pc : s1h.pc = base + BitVec.ofNat 64 (4 * 29) := by
        simp only [s1h, SymState.toState_pc, wuSymHdr.res, E.eval, BinOp.eval, CmpOp.eval, ha0, hge_t, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 80#64
      have hstG := symRun_reloc wuSymG1 wuIndepG1 hsubG1 s1h hs1h_pc trivial
      set s2 := wuSymG1.res.st.toState s1h (wuSymG1.res.pc.eval s1h + (base + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
      have hs2_reg' : RegsPreserved [.x8, .x9, .x18, .x20, .x21, .x22, .x30] s1h s2 := SymState.regsPreserved wuPresG1 s1h _
      refine ⟨18, 18, s2, by omega, by omega, (Steps.of_eq hstH rfl rfl).trans (Steps.of_eq hstG rfl rfl), ?_,
        (hs2_reg' .x14 (by decide)).trans hs1h_a4, (hs2_reg' .x15 (by decide)).trans hs1h_a5,
        ?_, ?_, ?_, (hs2_reg' .x19 (by decide)).trans hs1h_s3, ?_, ?_, ?_, ?_,
        hs1h_reg.trans hs2_reg' (by decide) (by decide),
        fun a => (SymState.memEq_of_nil wuMemNilG1 s1h _ a).trans (hs1h_mem a)⟩
      · simp only [s2, SymState.toState_pc, wuSymG1.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) 32#64
      · simp only [s2, SymState.toState_getReg, wuSymG1.res, RegFile.get, E.eval, BinOp.eval, H, wotsGrpH, hg1]; decide
      · simp only [s2, SymState.toState_getReg, wuSymG1.res, RegFile.get, E.eval, BinOp.eval, V, wotsGrpV, hg1]; decide
      · simp only [s2, SymState.toState_getReg, wuSymG1.res, RegFile.get, E.eval, BinOp.eval, w, wotsGrpW, hg1]; decide
      · simp only [s2, SymState.toState_getReg, wuSymG1.res, RegFile.get, E.eval, BinOp.eval, dpPtr, wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad, hg1]; decide
      · simp only [s2, SymState.toState_getReg, wuSymG1.res, RegFile.get, E.eval, BinOp.eval, stride, wotsGrpStride, hg1]; decide
      · simp only [s2, SymState.toState_getReg, wuSymG1.res, RegFile.get, E.eval, BinOp.eval, nHalf, wotsGrpNHalf, hg1]; decide
      · simp only [s2, SymState.toState_getReg, wuSymG1.res, RegFile.get, E.eval, BinOp.eval, prefBase, wotsGrpPrefBase, hg1]; decide
  -- Sub-phase B: Symmetry fold + BS init (words 37..52) -> opaque s3 at w53
  have hdp2 : WotsDpTableAt g s2 := hdp1.of_getMem_eq (fun a _ _ => hs2_mem a)
  set pHalf := mitmPref w b H V nHalf
  have hpHalf128 : pHalf < 2 ^ 128 := grp_mitmPref_lt_2_128 g nHalf (by omega)
  set target : Nat := if rank < pHalf then rank else N_HTX l - 1 - rank
  have htarget_lt : target < pHalf := by
    by_cases hlt : rank < pHalf
    · simp [target, hlt]
    · simp only [target, hlt, ↓reduceIte]
      have hsym := mitmPref_symm w b H V nHalf (by omega)
      have hmono := mitmPref_mono w b H V (V + 1 - nHalf) nHalf (by omega)
      have htot : N_HTX l = mitmPref w b H V (V + 1) := hlp.2.2.2.2.2.1
      have hge : mitmPref w b H V nHalf ≤ rank := by dsimp only [pHalf] at hlt; omega
      omega
  have htarget128 : target < 2 ^ 128 := lt_trans htarget_lt hpHalf128
  obtain ⟨st3, cy3, s3, hst3_le, hcy3_le, hst3, hs3_pc, hs3_t0, hs3_t1, hs3_a1, hs3_a2, hs3_a3, hs3_reg, hs3_mem⟩ :
      ∃ st3 cy3 s3, st3 ≤ 16 ∧ cy3 ≤ 16 ∧ Steps image s2 st3 cy3 s3 ∧
        s3.pc = base + BitVec.ofNat 64 (4 * 53) ∧
        s3.getReg .x5 = BitVec.ofNat 64 0 ∧
        s3.getReg .x6 = BitVec.ofNat 64 (nHalf - 1) ∧
        s3.getReg .x11 = BitVec.ofNat 64 (target % 2 ^ 64) ∧
        s3.getReg .x12 = BitVec.ofNat 64 (target / 2 ^ 64) ∧
        s3.getReg .x13 = BitVec.ofNat 64 (if rank < pHalf then 0 else 1) ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x28, .x29, .x31] s2 s3 ∧
        (∀ a, s3.getMem a = s2.getMem a) := by
    have hnH16 : BitVec.ofNat 64 nHalf <<< ((4#64 : Word).toNat % 64) = BitVec.ofNat 64 (16 * nHalf) := by
      rw [show (4#64 : Word).toNat % 64 = 4 by decide]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    have haddr_lo : BitVec.ofNat 64 prefBase + BitVec.ofNat 64 (16 * nHalf) = BitVec.ofNat 64 (prefBase + 16 * nHalf) := by rw [← BitVec.ofNat_add]
    have haddr_hi : BitVec.ofNat 64 (prefBase + 16 * nHalf) + 8#64 = BitVec.ofNat 64 (prefBase + 16 * nHalf + 8) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    have hm_lo : s2.getMem (BitVec.ofNat 64 (prefBase + 16 * nHalf)) = BitVec.ofNat 64 (pHalf % 2 ^ 64) := (hdp2.2.2 nHalf le_rfl).1
    have hm_hi : s2.getMem (BitVec.ofNat 64 (prefBase + 16 * nHalf + 8)) = BitVec.ofNat 64 (pHalf / 2 ^ 64) := (hdp2.2.2 nHalf le_rfl).2
    have hobl0 : wuSymSym0.res.obligs s2 := by
      simp only [Result.obligs, wuSymSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hs2_s6, hs2_t5, hnH16, haddr_lo, haddr_hi, BitVec.add_zero, and_true, true_and]
      exact ⟨accessValid_wbdAddr _ (by omega) (by omega), accessValid_wbdAddr _ (by omega) (by omega)⟩
    have hst0 := symRun_reloc wuSymSym0 wuIndepSym0 hsubSym0 s2 hs2_pc hobl0
    set s2a := wuSymSym0.res.st.toState s2 (wuSymSym0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 37) - 0x1000#64))
    have hs2a_reg : RegsPreserved [.x13, .x28, .x29, .x31] s2 s2a := SymState.regsPreserved wuPresSym0 s2 _
    have hs2a_mem : ∀ a, s2a.getMem a = s2.getMem a := SymState.memEq_of_nil wuMemNilSym0 s2 _
    have hs2_a1 : s2.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) := (hs2_reg .x11 (by decide)).trans ha1
    have hs2_a2 : s2.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) := (hs2_reg .x12 (by decide)).trans ha2
    have hs2a_a3 : s2a.getReg .x13 = BitVec.ofNat 64 0 := by
      simp only [s2a, SymState.toState_getReg, wuSymSym0.res, RegFile.get, E.eval, BinOp.eval]
    have hs2a_t4 : s2a.getReg .x29 = BitVec.ofNat 64 (pHalf % 2 ^ 64) := by
      simp only [s2a, SymState.toState_getReg, wuSymSym0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs2_s6, hs2_t5, hnH16, haddr_lo, BitVec.add_zero, hm_lo]
    have hs2a_t6 : s2a.getReg .x31 = BitVec.ofNat 64 (pHalf / 2 ^ 64) := by
      simp only [s2a, SymState.toState_getReg, wuSymSym0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs2_s6, hs2_t5, hnH16, haddr_lo, haddr_hi, hm_hi]
    have finish_front : ∀ (stM cyM : Nat) (sM : MachineState),
        stM ≤ 8 → cyM ≤ 8 → Steps image s2 stM cyM sM →
        sM.pc = base + BitVec.ofNat 64 (4 * 51) →
        sM.getReg .x13 = BitVec.ofNat 64 0 →
        RegsPreserved [.x13, .x28, .x29, .x31] s2 sM →
        (∀ a, sM.getMem a = s2.getMem a) → rank < pHalf →
        ∃ st3 cy3 s3, st3 ≤ 16 ∧ cy3 ≤ 16 ∧ Steps image s2 st3 cy3 s3 ∧
          s3.pc = base + BitVec.ofNat 64 (4 * 53) ∧
          s3.getReg .x5 = BitVec.ofNat 64 0 ∧ s3.getReg .x6 = BitVec.ofNat 64 (nHalf - 1) ∧
          s3.getReg .x11 = BitVec.ofNat 64 (target % 2 ^ 64) ∧ s3.getReg .x12 = BitVec.ofNat 64 (target / 2 ^ 64) ∧
          s3.getReg .x13 = BitVec.ofNat 64 (if rank < pHalf then 0 else 1) ∧
          RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x28, .x29, .x31] s2 s3 ∧ (∀ a, s3.getMem a = s2.getMem a) := by
      intro stM cyM sM hstM_le hcyM_le hstM hsM_pc hsM_a3 hsM_reg hsM_mem hlt
      have hstBi := symRun_reloc wuSymBsInit wuIndepBsInit hsubBsInit sM hsM_pc trivial
      set s3 := wuSymBsInit.res.st.toState sM (wuSymBsInit.res.pc.eval sM + (base + BitVec.ofNat 64 (4 * 51) - 0x1000#64))
      have hs3_reg' : RegsPreserved [.x5, .x6] sM s3 := SymState.regsPreserved wuPresBsInit sM _
      refine ⟨stM + 2, cyM + 2, s3, by omega, by omega, hstM.trans (Steps.of_eq hstBi rfl rfl), ?_, ?_, ?_,
        by simp only [target, hlt, ↓reduceIte]; exact (hs3_reg' .x11 (by decide)).trans ((hsM_reg .x11 (by decide)).trans hs2_a1),
        by simp only [target, hlt, ↓reduceIte]; exact (hs3_reg' .x12 (by decide)).trans ((hsM_reg .x12 (by decide)).trans hs2_a2),
        by simp only [hlt, ↓reduceIte]; exact (hs3_reg' .x13 (by decide)).trans hsM_a3,
        hsM_reg.trans hs3_reg' (by decide) (by decide),
        fun a => (SymState.memEq_of_nil wuMemNilBsInit sM _ a).trans (hsM_mem a)⟩
      · simp only [s3, SymState.toState_pc, wuSymBsInit.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 51)) 8#64
      · simp only [s3, SymState.toState_getReg, wuSymBsInit.res, RegFile.get, E.eval, BinOp.eval]
      · simp only [s3, SymState.toState_getReg, wuSymBsInit.res, RegFile.get, E.eval, BinOp.eval,
          (hsM_reg .x22 (by decide)).trans hs2_s6]
        rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg, bv_ofNat_sub_nat (by omega)]
    have finish_back : ∀ (stM cyM : Nat) (sM : MachineState),
        stM ≤ 8 → cyM ≤ 8 → Steps image s2 stM cyM sM →
        sM.pc = base + BitVec.ofNat 64 (4 * 45) →
        RegsPreserved [.x13, .x28, .x29, .x31] s2 sM →
        (∀ a, sM.getMem a = s2.getMem a) → ¬ rank < pHalf →
        ∃ st3 cy3 s3, st3 ≤ 16 ∧ cy3 ≤ 16 ∧ Steps image s2 st3 cy3 s3 ∧
          s3.pc = base + BitVec.ofNat 64 (4 * 53) ∧
          s3.getReg .x5 = BitVec.ofNat 64 0 ∧ s3.getReg .x6 = BitVec.ofNat 64 (nHalf - 1) ∧
          s3.getReg .x11 = BitVec.ofNat 64 (target % 2 ^ 64) ∧ s3.getReg .x12 = BitVec.ofNat 64 (target / 2 ^ 64) ∧
          s3.getReg .x13 = BitVec.ofNat 64 (if rank < pHalf then 0 else 1) ∧
          RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x28, .x29, .x31] s2 s3 ∧ (∀ a, s3.getMem a = s2.getMem a) := by
      intro stM cyM sM hstM_le hcyM_le hstM hsM_pc hsM_reg hsM_mem hge
      have hstMb := symRun_reloc wuSymMkBack wuIndepMkBack hsubMkBack sM hsM_pc trivial
      set sMb := wuSymMkBack.res.st.toState sM (wuSymMkBack.res.pc.eval sM + (base + BitVec.ofNat 64 (4 * 45) - 0x1000#64))
      have hsMb_pc : sMb.pc = base + BitVec.ofNat 64 (4 * 51) := by
        simp only [sMb, SymState.toState_pc, wuSymMkBack.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 45)) 24#64
      have hsMb_reg' : RegsPreserved [.x5, .x7, .x11, .x12, .x13] sM sMb := SymState.regsPreserved wuPresMkBack sM _
      have hsMb_reg : RegsPreserved [.x5, .x7, .x11, .x12, .x13, .x28, .x29, .x31] s2 sMb :=
        hsM_reg.trans hsMb_reg' (by decide) (by decide)
      have hsMb_mem : ∀ a, sMb.getMem a = s2.getMem a := fun a => (SymState.memEq_of_nil wuMemNilMkBack sM _ a).trans (hsM_mem a)
      have hNm1_lo : (N_HTX l - 1) % 2 ^ 64 = N_HTX l % 2 ^ 64 - 1 := by omega
      have hNm1_hi : (N_HTX l - 1) / 2 ^ 64 = N_HTX l / 2 ^ 64 := by omega
      have hNm1_bv : BitVec.ofNat 64 (N_HTX l % 2 ^ 64) + 0xffffffffffffffff#64 = BitVec.ofNat 64 ((N_HTX l - 1) % 2 ^ 64) := by
        rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg, bv_ofNat_sub_nat (by omega), hNm1_lo]
      have hsub := sub128_ofNat_eq (a := N_HTX l - 1) (b := rank) (by omega) (by omega)
      have hsMb_a1 : sMb.getReg .x11 = BitVec.ofNat 64 (target % 2 ^ 64) := by
        simp only [target, hge, ↓reduceIte, sMb, SymState.toState_getReg, wuSymMkBack.res, RegFile.get, E.eval, BinOp.eval,
          (hsM_reg .x14 (by decide)).trans hs2_a4, (hsM_reg .x11 (by decide)).trans hs2_a1, hNm1_bv]
        exact hsub.1
      have hsMb_a2 : sMb.getReg .x12 = BitVec.ofNat 64 (target / 2 ^ 64) := by
        simp only [target, hge, ↓reduceIte, sMb, SymState.toState_getReg, wuSymMkBack.res, RegFile.get, E.eval, BinOp.eval,
          (hsM_reg .x14 (by decide)).trans hs2_a4, (hsM_reg .x15 (by decide)).trans hs2_a5,
          (hsM_reg .x11 (by decide)).trans hs2_a1, (hsM_reg .x12 (by decide)).trans hs2_a2, hNm1_bv, ← hNm1_hi]
        exact hsub.2
      have hsMb_a3 : sMb.getReg .x13 = BitVec.ofNat 64 1 := by
        simp only [sMb, SymState.toState_getReg, wuSymMkBack.res, RegFile.get, E.eval, BinOp.eval]
      have hstBi := symRun_reloc wuSymBsInit wuIndepBsInit hsubBsInit sMb hsMb_pc trivial
      set s3 := wuSymBsInit.res.st.toState sMb (wuSymBsInit.res.pc.eval sMb + (base + BitVec.ofNat 64 (4 * 51) - 0x1000#64))
      have hs3_reg' : RegsPreserved [.x5, .x6] sMb s3 := SymState.regsPreserved wuPresBsInit sMb _
      refine ⟨stM + 6 + 2, cyM + 6 + 2, s3, by omega, by omega,
        (hstM.trans (Steps.of_eq hstMb rfl rfl)).trans (Steps.of_eq hstBi rfl rfl), ?_, ?_, ?_,
        (hs3_reg' .x11 (by decide)).trans hsMb_a1, (hs3_reg' .x12 (by decide)).trans hsMb_a2,
        by simp only [hge, ↓reduceIte]; exact (hs3_reg' .x13 (by decide)).trans hsMb_a3,
        hsMb_reg.trans hs3_reg' (by decide) (by decide),
        fun a => (SymState.memEq_of_nil wuMemNilBsInit sMb _ a).trans (hsMb_mem a)⟩
      · simp only [s3, SymState.toState_pc, wuSymBsInit.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 51)) 8#64
      · simp only [s3, SymState.toState_getReg, wuSymBsInit.res, RegFile.get, E.eval, BinOp.eval]
      · simp only [s3, SymState.toState_getReg, wuSymBsInit.res, RegFile.get, E.eval, BinOp.eval,
          (hsMb_reg .x22 (by decide)).trans hs2_s6]
        rw [show (0xffffffffffffffff#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg, bv_ofNat_sub_nat (by omega)]
    have hult_hi : BitVec.ult (BitVec.ofNat 64 (rank / 2 ^ 64)) (BitVec.ofNat 64 (pHalf / 2 ^ 64)) =
        decide (rank / 2 ^ 64 < pHalf / 2 ^ 64) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hhi_lt : rank / 2 ^ 64 < pHalf / 2 ^ 64
    · have hs2a_pc : s2a.pc = base + BitVec.ofNat 64 (4 * 51) := by
        simp only [s2a, SymState.toState_pc, wuSymSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hs2_s6, hs2_t5, hs2_a2, hnH16, haddr_lo, haddr_hi, hm_hi, hult_hi, hhi_lt, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 37)) 56#64
      exact finish_front 6 6 s2a (by omega) (by omega) (Steps.of_eq hst0 rfl rfl) hs2a_pc hs2a_a3 hs2a_reg hs2a_mem (by omega)
    · have hs2a_pc : s2a.pc = base + BitVec.ofNat 64 (4 * 43) := by
        simp only [s2a, SymState.toState_pc, wuSymSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hs2_s6, hs2_t5, hs2_a2, hnH16, haddr_lo, haddr_hi, hm_hi, hult_hi, hhi_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 37)) 24#64
      have hst1' := symRun_reloc wuSymSym1 wuIndepSym1 hsubSym1 s2a hs2a_pc trivial
      set s2b := wuSymSym1.res.st.toState s2a (wuSymSym1.res.pc.eval s2a + (base + BitVec.ofNat 64 (4 * 43) - 0x1000#64))
      have hs2b_reg' : RegsPreserved [] s2a s2b := SymState.regsPreserved wuPresSym1 s2a _
      have hs2b_reg : RegsPreserved [.x13, .x28, .x29, .x31] s2 s2b := hs2a_reg.trans hs2b_reg' (fun _ h => h) (by decide)
      have hs2b_mem : ∀ a, s2b.getMem a = s2.getMem a := fun a => (SymState.memEq_of_nil wuMemNilSym1 s2a _ a).trans (hs2a_mem a)
      have hs2b_t4 : s2b.getReg .x29 = BitVec.ofNat 64 (pHalf % 2 ^ 64) := (hs2b_reg' .x29 (by decide)).trans hs2a_t4
      by_cases hhi_eq : rank / 2 ^ 64 = pHalf / 2 ^ 64
      · have hne_f : (BitVec.ofNat 64 (rank / 2 ^ 64) != BitVec.ofNat 64 (pHalf / 2 ^ 64)) = false := by rw [hhi_eq]; simp
        have hs2b_pc : s2b.pc = base + BitVec.ofNat 64 (4 * 44) := by
          simp only [s2b, SymState.toState_pc, wuSymSym1.res, E.eval, BinOp.eval, CmpOp.eval,
            (hs2a_reg .x12 (by decide)).trans hs2_a2, hs2a_t6, hne_f, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 43)) 4#64
        have hst2' := symRun_reloc wuSymSym2 wuIndepSym2 hsubSym2 s2b hs2b_pc trivial
        set s2c := wuSymSym2.res.st.toState s2b (wuSymSym2.res.pc.eval s2b + (base + BitVec.ofNat 64 (4 * 44) - 0x1000#64))
        have hs2c_reg' : RegsPreserved [] s2b s2c := SymState.regsPreserved wuPresSym2 s2b _
        have hs2c_reg : RegsPreserved [.x13, .x28, .x29, .x31] s2 s2c := hs2b_reg.trans hs2c_reg' (fun _ h => h) (by decide)
        have hs2c_mem : ∀ a, s2c.getMem a = s2.getMem a := fun a => (SymState.memEq_of_nil wuMemNilSym2 s2b _ a).trans (hs2b_mem a)
        have hult_lo : BitVec.ult (BitVec.ofNat 64 (rank % 2 ^ 64)) (BitVec.ofNat 64 (pHalf % 2 ^ 64)) =
            decide (rank % 2 ^ 64 < pHalf % 2 ^ 64) := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
        by_cases hlo_lt : rank % 2 ^ 64 < pHalf % 2 ^ 64
        · have hs2c_pc : s2c.pc = base + BitVec.ofNat 64 (4 * 51) := by
            simp only [s2c, SymState.toState_pc, wuSymSym2.res, E.eval, BinOp.eval, CmpOp.eval,
              (hs2b_reg .x11 (by decide)).trans hs2_a1, hs2b_t4, hult_lo, hlo_lt, decide_true, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 44)) 28#64
          have hs2c_a3 : s2c.getReg .x13 = BitVec.ofNat 64 0 :=
            (hs2c_reg' .x13 (by decide)).trans ((hs2b_reg' .x13 (by decide)).trans hs2a_a3)
          exact finish_front 8 8 s2c (by omega) (by omega)
            (((Steps.of_eq hst0 rfl rfl).trans (Steps.of_eq hst1' rfl rfl)).trans (Steps.of_eq hst2' rfl rfl))
            hs2c_pc hs2c_a3 hs2c_reg hs2c_mem (by omega)
        · have hs2c_pc : s2c.pc = base + BitVec.ofNat 64 (4 * 45) := by
            simp only [s2c, SymState.toState_pc, wuSymSym2.res, E.eval, BinOp.eval, CmpOp.eval,
              (hs2b_reg .x11 (by decide)).trans hs2_a1, hs2b_t4, hult_lo, hlo_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 44)) 4#64
          exact finish_back 8 8 s2c (by omega) (by omega)
            (((Steps.of_eq hst0 rfl rfl).trans (Steps.of_eq hst1' rfl rfl)).trans (Steps.of_eq hst2' rfl rfl))
            hs2c_pc hs2c_reg hs2c_mem (by omega)
      · have hne_t : (BitVec.ofNat 64 (rank / 2 ^ 64) != BitVec.ofNat 64 (pHalf / 2 ^ 64)) = true := by
          have hne_bv : BitVec.ofNat 64 (rank / 2 ^ 64) ≠ BitVec.ofNat 64 (pHalf / 2 ^ 64) := by
            intro h; have := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hhi_eq this
          simp only [bne_iff_ne]; exact hne_bv
        have hs2b_pc : s2b.pc = base + BitVec.ofNat 64 (4 * 45) := by
          simp only [s2b, SymState.toState_pc, wuSymSym1.res, E.eval, BinOp.eval, CmpOp.eval,
            (hs2a_reg .x12 (by decide)).trans hs2_a2, hs2a_t6, hne_t, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 43)) 8#64
        exact finish_back 7 7 s2b (by omega) (by omega)
          ((Steps.of_eq hst0 rfl rfl).trans (Steps.of_eq hst1' rfl rfl)) hs2b_pc hs2b_reg hs2b_mem (by omega)
  -- Sub-phase C: Binary search loop (fuel = 9, ≤ 118 steps/cyc) -> opaque s4 at w68
  have hdp3 : WotsDpTableAt g s3 := hdp2.of_getMem_eq (fun a _ _ => hs3_mem a)
  obtain ⟨stBs, cyBs, s4, t0, hstBs_le, hcyBs_le, hstBs, hs4_pc, ht0_lt, ht0_lo, ht0_hi, hs4_t0, hs4_reg, hs4_mem⟩ :=
    wu_bs_loop hsubBs0 hsubBs1 hsubBs2 hsubBs3 hsubBsLo hsubBsHi g target htarget128 9 0 (nHalf - 1) s3
      (by omega) (by omega) (by omega) (by simp [mitmPref])
      (by rwa [Nat.sub_add_cancel (by omega)]) hdp3 hs3_pc hs3_t0 hs3_t1 hs3_a1 hs3_a2
      ((hs3_reg .x30 (by decide)).trans hs2_t5)
  -- Sub-phase D: Front/Back fixup (words 68..90) -> opaque s5 at w91
  have hdp4 : WotsDpTableAt g s4 := hdp3.of_getMem_eq (fun a _ _ => hs4_mem a)
  set sA : Nat := if rank < pHalf then t0 else V - t0
  set rem : Nat := rank - mitmPref w b H V sA
  have hsA_props : sA ≤ V ∧ mitmPref w b H V sA ≤ rank ∧ rank < mitmPref w b H V (sA + 1) := by
    by_cases hlt : rank < pHalf
    · simp only [sA, hlt, ↓reduceIte]
      simp only [target, hlt, ↓reduceIte] at ht0_lo ht0_hi
      exact ⟨by omega, ht0_lo, ht0_hi⟩
    · simp only [sA, hlt, ↓reduceIte]
      simp only [target, hlt, ↓reduceIte] at ht0_lo ht0_hi
      have hsym_n := mitmPref_symm w b H V nHalf (by omega)
      have htot : N_HTX l = mitmPref w b H V (V + 1) := hlp.2.2.2.2.2.1
      have ht0_back : t0 < V + 1 - nHalf := by
        by_contra hge
        have hm := mitmPref_mono w b H V (V + 1 - nHalf) t0 (by omega)
        have : mitmPref w b H V t0 ≤ N_HTX l - 1 - rank := ht0_lo
        omega
      have hsym1 := mitmPref_symm w b H V (t0 + 1) (by omega)
      have hsym0 := mitmPref_symm w b H V t0 (by omega)
      have hsub1 : V + 1 - (t0 + 1) = V - t0 := by omega
      have hsub0 : V + 1 - t0 = V - t0 + 1 := by omega
      rw [hsub1] at hsym1; rw [hsub0] at hsym0
      have hlo' : mitmPref w b H V t0 ≤ N_HTX l - 1 - rank := ht0_lo
      have hhi' : N_HTX l - 1 - rank < mitmPref w b H V (t0 + 1) := ht0_hi
      exact ⟨Nat.sub_le _ _, by omega, by omega⟩
  have hfindSA : mitmFindSA w b H V rank 0 = (sA, rem) :=
    mitmFindSA_eq_of_bounds hsA_props.1 hsA_props.2.1 hsA_props.2.2
  have hrem_lt_cnt : rem < mitmCnt w b H V sA := by
    have := hsA_props.2.2; rw [mitmPref] at this; omega
  obtain ⟨st5, cy5, s5, hst5_le, hcy5_le, hst5, hs5_pc, hs5_t0, hs5_a1, hs5_a2, hs5_reg, hs5_mem⟩ :
      ∃ st5 cy5 s5, st5 ≤ 14 ∧ cy5 ≤ 14 ∧ Steps image s4 st5 cy5 s5 ∧
        s5.pc = base + BitVec.ofNat 64 (4 * 91) ∧
        s5.getReg .x5 = BitVec.ofNat 64 sA ∧
        s5.getReg .x11 = BitVec.ofNat 64 (rem % 2 ^ 64) ∧
        s5.getReg .x12 = BitVec.ofNat 64 (rem / 2 ^ 64) ∧
        RegsPreserved [.x5, .x7, .x11, .x12, .x28, .x29, .x31] s4 s5 ∧
        (∀ a, s5.getMem a = s4.getMem a) := by
    have hstD := symRun_reloc wuSymBsDone wuIndepBsDone hsubBsDone s4 hs4_pc trivial
    set s4a := wuSymBsDone.res.st.toState s4 (wuSymBsDone.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 68) - 0x1000#64))
    have hs4a_reg : RegsPreserved [] s4 s4a := SymState.regsPreserved wuPresBsDone s4 _
    have hs4a_mem : ∀ a, s4a.getMem a = s4.getMem a := SymState.memEq_of_nil wuMemNilBsDone s4 _
    have hs4_a3 : s4.getReg .x13 = BitVec.ofNat 64 (if rank < pHalf then 0 else 1) := (hs4_reg .x13 (by decide)).trans hs3_a3
    have hs4_t5 : s4.getReg .x30 = BitVec.ofNat 64 prefBase := (hs4_reg .x30 (by decide)).trans ((hs3_reg .x30 (by decide)).trans hs2_t5)
    by_cases hlt : rank < pHalf
    · have hne_f : (BitVec.ofNat 64 0 != 0#64) = false := rfl
      have hs4a_pc : s4a.pc = base + BitVec.ofNat 64 (4 * 69) := by
        simp only [s4a, SymState.toState_pc, wuSymBsDone.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_a3, hlt, ↓reduceIte, hne_f, Bool.false_eq_true]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 68)) 4#64
      have ht0_16 : BitVec.ofNat 64 t0 <<< ((4#64 : Word).toNat % 64) = BitVec.ofNat 64 (16 * t0) := by
        rw [show (4#64 : Word).toNat % 64 = 4 by decide]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
            Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
      have haddr_lo : BitVec.ofNat 64 prefBase + BitVec.ofNat 64 (16 * t0) = BitVec.ofNat 64 (prefBase + 16 * t0) := by rw [← BitVec.ofNat_add]
      have haddr_hi : BitVec.ofNat 64 (prefBase + 16 * t0) + 8#64 = BitVec.ofNat 64 (prefBase + 16 * t0 + 8) := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      set p0 := mitmPref w b H V t0
      have hm_lo : s4a.getMem (BitVec.ofNat 64 (prefBase + 16 * t0)) = BitVec.ofNat 64 (p0 % 2 ^ 64) := by
        rw [hs4a_mem]; exact (hdp4.2.2 t0 (by omega)).1
      have hm_hi : s4a.getMem (BitVec.ofNat 64 (prefBase + 16 * t0 + 8)) = BitVec.ofNat 64 (p0 / 2 ^ 64) := by
        rw [hs4a_mem]; exact (hdp4.2.2 t0 (by omega)).2
      have hoblF : wuSymFront.res.obligs s4a := by
        simp only [Result.obligs, wuSymFront.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          (hs4a_reg .x5 (by decide)).trans hs4_t0, (hs4a_reg .x30 (by decide)).trans hs4_t5,
          ht0_16, haddr_lo, haddr_hi, BitVec.add_zero, and_true, true_and]
        exact ⟨accessValid_wbdAddr _ (by omega) (by omega), accessValid_wbdAddr _ (by omega) (by omega)⟩
      have hstF := symRun_reloc wuSymFront wuIndepFront hsubFront s4a hs4a_pc hoblF
      set s5 := wuSymFront.res.st.toState s4a (wuSymFront.res.pc.eval s4a + (base + BitVec.ofNat 64 (4 * 69) - 0x1000#64))
      have hs5_reg' : RegsPreserved [.x7, .x11, .x12, .x28, .x29, .x31] s4a s5 := SymState.regsPreserved wuPresFront s4a _
      have hsA_eq : sA = t0 := if_pos hlt
      have htgt_eq : target = rank := if_pos hlt
      have hsub := sub128_ofNat_eq (a := rank) (b := p0) hrank128 (by change mitmPref w b H V t0 ≤ rank; rw [← hsA_eq]; exact hsA_props.2.1)
      refine ⟨10, 10, s5, by omega, by omega, (Steps.of_eq hstD rfl rfl).trans (Steps.of_eq hstF rfl rfl), ?_,
        by rw [hsA_eq]; exact (hs5_reg' .x5 (by decide)).trans ((hs4a_reg .x5 (by decide)).trans hs4_t0),
        ?_, ?_, hs4a_reg.trans hs5_reg' (by decide) (by decide),
        fun a => (SymState.memEq_of_nil wuMemNilFront s4a _ a).trans (hs4a_mem a)⟩
      · simp only [s5, SymState.toState_pc, wuSymFront.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 69)) 88#64
      · simp only [s5, SymState.toState_getReg, wuSymFront.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          (hs4a_reg .x5 (by decide)).trans hs4_t0, (hs4a_reg .x30 (by decide)).trans hs4_t5,
          (hs4a_reg .x11 (by decide)).trans ((hs4_reg .x11 (by decide)).trans hs3_a1),
          ht0_16, haddr_lo, BitVec.add_zero, hm_lo, htgt_eq]
        simpa [rem, hsA_eq] using hsub.1
      · simp only [s5, SymState.toState_getReg, wuSymFront.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          (hs4a_reg .x5 (by decide)).trans hs4_t0, (hs4a_reg .x30 (by decide)).trans hs4_t5,
          (hs4a_reg .x11 (by decide)).trans ((hs4_reg .x11 (by decide)).trans hs3_a1),
          (hs4a_reg .x12 (by decide)).trans ((hs4_reg .x12 (by decide)).trans hs3_a2),
          ht0_16, haddr_lo, haddr_hi, BitVec.add_zero, hm_lo, hm_hi, htgt_eq]
        simpa [rem, hsA_eq] using hsub.2
    · have hne_t : (BitVec.ofNat 64 1 != 0#64) = true := rfl
      have hs4a_pc : s4a.pc = base + BitVec.ofNat 64 (4 * 78) := by
        simp only [s4a, SymState.toState_pc, wuSymBsDone.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_a3, hlt, ↓reduceIte, hne_t]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 68)) 40#64
      have ht01_bv : BitVec.ofNat 64 t0 + 1#64 = BitVec.ofNat 64 (t0 + 1) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have ht01_16 : BitVec.ofNat 64 (t0 + 1) <<< ((4#64 : Word).toNat % 64) = BitVec.ofNat 64 (16 * (t0 + 1)) := by
        rw [show (4#64 : Word).toNat % 64 = 4 by decide]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
            Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
      have haddr_lo : BitVec.ofNat 64 prefBase + BitVec.ofNat 64 (16 * (t0 + 1)) = BitVec.ofNat 64 (prefBase + 16 * (t0 + 1)) := by rw [← BitVec.ofNat_add]
      have haddr_hi : BitVec.ofNat 64 (prefBase + 16 * (t0 + 1)) + 8#64 = BitVec.ofNat 64 (prefBase + 16 * (t0 + 1) + 8) := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      set p1 := mitmPref w b H V (t0 + 1)
      have hp1_128 : p1 < 2 ^ 128 := grp_mitmPref_lt_2_128 g (t0 + 1) (by omega)
      have hm_lo : s4a.getMem (BitVec.ofNat 64 (prefBase + 16 * (t0 + 1))) = BitVec.ofNat 64 (p1 % 2 ^ 64) := by
        rw [hs4a_mem]; exact (hdp4.2.2 (t0 + 1) (by omega)).1
      have hm_hi : s4a.getMem (BitVec.ofNat 64 (prefBase + 16 * (t0 + 1) + 8)) = BitVec.ofNat 64 (p1 / 2 ^ 64) := by
        rw [hs4a_mem]; exact (hdp4.2.2 (t0 + 1) (by omega)).2
      have hoblB : wuSymFixBack.res.obligs s4a := by
        simp only [Result.obligs, wuSymFixBack.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          (hs4a_reg .x5 (by decide)).trans hs4_t0, (hs4a_reg .x30 (by decide)).trans hs4_t5,
          ht01_bv, ht01_16, haddr_lo, haddr_hi, BitVec.add_zero, and_true, true_and]
        exact ⟨accessValid_wbdAddr _ (by omega) (by omega), accessValid_wbdAddr _ (by omega) (by omega)⟩
      have hstB := symRun_reloc wuSymFixBack wuIndepFixBack hsubFixBack s4a hs4a_pc hoblB
      set s5 := wuSymFixBack.res.st.toState s4a (wuSymFixBack.res.pc.eval s4a + (base + BitVec.ofNat 64 (4 * 78) - 0x1000#64))
      have hs5_reg' : RegsPreserved [.x5, .x7, .x11, .x12, .x28, .x29, .x31] s4a s5 := SymState.regsPreserved wuPresFixBack s4a _
      have hsA_eq : sA = V - t0 := if_neg hlt
      have htgt_eq : target = N_HTX l - 1 - rank := if_neg hlt
      have ht0_back : t0 < V + 1 - nHalf := by
        by_contra hge
        have hm := mitmPref_mono w b H V (V + 1 - nHalf) t0 (by omega)
        have hsym_n := mitmPref_symm w b H V nHalf (by omega)
        have htot : N_HTX l = mitmPref w b H V (V + 1) := hlp.2.2.2.2.2.1
        have hlo' : mitmPref w b H V t0 ≤ N_HTX l - 1 - rank := by simpa only [target, hlt, ↓reduceIte] using ht0_lo
        omega
      have hrem_back : p1 - 1 - target = rem := by
        have hsym1 := mitmPref_symm w b H V (t0 + 1) (by omega)
        have htot : N_HTX l = mitmPref w b H V (V + 1) := hlp.2.2.2.2.2.1
        have hsub1 : V + 1 - (t0 + 1) = V - t0 := by omega
        rw [hsub1] at hsym1
        have hhi' : N_HTX l - 1 - rank < mitmPref w b H V (t0 + 1) := by simpa only [target, hlt, ↓reduceIte] using ht0_hi
        simp only [rem, hsA_eq, htgt_eq, p1]; omega
      have hp1_pos : 1 ≤ p1 := by
        have hhi' : target < p1 := ht0_hi; omega
      have hp1_sub1 := sub128_ofNat_eq (a := p1) (b := 1) hp1_128 hp1_pos
      have hp1_sub1_lo : BitVec.ofNat 64 (p1 % 2 ^ 64) + 0xffffffffffffffff#64 = BitVec.ofNat 64 ((p1 - 1) % 2 ^ 64) := by
        simpa [BitVec.sub_eq_add_neg, show -(1#64 : Word) = 0xffffffffffffffff#64 by decide] using hp1_sub1.1
      have hp1_sub1_hi : BitVec.ofNat 64 (p1 / 2 ^ 64) -
          (if BitVec.ult (BitVec.ofNat 64 (p1 % 2 ^ 64)) 1#64 = true then 1 else 0) =
          BitVec.ofNat 64 ((p1 - 1) / 2 ^ 64) := by
        simpa [BitVec.sub_zero] using hp1_sub1.2
      have hsub2 := sub128_ofNat_eq (a := p1 - 1) (b := target) (by omega) (by omega)
      refine ⟨14, 14, s5, le_rfl, le_rfl, (Steps.of_eq hstD rfl rfl).trans (Steps.of_eq hstB rfl rfl), ?_, ?_, ?_, ?_,
        hs4a_reg.trans hs5_reg' (by decide) (by decide),
        fun a => (SymState.memEq_of_nil wuMemNilFixBack s4a _ a).trans (hs4a_mem a)⟩
      · simp only [s5, SymState.toState_pc, wuSymFixBack.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 78)) 52#64
      · simp only [s5, SymState.toState_getReg, wuSymFixBack.res, RegFile.get, E.eval, BinOp.eval,
          (hs4a_reg .x9 (by decide)).trans ((hs4_reg .x9 (by decide)).trans ((hs3_reg .x9 (by decide)).trans hs2_s1)),
          (hs4a_reg .x5 (by decide)).trans hs4_t0, hsA_eq]
        exact bv_ofNat_sub_nat (by omega)
      · simp only [s5, SymState.toState_getReg, wuSymFixBack.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          (hs4a_reg .x5 (by decide)).trans hs4_t0, (hs4a_reg .x30 (by decide)).trans hs4_t5,
          (hs4a_reg .x11 (by decide)).trans ((hs4_reg .x11 (by decide)).trans hs3_a1),
          ht01_bv, ht01_16, haddr_lo, BitVec.add_zero, hm_lo, hp1_sub1_lo]
        rw [← hrem_back]; exact hsub2.1
      · simp only [s5, SymState.toState_getReg, wuSymFixBack.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          (hs4a_reg .x5 (by decide)).trans hs4_t0, (hs4a_reg .x30 (by decide)).trans hs4_t5,
          (hs4a_reg .x11 (by decide)).trans ((hs4_reg .x11 (by decide)).trans hs3_a1),
          (hs4a_reg .x12 (by decide)).trans ((hs4_reg .x12 (by decide)).trans hs3_a2),
          ht01_bv, ht01_16, haddr_lo, haddr_hi, BitVec.add_zero, hm_lo, hm_hi, hp1_sub1_lo, hp1_sub1_hi]
        rw [← hrem_back]; simpa using hsub2.2
  -- Combine sub-phases A..D
  have hreg_25 : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x28, .x29, .x31] s2 s5 :=
    (hs3_reg.trans hs4_reg (fun _ h => h) (by decide)).trans hs5_reg (fun _ h => h) (by decide)
  have hreg_15 : RegsPreserved (wotsUnrankClob ++ [.x8, .x9, .x18, .x19, .x20, .x21, .x22]) s1 s5 := by
    intro r hr
    have h2 : r ∉ ([.x5, .x6, .x8, .x9, .x14, .x15, .x18, .x19, .x20, .x21, .x22, .x30] : List Reg) := by
      cases r <;> first | exact absurd hr (by decide) | decide
    have h25 : r ∉ ([.x5, .x6, .x7, .x11, .x12, .x13, .x28, .x29, .x31] : List Reg) := by
      cases r <;> first | exact absurd hr (by decide) | decide
    exact (hreg_25 r h25).trans (hs2_reg r h2)
  refine ⟨st2 + st3 + stBs + st5, cy2 + cy3 + cyBs + cy5, s5, sA, rem,
    by omega, by omega, ((hst2.trans hst3).trans hstBs).trans hst5, hs5_pc,
    hsA_props.1, hfindSA, hrem_lt_cnt, hs5_t0,
    (hreg_25 .x8 (by decide)).trans hs2_s0, (hreg_25 .x9 (by decide)).trans hs2_s1,
    hs5_a1, hs5_a2, (hreg_25 .x18 (by decide)).trans hs2_s2, (hreg_25 .x19 (by decide)).trans hs2_s3,
    (hreg_25 .x20 (by decide)).trans hs2_s4, (hreg_25 .x21 (by decide)).trans hs2_s5,
    hreg_15, fun a => (hs5_mem a).trans ((hs4_mem a).trans ((hs3_mem a).trans (hs2_mem a)))⟩

private theorem wu_phase_havesa {image : Image} {base : Word}
    (hcode : CodeAt image base wotsUnrankCode)
    (g sA rem : Nat) (hsA : sA ≤ wotsGrpV g)
    (hrem_lt : rem < mitmCnt (wotsGrpW g) (wotsGrpB g) (wotsGrpH g) (wotsGrpV g) sA)
    (s5 : MachineState) (hpc : s5.pc = base + BitVec.ofNat 64 (4 * 91))
    (hdp5 : WotsDpTableAt g s5)
    (hs5_t0 : s5.getReg .x5  = BitVec.ofNat 64 sA)
    (hs5_s0 : s5.getReg .x8  = BitVec.ofNat 64 (wotsGrpH g))
    (hs5_s1 : s5.getReg .x9  = BitVec.ofNat 64 (wotsGrpV g))
    (hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 (rem % 2 ^ 64))
    (hs5_a2 : s5.getReg .x12 = BitVec.ofNat 64 (rem / 2 ^ 64))
    (hs5_s2 : s5.getReg .x18 = BitVec.ofNat 64 (wotsGrpW g))
    (hs5_s4 : s5.getReg .x20 = BitVec.ofNat 64 (wotsGrpDpPtr g))
    (hs5_s5 : s5.getReg .x21 = BitVec.ofNat 64 (wotsGrpStride g)) :
    let w := wotsGrpW g; let b := wotsGrpB g; let H := wotsGrpH g; let V := wotsGrpV g
    let sB := V - sA
    let dB0 := dpCnt w b H 0 sB
    let sumB := dB0 + dp1H w b H sB
    let cnt0 := mitmCnt0 w b H V sA
    ∃ st cy sM,
      st ≤ 27 ∧ cy ≤ 39 ∧
      Steps image s5 st cy sM ∧
      sM.pc = base + BitVec.ofNat 64 (4 * (if rem < cnt0 then 144 else 118)) ∧
      sM.getReg .x9  = BitVec.ofNat 64 sA ∧
      sM.getReg .x22 = BitVec.ofNat 64 sB ∧
      sM.getReg .x17 = BitVec.ofNat 64 dB0 ∧
      sM.getReg .x28 = BitVec.ofNat 64 sumB ∧
      sM.getReg .x30 = BitVec.ofNat 64 (cnt0 % 2 ^ 64) ∧
      sM.getReg .x31 = BitVec.ofNat 64 (cnt0 / 2 ^ 64) ∧
      RegsPreserved [.x6, .x7, .x9, .x15, .x16, .x17, .x22, .x28, .x29, .x30, .x31] s5 sM ∧
      (∀ a, sM.getMem a = s5.getMem a) := by
  set w := wotsGrpW g; set b := wotsGrpB g; set H := wotsGrpH g; set V := wotsGrpV g
  set dpPtr := wotsGrpDpPtr g; set stride := wotsGrpStride g
  set sB := V - sA
  set dA0 := dpCnt w b H 0 sA
  set dB0 := dpCnt w b H 0 sB
  set sumB := dB0 + dp1H w b H sB
  set cnt0 := mitmCnt0 w b H V sA
  have hH2 : 2 ≤ H := by by_cases hg : g = 0 <;> simp [H, wotsGrpH, hg]
  have hH11 : H ≤ 11 := by by_cases hg : g = 0 <;> simp [H, wotsGrpH, hg]
  have hw2 : 2 ≤ w := by by_cases hg : g = 0 <;> simp [w, wotsGrpW, hg]
  have hw65 : w ≤ 65 := by by_cases hg : g = 0 <;> simp [w, wotsGrpW, hg]
  have hV528 : V ≤ 528 := by by_cases hg : g = 0 <;> simp [V, wotsGrpV, hg]
  have hbw : b = w - 2 := by by_cases hg : g = 0 <;> simp [b, w, wotsGrpB, wotsGrpW, hg]
  have hVQ : V < wotsGrpQMax g := by by_cases hg : g = 0 <;> simp [V, wotsGrpV, wotsGrpQMax, hg]
  have hQstr : 8 * wotsGrpQMax g ≤ stride := by by_cases hg : g = 0 <;> simp [stride, wotsGrpStride, wotsGrpQMax, hg]
  have hdp_hi : dpPtr + (H + 1) * stride ≤ 0x60000 := by by_cases hg : g = 0 <;> simp [dpPtr, H, stride, wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad, wotsGrpH, wotsGrpStride, hg]
  have hdp_m8 : dpPtr % 8 = 0 := by by_cases hg : g = 0 <;> simp [dpPtr, wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad, hg]
  have hstr_m8 : stride % 8 = 0 := by by_cases hg : g = 0 <;> simp [stride, wotsGrpStride, hg]
  have hpad_lo : 8 * w ≤ dpPtr := by by_cases hg : g = 0 <;> simp [w, dpPtr, wotsGrpW, wotsGrpDpPtr, wotsGrpDpBase, wotsGrpDpPad, hg]
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 91)) wuBlkHaveSA0 := CodeAt.sub hcode 91 25 (by decide)
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 116)) wuBlkHaveSA1 := CodeAt.sub hcode 116 1 (by decide)
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 117)) wuBlkHaveSA2 := CodeAt.sub hcode 117 1 (by decide)
  have hsB_bv : BitVec.ofNat 64 V - BitVec.ofNat 64 sA = BitVec.ofNat 64 sB := bv_ofNat_sub_nat hsA
  have hrowH : BitVec.ofNat 64 H * BitVec.ofNat 64 stride + BitVec.ofNat 64 dpPtr = BitVec.ofNat 64 (dpPtr + H * stride) := by
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.add_comm]
  have hsA8 : BitVec.ofNat 64 sA <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * sA) := by
    rw [show (3#64 : Word).toNat % 64 = 3 by decide]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hsB8 : BitVec.ofNat 64 sB <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * sB) := by
    rw [show (3#64 : Word).toNat % 64 = 3 by decide]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have haddrA : BitVec.ofNat 64 (dpPtr + H * stride) + BitVec.ofNat 64 (8 * sA) = BitVec.ofNat 64 (dpPtr + H * stride + 8 * sA) := by rw [← BitVec.ofNat_add]
  have haddrB : BitVec.ofNat 64 (dpPtr + H * stride) + BitVec.ofNat 64 (8 * sB) = BitVec.ofNat 64 (dpPtr + H * stride + 8 * sB) := by rw [← BitVec.ofNat_add]
  have hH_le : H * stride + stride = (H + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
  have hHm1_eq : (H - 1) * stride + stride = H * stride := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hrowHm1 : BitVec.ofNat 64 (dpPtr + H * stride) - BitVec.ofNat 64 stride = BitVec.ofNat 64 (dpPtr + (H - 1) * stride) := by
    rw [bv_ofNat_sub_nat (by omega)]; congr 1; omega
  have hwb : BitVec.ofNat 64 w + 0xfffffffffffffffe#64 = BitVec.ofNat 64 b := by
    rw [show (0xfffffffffffffffe#64 : Word) = -2#64 by decide, ← BitVec.sub_eq_add_neg, bv_ofNat_sub_nat (by omega)]; congr 1; omega
  have hHs_m8 : H * stride % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr hstr_m8) _)
  have hHm1s_m8 : (H - 1) * stride % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr hstr_m8) _)
  set addrB1 : Word := BitVec.ofNat 64 (dpPtr + (H - 1) * stride) + ((BitVec.ofNat 64 sB - BitVec.ofNat 64 b) <<< ((3#64 : Word).toNat % 64))
  have haddrB1_ok : accessValid addrB1 8 = true ∧ s5.getMem addrB1 * BitVec.ofNat 64 H = BitVec.ofNat 64 (dp1H w b H sB) := by
    by_cases hbu : b ≤ sB
    · have heq : addrB1 = BitVec.ofNat 64 (dpPtr + (H - 1) * stride + 8 * (sB - b)) := by
        dsimp only [addrB1]; rw [bv_ofNat_sub_nat hbu, show (3#64 : Word).toNat % 64 = 3 by decide]
        have hs : BitVec.ofNat 64 (sB - b) <<< 3 = BitVec.ofNat 64 (8 * (sB - b)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
              Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
        rw [hs, ← BitVec.ofNat_add]
      rw [heq, hdp5.1 (H - 1) (by omega) (sB - b) (by omega), ← BitVec.ofNat_mul]
      have hmul_comm : (H - 1) * stride = stride * (H - 1) := Nat.mul_comm _ _
      have hm8' : stride * (H - 1) % 8 = 0 := by rw [← hmul_comm]; exact hHm1s_m8
      refine ⟨accessValid_wbdAddr _ (by omega) (by omega), ?_⟩
      congr 1; unfold dp1H; simp only [hbu, show 0 < H by omega, and_self, ↓reduceIte]; exact Nat.mul_comm _ _
    · set neg := b - sB
      have hneg : 1 ≤ neg ∧ neg ≤ w := ⟨by omega, by omega⟩
      have heq : addrB1 = BitVec.ofNat 64 (dpPtr + (H - 1) * stride - 8 * neg) := by
        dsimp only [addrB1]; rw [show (3#64 : Word).toNat % 64 = 3 by decide]
        have hsub_neg : BitVec.ofNat 64 sB - BitVec.ofNat 64 b = -BitVec.ofNat 64 neg := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_neg, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
              bv_ofNat_toNat_of_lt (by omega)]
          have hne0 : neg ≠ 0 := by omega
          simp [hne0]; omega
        rw [hsub_neg]
        have hsh : (-BitVec.ofNat 64 neg) <<< 3 = -BitVec.ofNat 64 (8 * neg) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_neg, BitVec.toNat_neg,
              bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          have hne1 : neg ≠ 0 := by omega
          have hne2 : 8 * neg ≠ 0 := by omega
          simp only [hne1, hne2, ↓reduceIte, Nat.shiftLeft_eq]
          have hpow : (2 ^ 64 - neg) * 2 ^ 3 = 7 * 2 ^ 64 + (2 ^ 64 - 8 * neg) := by omega
          rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - neg < 2 ^ 64), hpow, Nat.add_mod, Nat.mul_mod_left,
              Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hsh, ← BitVec.sub_eq_add_neg, bv_ofNat_sub_nat (by omega)]
      rw [heq, hdp5.2.1 (H - 1) (by omega) neg hneg.1 hneg.2]
      refine ⟨accessValid_wbdAddr _ (by omega) (by omega), ?_⟩
      have hdp1_0 : dp1H w b H sB = 0 := by unfold dp1H; simp [hbu]
      rw [hdp1_0]; simp
  have hmemA : s5.getMem (BitVec.ofNat 64 (dpPtr + H * stride + 8 * sA)) = BitVec.ofNat 64 dA0 := hdp5.1 H le_rfl sA (by omega)
  have hmemB : s5.getMem (BitVec.ofNat 64 (dpPtr + H * stride + 8 * sB)) = BitVec.ofNat 64 dB0 := hdp5.1 H le_rfl sB (by omega)
  have hoblSA : wuSymHaveSA0.res.obligs s5 := by
    simp only [Result.obligs, wuSymHaveSA0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs5_t0, hs5_s0, hs5_s1, hs5_s2, hs5_s4, hs5_s5, hsB_bv, hrowH, hsA8, hsB8, haddrA, haddrB,
      hrowHm1, hwb, BitVec.add_zero, and_true, true_and]
    exact ⟨haddrB1_ok.1, accessValid_wbdAddr _ (by omega) (by omega), accessValid_wbdAddr _ (by omega) (by omega)⟩
  have hstSA0 := symRun_reloc wuSymHaveSA0 wuIndepHaveSA0 hsub0 s5 hpc hoblSA
  set s5a := wuSymHaveSA0.res.st.toState s5 (wuSymHaveSA0.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 91) - 0x1000#64))
  have hs5a_reg : RegsPreserved [.x6, .x7, .x9, .x15, .x16, .x17, .x22, .x28, .x29, .x30, .x31] s5 s5a :=
    SymState.regsPreserved wuPresHaveSA0 s5 _
  have hs5a_mem : ∀ a, s5a.getMem a = s5.getMem a := SymState.memEq_of_nil wuMemNilHaveSA0 s5 _
  have hsumB_bv : BitVec.ofNat 64 (dp1H w b H sB) + BitVec.ofNat 64 dB0 = BitVec.ofNat 64 sumB := by
    rw [← BitVec.ofNat_add, Nat.add_comm]
  have hdA0_lt64 : dA0 < 2 ^ 64 := lt_trans (grp_dpCnt_lt_2_62 g H le_rfl sA) (by decide)
  have hsumB_lt64 : sumB < 2 ^ 64 := lt_trans (grp_sumB_lt_2_63 g sB) (by decide)
  have hcnt0_lo : BitVec.ofNat 64 dA0 * BitVec.ofNat 64 sumB = BitVec.ofNat 64 (cnt0 % 2 ^ 64) := by
    rw [← BitVec.ofNat_mul]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, cnt0, mitmCnt0, dA0, sumB, dB0, sB]
  have hcnt0_hi : rv64_mulhu (BitVec.ofNat 64 dA0) (BitVec.ofNat 64 sumB) = BitVec.ofNat 64 (cnt0 / 2 ^ 64) := by
    simpa [cnt0, mitmCnt0, dA0, sumB, dB0, sB] using rv64_mulhu_ofNat dA0 sumB hdA0_lt64 hsumB_lt64
  have hs5a_s1 : s5a.getReg .x9 = BitVec.ofNat 64 sA := by
    simp only [s5a, SymState.toState_getReg, wuSymHaveSA0.res, RegFile.get, E.eval, BinOp.eval, hs5_t0, BitVec.add_zero]
  have hs5a_s6 : s5a.getReg .x22 = BitVec.ofNat 64 sB := by
    simp only [s5a, SymState.toState_getReg, wuSymHaveSA0.res, RegFile.get, E.eval, BinOp.eval, hs5_t0, hs5_s1, hsB_bv, BitVec.add_zero]
  have hs5a_a7 : s5a.getReg .x17 = BitVec.ofNat 64 dB0 := by
    simp only [s5a, SymState.toState_getReg, wuSymHaveSA0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hs5_t0, hs5_s0, hs5_s1, hs5_s4, hs5_s5, hsB_bv, hrowH, hsB8, haddrB, BitVec.add_zero, hmemB]
  have hs5a_t3 : s5a.getReg .x28 = BitVec.ofNat 64 sumB := by
    simp only [s5a, SymState.toState_getReg, wuSymHaveSA0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hs5_t0, hs5_s0, hs5_s1, hs5_s2, hs5_s4, hs5_s5, hsB_bv, hrowH, hsB8, haddrB, hrowHm1, hwb, BitVec.add_zero, hmemB]
    change s5.getMem addrB1 * BitVec.ofNat 64 H + BitVec.ofNat 64 dB0 = _
    rw [haddrB1_ok.2, hsumB_bv]
  have hs5a_t5 : s5a.getReg .x30 = BitVec.ofNat 64 (cnt0 % 2 ^ 64) := by
    simp only [s5a, SymState.toState_getReg, wuSymHaveSA0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hs5_t0, hs5_s0, hs5_s1, hs5_s2, hs5_s4, hs5_s5, hsB_bv, hrowH, hsA8, hsB8, haddrA, haddrB, hrowHm1, hwb,
      BitVec.add_zero, hmemA, hmemB]
    change BitVec.ofNat 64 dA0 * (s5.getMem addrB1 * BitVec.ofNat 64 H + BitVec.ofNat 64 dB0) = _
    rw [haddrB1_ok.2, hsumB_bv, hcnt0_lo]
  have hs5a_t6 : s5a.getReg .x31 = BitVec.ofNat 64 (cnt0 / 2 ^ 64) := by
    simp only [s5a, SymState.toState_getReg, wuSymHaveSA0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hs5_t0, hs5_s0, hs5_s1, hs5_s2, hs5_s4, hs5_s5, hsB_bv, hrowH, hsA8, hsB8, haddrA, haddrB, hrowHm1, hwb,
      BitVec.add_zero, hmemA, hmemB]
    change rv64_mulhu (BitVec.ofNat 64 dA0) (s5.getMem addrB1 * BitVec.ofNat 64 H + BitVec.ofNat 64 dB0) = _
    rw [haddrB1_ok.2, hsumB_bv, hcnt0_hi]
  have hst0_v : wuSymHaveSA0.res.steps = 25 := rfl
  have hcy0_v : wuSymHaveSA0.res.cycles = 37 := rfl
  have hrem128 : rem < 2 ^ 128 := by
    have h1 : mitmCnt w b H V sA ≤ mitmPref w b H V (sA + 1) := by rw [mitmPref]; exact Nat.le_add_left _ _
    have h2 : mitmPref w b H V (sA + 1) < 2 ^ 128 := grp_mitmPref_lt_2_128 g (sA + 1) (by omega); omega
  have hcnt0_128 : cnt0 < 2 ^ 128 := by
    have h0 : cnt0 ≤ mitmCnt w b H V sA := by unfold mitmCnt; exact Nat.le_add_right _ _
    have h1 : mitmCnt w b H V sA ≤ mitmPref w b H V (sA + 1) := by rw [mitmPref]; exact Nat.le_add_left _ _
    have h2 : mitmPref w b H V (sA + 1) < 2 ^ 128 := grp_mitmPref_lt_2_128 g (sA + 1) (by omega); omega
  have hult_hi : BitVec.ult (BitVec.ofNat 64 (rem / 2 ^ 64)) (BitVec.ofNat 64 (cnt0 / 2 ^ 64)) =
      decide (rem / 2 ^ 64 < cnt0 / 2 ^ 64) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  by_cases hhi_lt : rem / 2 ^ 64 < cnt0 / 2 ^ 64
  · have hlt_c0 : rem < cnt0 := by omega
    have hs5a_pc : s5a.pc = base + BitVec.ofNat 64 (4 * 144) := by
      simp only [s5a, SymState.toState_pc, wuSymHaveSA0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hs5_t0, hs5_s0, hs5_s1, hs5_s2, hs5_s4, hs5_s5, hs5_a2, hsB_bv, hrowH, hsA8, hsB8, haddrA, haddrB,
        hrowHm1, hwb, BitVec.add_zero, hmemA, hmemB]
      change (if BitVec.ult (BitVec.ofNat 64 (rem / 2 ^ 64)) (rv64_mulhu (BitVec.ofNat 64 dA0) (s5.getMem addrB1 * BitVec.ofNat 64 H + BitVec.ofNat 64 dB0)) = true then _ else _) + _ = _
      rw [haddrB1_ok.2, hsumB_bv, hcnt0_hi, hult_hi, if_pos (by simp only [hhi_lt, decide_true])]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 91)) 212#64
    refine ⟨25, 37, s5a, by omega, by omega, Steps.of_eq hstSA0 hst0_v hcy0_v,
      by rw [if_pos hlt_c0]; exact hs5a_pc, hs5a_s1, hs5a_s6, hs5a_a7, hs5a_t3, hs5a_t5, hs5a_t6, hs5a_reg, hs5a_mem⟩
  · have hs5a_pc : s5a.pc = base + BitVec.ofNat 64 (4 * 116) := by
      simp only [s5a, SymState.toState_pc, wuSymHaveSA0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hs5_t0, hs5_s0, hs5_s1, hs5_s2, hs5_s4, hs5_s5, hs5_a2, hsB_bv, hrowH, hsA8, hsB8, haddrA, haddrB,
        hrowHm1, hwb, BitVec.add_zero, hmemA, hmemB]
      change (if BitVec.ult (BitVec.ofNat 64 (rem / 2 ^ 64)) (rv64_mulhu (BitVec.ofNat 64 dA0) (s5.getMem addrB1 * BitVec.ofNat 64 H + BitVec.ofNat 64 dB0)) = true then _ else _) + _ = _
      rw [haddrB1_ok.2, hsumB_bv, hcnt0_hi, hult_hi, if_neg (by simp only [hhi_lt, decide_false]; decide)]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 91)) 100#64
    have hstSA1 := symRun_reloc wuSymHaveSA1 wuIndepHaveSA1 hsub1 s5a hs5a_pc trivial
    set s5b := wuSymHaveSA1.res.st.toState s5a (wuSymHaveSA1.res.pc.eval s5a + (base + BitVec.ofNat 64 (4 * 116) - 0x1000#64))
    have hs5b_reg' : RegsPreserved [] s5a s5b := SymState.regsPreserved wuPresHaveSA1 s5a _
    have hs5b_reg : RegsPreserved [.x6, .x7, .x9, .x15, .x16, .x17, .x22, .x28, .x29, .x30, .x31] s5 s5b :=
      hs5a_reg.trans hs5b_reg' (fun _ h => h) (by decide)
    have hs5b_mem : ∀ a, s5b.getMem a = s5.getMem a := fun a => (SymState.memEq_of_nil wuMemNilHaveSA1 s5a _ a).trans (hs5a_mem a)
    by_cases hhi_eq : rem / 2 ^ 64 = cnt0 / 2 ^ 64
    · have hne_f : (BitVec.ofNat 64 (rem / 2 ^ 64) != BitVec.ofNat 64 (cnt0 / 2 ^ 64)) = false := by rw [hhi_eq]; simp
      have hs5b_pc : s5b.pc = base + BitVec.ofNat 64 (4 * 117) := by
        simp only [s5b, SymState.toState_pc, wuSymHaveSA1.res, E.eval, BinOp.eval, CmpOp.eval,
          (hs5a_reg .x12 (by decide)).trans hs5_a2, hs5a_t6, hne_f, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 116)) 4#64
      have hstSA2 := symRun_reloc wuSymHaveSA2 wuIndepHaveSA2 hsub2 s5b hs5b_pc trivial
      set s5c := wuSymHaveSA2.res.st.toState s5b (wuSymHaveSA2.res.pc.eval s5b + (base + BitVec.ofNat 64 (4 * 117) - 0x1000#64))
      have hs5c_reg' : RegsPreserved [] s5b s5c := SymState.regsPreserved wuPresHaveSA2 s5b _
      have hs5c_reg : RegsPreserved [.x6, .x7, .x9, .x15, .x16, .x17, .x22, .x28, .x29, .x30, .x31] s5 s5c :=
        hs5b_reg.trans hs5c_reg' (fun _ h => h) (by decide)
      have hs5c_mem : ∀ a, s5c.getMem a = s5.getMem a := fun a => (SymState.memEq_of_nil wuMemNilHaveSA2 s5b _ a).trans (hs5b_mem a)
      have hs5b_t5 : s5b.getReg .x30 = BitVec.ofNat 64 (cnt0 % 2 ^ 64) := (hs5b_reg' .x30 (by decide)).trans hs5a_t5
      have hult_lo : BitVec.ult (BitVec.ofNat 64 (rem % 2 ^ 64)) (BitVec.ofNat 64 (cnt0 % 2 ^ 64)) =
          decide (rem % 2 ^ 64 < cnt0 % 2 ^ 64) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
      by_cases hlo_lt : rem % 2 ^ 64 < cnt0 % 2 ^ 64
      · have hlt_c0 : rem < cnt0 := by omega
        have hs5c_pc : s5c.pc = base + BitVec.ofNat 64 (4 * 144) := by
          simp only [s5c, SymState.toState_pc, wuSymHaveSA2.res, E.eval, BinOp.eval, CmpOp.eval,
            (hs5b_reg .x11 (by decide)).trans hs5_a1, hs5b_t5, hult_lo, hlo_lt, decide_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 117)) 108#64
        refine ⟨27, 39, s5c, le_rfl, le_rfl,
          ((Steps.of_eq hstSA0 hst0_v hcy0_v).trans (Steps.of_eq hstSA1 rfl rfl)).trans (Steps.of_eq hstSA2 rfl rfl),
          by rw [if_pos hlt_c0]; exact hs5c_pc,
          (hs5c_reg' .x9 (by decide)).trans ((hs5b_reg' .x9 (by decide)).trans hs5a_s1),
          (hs5c_reg' .x22 (by decide)).trans ((hs5b_reg' .x22 (by decide)).trans hs5a_s6),
          (hs5c_reg' .x17 (by decide)).trans ((hs5b_reg' .x17 (by decide)).trans hs5a_a7),
          (hs5c_reg' .x28 (by decide)).trans ((hs5b_reg' .x28 (by decide)).trans hs5a_t3),
          (hs5c_reg' .x30 (by decide)).trans hs5b_t5,
          (hs5c_reg' .x31 (by decide)).trans ((hs5b_reg' .x31 (by decide)).trans hs5a_t6),
          hs5c_reg, hs5c_mem⟩
      · have hge_c0 : ¬ rem < cnt0 := by omega
        have hs5c_pc : s5c.pc = base + BitVec.ofNat 64 (4 * 118) := by
          simp only [s5c, SymState.toState_pc, wuSymHaveSA2.res, E.eval, BinOp.eval, CmpOp.eval,
            (hs5b_reg .x11 (by decide)).trans hs5_a1, hs5b_t5, hult_lo, hlo_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 117)) 4#64
        refine ⟨27, 39, s5c, le_rfl, le_rfl,
          ((Steps.of_eq hstSA0 hst0_v hcy0_v).trans (Steps.of_eq hstSA1 rfl rfl)).trans (Steps.of_eq hstSA2 rfl rfl),
          by rw [if_neg hge_c0]; exact hs5c_pc,
          (hs5c_reg' .x9 (by decide)).trans ((hs5b_reg' .x9 (by decide)).trans hs5a_s1),
          (hs5c_reg' .x22 (by decide)).trans ((hs5b_reg' .x22 (by decide)).trans hs5a_s6),
          (hs5c_reg' .x17 (by decide)).trans ((hs5b_reg' .x17 (by decide)).trans hs5a_a7),
          (hs5c_reg' .x28 (by decide)).trans ((hs5b_reg' .x28 (by decide)).trans hs5a_t3),
          (hs5c_reg' .x30 (by decide)).trans hs5b_t5,
          (hs5c_reg' .x31 (by decide)).trans ((hs5b_reg' .x31 (by decide)).trans hs5a_t6),
          hs5c_reg, hs5c_mem⟩
    · have hge_c0 : ¬ rem < cnt0 := by omega
      have hne_t : (BitVec.ofNat 64 (rem / 2 ^ 64) != BitVec.ofNat 64 (cnt0 / 2 ^ 64)) = true := by
        have hne_bv : BitVec.ofNat 64 (rem / 2 ^ 64) ≠ BitVec.ofNat 64 (cnt0 / 2 ^ 64) := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hhi_eq this
        simp only [bne_iff_ne]; exact hne_bv
      have hs5b_pc : s5b.pc = base + BitVec.ofNat 64 (4 * 118) := by
        simp only [s5b, SymState.toState_pc, wuSymHaveSA1.res, E.eval, BinOp.eval, CmpOp.eval,
          (hs5a_reg .x12 (by decide)).trans hs5_a2, hs5a_t6, hne_t, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 116)) 8#64
      refine ⟨26, 38, s5b, by omega, by omega,
        (Steps.of_eq hstSA0 hst0_v hcy0_v).trans (Steps.of_eq hstSA1 rfl rfl),
        by rw [if_neg hge_c0]; exact hs5b_pc,
        (hs5b_reg' .x9 (by decide)).trans hs5a_s1, (hs5b_reg' .x22 (by decide)).trans hs5a_s6,
        (hs5b_reg' .x17 (by decide)).trans hs5a_a7, (hs5b_reg' .x28 (by decide)).trans hs5a_t3,
        (hs5b_reg' .x30 (by decide)).trans hs5a_t5, (hs5b_reg' .x31 (by decide)).trans hs5a_t6,
        hs5b_reg, hs5b_mem⟩

/-! ### Main theorem `wotsUnrank_spec` + `signImage` / `verifyImage` wrappers -/

/-- Complete specification of `wots_unrank` (`178` words, `≤ wotsUnrankMaxCycles l` = `4,985` on layers 0, 1 and
    `4,192` on layers 2, 3; the donor's bounds were `5,200` / `4,400`):
    given layer `l < 4` in `a0`, 128-bit `rank < N_HTX l` in `(a1, a2)`, the DP/prefix table
    `WotsDpTableAt (wotsGrpOfLayer l) s`, and `HT_PARAMS[l].N_HTX_{lo,hi}`, writes
    `Carry1.unrankWots l rank` to `[ADDR_DIGITS, ADDR_DIGITS + htL l)` and returns
    `step1Idx l (unrankWots l rank)` in `a0`, preserving all callee-saved registers
    (`ra, sp, s0..s11`) and all memory outside `[0x1300, 0x1318)` and `[sp - 96, sp)`. -/
theorem wotsUnrank_spec {image : Image} {base : Word}
    (hcode   : CodeAt image base wotsUnrankCode)
    (hcodeDm : CodeAt image (base - 284#64) divmod128_64Code)
    (hcodeH0 : CodeAt image (base - 224#64) unrankHalf0Code)
    (hcodeH1 : CodeAt image (base - 144#64) unrankHalf1Code)
    (l rank : Nat) (hl : l < 4) (hrank : rank < N_HTX l)
    (s : MachineState) (hpc : s.pc = base)
    (hdp : WotsDpTableAt (wotsGrpOfLayer l) s)
    (hsp : SpWotsUnrankOk (s.getReg .x2))
    (hmNlo : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 32#64) = BitVec.ofNat 64 (N_HTX l))
    (hmNhi : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64)) :
    ∃ steps cyc t,
      steps ≤ wotsUnrankMaxCycles l ∧
      cyc ≤ wotsUnrankMaxCycles l ∧
      Steps image s steps cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (step1Idx l (Carry1.unrankWots l rank)) ∧
      RegsPreserved wotsUnrankClob s t ∧
      MemEqOutside [(0x1300, 0x1318), ((s.getReg .x2).toNat - 96, (s.getReg .x2).toNat)] s t ∧
      (∀ i (hi : i < htL l),
        t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) =
          BitVec.ofNat 8 (Carry1.unrankWots l rank ⟨i, by have := htL_le_24 l; omega⟩).val) := by
  set g := wotsGrpOfLayer l
  set w := wotsGrpW g; set b := wotsGrpB g; set H := wotsGrpH g; set V := wotsGrpV g
  set sp := s.getReg .x2
  have hlp := wotsLayerParams l hl
  have hsubEpil : CodeAt image (base + BitVec.ofNat 64 (4 * 168)) wuBlkEpil := CodeAt.sub hcode 168 9 (by decide)
  have hretCode : wotsUnrankCode[177]? = some 0x00008067#32 := rfl
  -- Phase 1: Prologue (words 0..8)
  obtain ⟨s1, hst1, hs1_pc, hs1_sp, hs1_reg, hs1_mem_out, hs1_saved⟩ := wu_phase_prol hcode s hpc hsp
  have hsp'_tn : (sp + 0xffffffffffffffc0#64).toNat = sp.toNat - 64 := by
    have h64 : sp + 0xffffffffffffffc0#64 = sp - 64#64 := by
      rw [BitVec.sub_eq_add_neg]; apply congrArg (sp + ·); decide
    rw [h64, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]
    have := hsp.1; omega
  have hsp'_ok : 0x1f0000 ≤ (sp + 0xffffffffffffffc0#64).toNat ∧
      (sp + 0xffffffffffffffc0#64).toNat ≤ SEL_LO ∧
      (sp + 0xffffffffffffffc0#64).toNat % 8 = 0 := by
    rw [hsp'_tn]
    have h1 := hsp.1; have h2 := hsp.2.1; have h3 := hsp.2.2
    exact ⟨by omega, by omega, by omega⟩
  have hsp_lo : 0x1f0040 ≤ (s.getReg .x2).toNat := hsp.1
  have hdp1 : WotsDpTableAt g s1 := hdp.of_memEqOutside hs1_mem_out (by
    intro r hr; simp at hr; subst hr; right; by_cases hg : g = 0 <;> simp [wotsGrpEnd, hg] <;> omega)
  have hmNlo1 : s1.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 32#64) = BitVec.ofNat 64 (N_HTX l % 2 ^ 64) := by
    rw [hs1_mem_out _ (by intro r hr; simp at hr; subst hr
                          have : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 32#64).toNat < 0x2e00 := by
                            rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
                          omega), hmNlo]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have hmNhi1 : s1.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) := by
    rw [hs1_mem_out _ (by intro r hr; simp at hr; subst hr
                          have : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 40#64).toNat < 0x2e00 := by
                            rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
                          omega), hmNhi]
  -- Phase 2: Find (sA, rem) (words 9..90)
  obtain ⟨stF, cyF, s5, sA, rem, hstF_le, hcyF_le, hstF, hs5_pc, hsA_le, hfindSA, hrem_lt_cnt,
      hs5_t0, hs5_s0, hs5_s1, hs5_a1, hs5_a2, hs5_s2, hs5_s3, hs5_s4, hs5_s5, hs5_reg, hs5_mem⟩ :=
    wu_phase_find_sa hcode l rank hl hrank s1 hs1_pc hdp1 hmNlo1 hmNhi1
      ((hs1_reg .x10 (by decide)).trans ha0) ((hs1_reg .x11 (by decide)).trans ha1) ((hs1_reg .x12 (by decide)).trans ha2)
  -- Phase 3: Compute cnt0, sumB, dB0 and branch (words 91..117)
  have hdp5 : WotsDpTableAt g s5 := hdp1.of_getMem_eq (fun a _ _ => hs5_mem a)
  obtain ⟨stH, cyH, sM, hstH_le, hcyH_le, hstH, hsM_pc, hsM_s1, hsM_s6, hsM_a7, hsM_t3, hsM_t5, hsM_t6, hsM_reg, hsM_mem⟩ :=
    wu_phase_havesa hcode g sA rem hsA_le hrem_lt_cnt s5 hs5_pc hdp5 hs5_t0 hs5_s0 hs5_s1 hs5_a1 hs5_a2 hs5_s2 hs5_s4 hs5_s5
  have hdpM : WotsDpTableAt g sM := hdp5.of_getMem_eq (fun a _ _ => hsM_mem a)
  have hspM : sM.getReg .x2 = sp + 0xffffffffffffffc0#64 :=
    (hsM_reg .x2 (by decide)).trans ((hs5_reg .x2 (by decide)).trans hs1_sp)
  have hu_eq : Carry1.unrankWots l rank = Carry1.listToWotsDigits (unrankMitm w b H V rank) := by
    unfold Carry1.unrankWots; rw [hlp.2.1, hlp.1, hlp.2.2.1, hlp.2.2.2.1]
  -- Phase 4: Branch c0 / c1 (words 118..167) -> opaque sE at w168
  obtain ⟨stC, cyC, sE, hstC_le, hcyC_le, hstC, hsE_pc, hsE_a0, hsE_reg, hsE_mem, hsE_bytes⟩ :
      ∃ stC cyC sE, stC ≤ 712 + 40 * H + 7 * V ∧ cyC ≤ 712 + 40 * H + 7 * V ∧
        Steps image sM stC cyC sE ∧
        sE.pc = base + BitVec.ofNat 64 (4 * 168) ∧
        sE.getReg .x10 = BitVec.ofNat 64 (step1Idx l (Carry1.unrankWots l rank)) ∧
        RegsPreserved (wotsUnrankClob ++ [.x1, .x9]) sM sE ∧
        MemEqOutside [(0x1300, 0x1318), ((sp + 0xffffffffffffffc0#64).toNat - 32, (sp + 0xffffffffffffffc0#64).toNat)] sM sE ∧
        (∀ i < 2 * H, sE.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = BitVec.ofNat 8 ((unrankMitm w b H V rank).getD i 0)) := by
    set cnt0 := mitmCnt0 w b H V sA
    set sB := V - sA
    set dB0 := dpCnt w b H 0 sB
    set sumB := dB0 + dp1H w b H sB
    by_cases hlt_c0 : rem < cnt0
    · rw [if_pos hlt_c0] at hsM_pc
      obtain ⟨stC, cyC, sE, hstC_le, hcyC_le, hstC, hsE_pc, hsE_a0, hsE_reg, hsE_mem, hsE_bytes⟩ :=
        wu_branch_c0 hcode hcodeDm hcodeH0 hcodeH1 l sA rem hl hsA_le hlt_c0 sM hdpM
          (by rw [hspM]; exact hsp'_ok) hsM_pc
          ((hsM_reg .x8 (by decide)).trans hs5_s0) hsM_s1
          ((hsM_reg .x11 (by decide)).trans hs5_a1) ((hsM_reg .x12 (by decide)).trans hs5_a2)
          hsM_a7 ((hsM_reg .x18 (by decide)).trans hs5_s2) ((hsM_reg .x19 (by decide)).trans hs5_s3)
          ((hsM_reg .x20 (by decide)).trans hs5_s4) ((hsM_reg .x21 (by decide)).trans hs5_s5)
          hsM_s6 hsM_t3
      have hmitm : unrankMitm w b H V rank =
          unrankHalf0 w b H sA (rem / sumB) ++
            (if rem % sumB < dB0 then unrankHalf0 w b H sB (rem % sumB) else unrankHalf1 w b H sB (rem % sumB - dB0)) := by
        have hlt_c0' : rem < dpCnt w b H 0 sA * (dpCnt w b H 0 (V - sA) + dp1H w b H (V - sA)) := hlt_c0
        unfold unrankMitm; rw [hfindSA]; dsimp only; rw [if_pos hlt_c0']
      rw [hspM] at hsE_mem
      exact ⟨stC, cyC, sE, hstC_le, hcyC_le, hstC, hsE_pc, by rw [hu_eq, hmitm]; exact hsE_a0, hsE_reg, hsE_mem, by rw [hmitm]; exact hsE_bytes⟩
    · rw [if_neg hlt_c0] at hsM_pc
      obtain ⟨stC, cyC, sE, hstC_le, hcyC_le, hstC, hsE_pc, hsE_a0, hsE_reg, hsE_mem, hsE_bytes⟩ :=
        wu_branch_c1 hcode hcodeDm hcodeH0 hcodeH1 l sA rem hl hsA_le (by change cnt0 ≤ rem; omega) hrem_lt_cnt sM hdpM
          (by rw [hspM]; exact hsp'_ok) hsM_pc
          ((hsM_reg .x8 (by decide)).trans hs5_s0) hsM_s1
          ((hsM_reg .x11 (by decide)).trans hs5_a1) ((hsM_reg .x12 (by decide)).trans hs5_a2)
          hsM_a7 ((hsM_reg .x18 (by decide)).trans hs5_s2) ((hsM_reg .x19 (by decide)).trans hs5_s3)
          ((hsM_reg .x20 (by decide)).trans hs5_s4) ((hsM_reg .x21 (by decide)).trans hs5_s5)
          hsM_s6 hsM_t5 hsM_t6
      have hmitm : unrankMitm w b H V rank =
          unrankHalf1 w b H sA ((rem - cnt0) / dB0) ++ unrankHalf0 w b H sB ((rem - cnt0) % dB0) := by
        have hlt_c0' : ¬rem < dpCnt w b H 0 sA * (dpCnt w b H 0 (V - sA) + dp1H w b H (V - sA)) := hlt_c0
        unfold unrankMitm; rw [hfindSA]; dsimp only; rw [if_neg hlt_c0']; rfl
      rw [hspM] at hsE_mem
      exact ⟨stC, cyC, sE, hstC_le, hcyC_le, hstC, hsE_pc, by rw [hu_eq, hmitm]; exact hsE_a0, hsE_reg, hsE_mem, by rw [hmitm]; exact hsE_bytes⟩
  -- Phase 5: Epilogue (words 168..177)
  have hkeep : ∀ k ≤ 64, sE.getMem (sp - BitVec.ofNat 64 k) = s1.getMem (sp - BitVec.ofNat 64 k) := by
    intro k hk
    rw [hsE_mem _ (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl
                      · right; rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; have := hsp.1; omega
                      · right; rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), hsp'_tn]; have := hsp.1; omega),
        hsM_mem, hs5_mem]
  have hsavedE := (And.intro ((hkeep 64 (by omega)).trans hs1_saved.1)
                  (And.intro ((hkeep 56 (by omega)).trans hs1_saved.2.1)
                  (And.intro ((hkeep 48 (by omega)).trans hs1_saved.2.2.1)
                  (And.intro ((hkeep 40 (by omega)).trans hs1_saved.2.2.2.1)
                  (And.intro ((hkeep 32 (by omega)).trans hs1_saved.2.2.2.2.1)
                  (And.intro ((hkeep 24 (by omega)).trans hs1_saved.2.2.2.2.2.1)
                  (And.intro ((hkeep 16 (by omega)).trans hs1_saved.2.2.2.2.2.2.1)
                             ((hkeep 8 (by omega)).trans hs1_saved.2.2.2.2.2.2.2))))))))
  have hsE_sp : sE.getReg .x2 = sp + 0xffffffffffffffc0#64 := (hsE_reg .x2 (by decide)).trans hspM
  have hreg_0E : RegsPreserved (wotsUnrankClob ++ [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22]) s sE := by
    intro r hr
    have h1 : r ∉ (wotsUnrankClob ++ [.x1, .x9]) := by cases r <;> first | exact absurd hr (by decide) | decide
    have h2 : r ∉ ([.x6, .x7, .x9, .x15, .x16, .x17, .x22, .x28, .x29, .x30, .x31] : List Reg) := by
      cases r <;> first | exact absurd hr (by decide) | decide
    have h3 : r ∉ (wotsUnrankClob ++ [.x8, .x9, .x18, .x19, .x20, .x21, .x22]) := by
      cases r <;> first | exact absurd hr (by decide) | decide
    have h4 : r ∉ ([.x2] : List Reg) := by cases r <;> first | exact absurd hr (by decide) | decide
    exact (hsE_reg r h1).trans ((hsM_reg r h2).trans ((hs5_reg r h3).trans (hs1_reg r h4)))
  obtain ⟨t, hstEp, ht_pc, ht_a0, ht_reg, ht_mem⟩ :=
    wu_epilogue hcode hsubEpil hretCode sp hsp s sE rfl hsE_pc hsE_sp hsavedE hreg_0E
  have hstAll := (((hst1.trans hstF).trans hstH).trans hstC).trans hstEp
  have hmax : 9 + stF + stH + stC + 10 ≤ wotsUnrankMaxCycles l ∧
              9 + cyF + cyH + cyC + 10 ≤ wotsUnrankMaxCycles l := by
    by_cases hl2 : l < 2
    · have hg0 : g = 0 := by simp [g, wotsGrpOfLayer, hl2]
      have hH0 : H = 10 := by simp [H, wotsGrpH, hg0]
      have hV0 : V = 521 := by simp [V, wotsGrpV, hg0]
      simp only [wotsUnrankMaxCycles, hl2, ↓reduceIte]; omega
    · have hg1 : g = 1 := by simp [g, wotsGrpOfLayer, hl2]
      have hH1 : H = 11 := by simp [H, wotsGrpH, hg1]
      have hV1 : V = 402 := by simp [V, wotsGrpV, hg1]
      simp only [wotsUnrankMaxCycles, hl2, ↓reduceIte]; omega
  refine ⟨9 + stF + stH + stC + 10, 9 + cyF + cyH + cyC + 10, t,
    hmax.1, hmax.2, Steps.of_eq hstAll (by omega) (by omega), ht_pc, ht_a0.trans hsE_a0, ht_reg, ?_, ?_⟩
  · intro a ha
    have ha1 := ha (0x1300, 0x1318) (by simp)
    have ha2 := ha (sp.toNat - 96, sp.toNat) (by simp)
    rw [ht_mem, hsE_mem a (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                              rcases hrng with rfl | rfl
                              · exact ha1
                              · dsimp only; rw [hsp'_tn]; omega),
        hsM_mem, hs5_mem, hs1_mem_out a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                            dsimp only; change a.toNat < sp.toNat - 64 ∨ sp.toNat ≤ a.toNat; omega)]
  · intro i hi
    have hiH : i < 2 * H := by rw [← hlp.2.2.2.2.1]; exact hi
    have hbyteT : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = sE.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
      simp only [MachineState.getByte, ht_mem]
    rw [hbyteT, hsE_bytes i hiH]
    have hlt80 : (unrankMitm w b H V rank).getD i 0 < 80 := by
      have hb : b < w := by by_cases hg : g = 0 <;> simp [b, w, wotsGrpB, wotsGrpW, hg]
      have hr' : rank < mitmPref w b H V (V + 1) := by rw [← hlp.2.2.2.2.2.1]; exact hrank
      have hspec := Carry1.unrankMitm_spec w b H V rank hb hr'
      have hi' : i < (unrankMitm w b H V rank).length := by omega
      have hgd : (unrankMitm w b H V rank).getD i 0 = (unrankMitm w b H V rank)[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
      have hw80 : w < 80 := by by_cases hg : g = 0 <;> simp [w, wotsGrpW, hg]
      have hmem := hspec.2.2.1 _ (List.getElem_mem hi')
      omega
    rw [hu_eq]; unfold Carry1.listToWotsDigits; dsimp only; rw [dif_pos hlt80]

/-- Convenience wrapper for `wots_unrank` on `signImage`. -/
theorem wotsUnrank_spec_sign (l rank : Nat) (hl : l < 4) (hrank : rank < N_HTX l)
    (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_wots_unrank)
    (hdp : WotsDpTableAt (wotsGrpOfLayer l) s) (hsp : SpWotsUnrankOk (s.getReg .x2))
    (hmNlo : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 32#64) = BitVec.ofNat 64 (N_HTX l))
    (hmNhi : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64)) :
    ∃ steps cyc t,
      steps ≤ wotsUnrankMaxCycles l ∧
      cyc ≤ wotsUnrankMaxCycles l ∧
      Steps signImage s steps cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (step1Idx l (Carry1.unrankWots l rank)) ∧
      RegsPreserved wotsUnrankClob s t ∧
      MemEqOutside [(0x1300, 0x1318), ((s.getReg .x2).toNat - 96, (s.getReg .x2).toNat)] s t ∧
      (∀ i (hi : i < htL l),
        t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) =
          BitVec.ofNat 8 (Carry1.unrankWots l rank ⟨i, by have := htL_le_24 l; omega⟩).val) :=
  wotsUnrank_spec codeAt_wotsUnrank_sign
    (by simpa only [show AutoLayout.SG_PC_wots_unrank - 284#64 = AutoLayout.SG_PC_divmod128_64 from rfl] using codeAt_divmod128_64_sign)
    (by simpa only [show AutoLayout.SG_PC_wots_unrank - 224#64 = AutoLayout.SG_PC_unrank_half0 from rfl] using codeAt_unrankHalf0_sign)
    (by simpa only [show AutoLayout.SG_PC_wots_unrank - 144#64 = AutoLayout.SG_PC_unrank_half1 from rfl] using codeAt_unrankHalf1_sign)
    l rank hl hrank s hpc hdp hsp hmNlo hmNhi ha0 ha1 ha2

/-- Convenience wrapper for `wots_unrank` on `verifyImage`. -/
theorem wotsUnrank_spec_verify (l rank : Nat) (hl : l < 4) (hrank : rank < N_HTX l)
    (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_wots_unrank)
    (hdp : WotsDpTableAt (wotsGrpOfLayer l) s) (hsp : SpWotsUnrankOk (s.getReg .x2))
    (hmNlo : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 32#64) = BitVec.ofNat 64 (N_HTX l))
    (hmNhi : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64)) :
    ∃ steps cyc t,
      steps ≤ wotsUnrankMaxCycles l ∧
      cyc ≤ wotsUnrankMaxCycles l ∧
      Steps verifyImage s steps cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (step1Idx l (Carry1.unrankWots l rank)) ∧
      RegsPreserved wotsUnrankClob s t ∧
      MemEqOutside [(0x1300, 0x1318), ((s.getReg .x2).toNat - 96, (s.getReg .x2).toNat)] s t ∧
      (∀ i (hi : i < htL l),
        t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) =
          BitVec.ofNat 8 (Carry1.unrankWots l rank ⟨i, by have := htL_le_24 l; omega⟩).val) :=
  wotsUnrank_spec codeAt_wotsUnrank_verify
    (by simpa only [show AutoLayout.VR_PC_wots_unrank - 284#64 = AutoLayout.VR_PC_divmod128_64 from rfl] using codeAt_divmod128_64_verify)
    (by simpa only [show AutoLayout.VR_PC_wots_unrank - 224#64 = AutoLayout.VR_PC_unrank_half0 from rfl] using codeAt_unrankHalf0_verify)
    (by simpa only [show AutoLayout.VR_PC_wots_unrank - 144#64 = AutoLayout.VR_PC_unrank_half1 from rfl] using codeAt_unrankHalf1_verify)
    l rank hl hrank s hpc hdp hsp hmNlo hmNhi ha0 ha1 ha2

end ShrincsGolfCandidate.Bgs4.Machine.UnrankWots
