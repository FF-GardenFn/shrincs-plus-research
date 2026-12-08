import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fin.Basic

/-!
# Mixed-radix signature codec (`FracCodec.lean`), Wave D kernel + `S = 2,874 B` instance

Derived from the accepted 2,881-byte leader's file (organizer repository, Apache License 2.0); carry1 changes only
the final section. The generic kernel below is unchanged from Wave D.
The final section `Inst2899` pins the `S = 2,874 B` (carry1) SMALL radix multiset (`M_c = 138·2^121`,
`M_a = 138·2^120`, true-width step-1 `M_1 = 150·2^121`, raw 97-bit `R`, full PR counter radices
`[1208151, 1208151, 1136753, 1136753]`, one candidate; the top node's quotient digit `sq` of radix `64` in place of
the last base-`69` digit) and its exact bit budget `22,991 + 1 = 8·2874` (the top-node Merkle slot sends `42` raw
bits).

Scheme-independent `Nat` kernel for the Wave D wire format: `R` (96-bit), the FRAC / Merkle / 129-bit
step-1 node digits and the hypertree counters are packed into ONE canonical integer
`v < ∏ rᵢ ≤ 2^(8·S)`. Nothing here fixes `S`, the radices or their number.

* `encode rs xs = x₀ + r₀·(x₁ + r₁·(x₂ + …))` (little-endian: digit 0 is least significant).
* `decode rs v = [v % r₀, (v / r₀) % r₁, …]`.
* `decodeChecked rs v = if v < ∏ rᵢ then some (decode rs v) else none`: the canonical decoder.

Main results: `encode_lt`, `decode_encode`, `encode_decode`, `valid_decode`, `decodeChecked_encode`,
`encode_of_decodeChecked` (strong unforgeability: an accepted integer is the encoding of its digits),
`decodeChecked_inj`, `validEquiv : {xs // valid rs xs} ≃ Fin (∏ rᵢ)`, and `encode_append`
(radix chunking, e.g. four base-171 digits as one base-`171⁴` digit).

The second half is the RV64IM limb kernel: `divModLimbs32` (long division of 32-bit limbs by a
`D ≤ 2³²`, `(rem << 32) | limb` then `divu`/`remu`) and `mulAddLimbs32` (`limbs·D + c`), with exact
value specs, no-overflow lemmas (`< 2⁶⁴`) and the full-codec bridges `decodeLimbs32_spec` /
`encodeLimbs32_spec`.
-/

namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.FracCodec

/-! ## Mixed radix -/

/-- Mixed-radix encoding, little-endian. Extra digits or radices are ignored. -/
def encode : List ℕ → List ℕ → ℕ
  | r :: rs, x :: xs => x + r * encode rs xs
  | _, _ => 0

/-- Mixed-radix decoding: one digit per radix. -/
def decode : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: rs, v => v % r :: decode rs (v / r)

/-- `xs` is a digit vector for radices `rs`: same length and `xᵢ < rᵢ`. -/
def valid : List ℕ → List ℕ → Bool
  | [], [] => true
  | r :: rs, x :: xs => decide (x < r) && valid rs xs
  | _, _ => false

@[simp] theorem encode_nil_left (xs : List ℕ) : encode [] xs = 0 := by cases xs <;> rfl
@[simp] theorem encode_cons (r x : ℕ) (rs xs : List ℕ) :
    encode (r :: rs) (x :: xs) = x + r * encode rs xs := rfl
@[simp] theorem decode_nil (v : ℕ) : decode [] v = [] := rfl
@[simp] theorem decode_cons (r : ℕ) (rs : List ℕ) (v : ℕ) :
    decode (r :: rs) v = v % r :: decode rs (v / r) := rfl

theorem valid_cons {r x : ℕ} {rs xs : List ℕ} :
    valid (r :: rs) (x :: xs) = true ↔ x < r ∧ valid rs xs = true := by
  simp [valid]

theorem valid_length {rs xs : List ℕ} (h : valid rs xs = true) : xs.length = rs.length := by
  induction rs generalizing xs with
  | nil => cases xs with
    | nil => rfl
    | cons _ _ => simp [valid] at h
  | cons r rs ih => cases xs with
    | nil => simp [valid] at h
    | cons x xs => simp [ih (valid_cons.mp h).2]

@[simp] theorem length_decode (rs : List ℕ) (v : ℕ) : (decode rs v).length = rs.length := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih => simp [ih]

/-- A valid digit vector encodes below the radix product. -/
theorem encode_lt {rs xs : List ℕ} (h : valid rs xs = true) : encode rs xs < rs.prod := by
  induction rs generalizing xs with
  | nil => cases xs with
    | nil => simp
    | cons _ _ => simp [valid] at h
  | cons r rs ih => cases xs with
    | nil => simp [valid] at h
    | cons x xs =>
      obtain ⟨hx, hv⟩ := valid_cons.mp h
      have he := ih hv
      rw [encode_cons, List.prod_cons]
      calc x + r * encode rs xs < r + r * encode rs xs := by omega
        _ = r * (encode rs xs + 1) := by ring
        _ ≤ r * rs.prod := Nat.mul_le_mul_left r he

/-- Decoding inverts encoding on valid digit vectors. -/
theorem decode_encode {rs xs : List ℕ} (h : valid rs xs = true) : decode rs (encode rs xs) = xs := by
  induction rs generalizing xs with
  | nil => cases xs with
    | nil => rfl
    | cons _ _ => simp [valid] at h
  | cons r rs ih => cases xs with
    | nil => simp [valid] at h
    | cons x xs =>
      obtain ⟨hx, hv⟩ := valid_cons.mp h
      have hr : 0 < r := by omega
      rw [encode_cons, decode_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
        Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hx, Nat.zero_add, ih hv]

/-- Encoding inverts decoding below the radix product (canonical range). -/
theorem encode_decode {rs : List ℕ} {v : ℕ} (h : v < rs.prod) : encode rs (decode rs v) = v := by
  induction rs generalizing v with
  | nil => simp at h; subst h; rfl
  | cons r rs ih =>
    rw [List.prod_cons] at h
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    have hq : v / r < rs.prod := (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [Nat.mul_comm])
    rw [decode_cons, encode_cons, ih hq, Nat.mod_add_div]

/-- Decoded digits are valid below the radix product. -/
theorem valid_decode {rs : List ℕ} {v : ℕ} (h : v < rs.prod) : valid rs (decode rs v) = true := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih =>
    rw [List.prod_cons] at h
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    have hq : v / r < rs.prod := (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [Nat.mul_comm])
    exact valid_cons.mpr ⟨Nat.mod_lt v hr, ih hq⟩

/-! ## Canonical decoder -/

/-- The canonical decoder: rejects every integer outside `[0, ∏ rᵢ)`. -/
def decodeChecked (rs : List ℕ) (v : ℕ) : Option (List ℕ) :=
  if v < rs.prod then some (decode rs v) else none

theorem decodeChecked_encode {rs xs : List ℕ} (h : valid rs xs = true) :
    decodeChecked rs (encode rs xs) = some xs := by
  simp [decodeChecked, encode_lt h, decode_encode h]

/-- Strong unforgeability of the wire integer: an accepted `v` is exactly the encoding of the
    digits it decodes to, and those digits are valid. -/
theorem encode_of_decodeChecked {rs xs : List ℕ} {v : ℕ} (h : decodeChecked rs v = some xs) :
    encode rs xs = v ∧ valid rs xs = true := by
  unfold decodeChecked at h
  split_ifs at h with hv
  cases h
  exact ⟨encode_decode hv, valid_decode hv⟩

theorem decodeChecked_inj {rs xs : List ℕ} {v v' : ℕ} (h : decodeChecked rs v = some xs)
    (h' : decodeChecked rs v' = some xs) : v = v' :=
  (encode_of_decodeChecked h).1.symm.trans (encode_of_decodeChecked h').1

theorem decodeChecked_eq_none {rs : List ℕ} {v : ℕ} :
    decodeChecked rs v = none ↔ rs.prod ≤ v := by
  unfold decodeChecked; split_ifs with hv <;> simp <;> omega

/-- Valid digit vectors are in bijection with `Fin (∏ rᵢ)`. -/
def validEquiv (rs : List ℕ) : {xs : List ℕ // valid rs xs = true} ≃ Fin rs.prod where
  toFun xs := ⟨encode rs xs.1, encode_lt xs.2⟩
  invFun v := ⟨decode rs v.1, valid_decode v.2⟩
  left_inv xs := Subtype.ext (decode_encode xs.2)
  right_inv v := Fin.ext (encode_decode v.2)

/-- Byte budget: if the radix product fits `S` bytes, so does every encoding. -/
theorem encode_lt_bytes {rs xs : List ℕ} {S : ℕ} (h : valid rs xs = true)
    (hS : rs.prod ≤ 2 ^ (8 * S)) : encode rs xs < 2 ^ (8 * S) :=
  lt_of_lt_of_le (encode_lt h) hS

/-! ## Radix chunking -/

theorem encode_append {rs₁ xs₁ : List ℕ} (rs₂ xs₂ : List ℕ) (h : xs₁.length = rs₁.length) :
    encode (rs₁ ++ rs₂) (xs₁ ++ xs₂) = encode rs₁ xs₁ + rs₁.prod * encode rs₂ xs₂ := by
  induction rs₁ generalizing xs₁ with
  | nil => cases xs₁ with
    | nil => simp
    | cons _ _ => simp at h
  | cons r rs ih => cases xs₁ with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, encode_cons, ih h, List.prod_cons]
      ring

theorem valid_append {rs₁ xs₁ rs₂ xs₂ : List ℕ} (h₁ : valid rs₁ xs₁ = true)
    (h₂ : valid rs₂ xs₂ = true) : valid (rs₁ ++ rs₂) (xs₁ ++ xs₂) = true := by
  induction rs₁ generalizing xs₁ with
  | nil => cases xs₁ with
    | nil => simpa using h₂
    | cons _ _ => simp [valid] at h₁
  | cons r rs ih => cases xs₁ with
    | nil => simp [valid] at h₁
    | cons x xs =>
      obtain ⟨hx, hv⟩ := valid_cons.mp h₁
      exact valid_cons.mpr ⟨hx, ih hv⟩

/-- A block of digits under radices `rs₁` is one digit under the chunk radix `∏ rs₁`:
    `encode (rs₁ ++ rs₂) (xs₁ ++ xs₂) = encode (∏ rs₁ :: rs₂) (encode rs₁ xs₁ :: xs₂)`. -/
theorem encode_chunk {rs₁ xs₁ : List ℕ} (rs₂ xs₂ : List ℕ) (h : xs₁.length = rs₁.length) :
    encode (rs₁ ++ rs₂) (xs₁ ++ xs₂) = encode (rs₁.prod :: rs₂) (encode rs₁ xs₁ :: xs₂) := by
  rw [encode_append _ _ h, encode_cons]

/-! ## RV64IM 32-bit limb kernel -/

/-- Little-endian value of 32-bit limbs. -/
def ofLimbs : List ℕ → ℕ
  | [] => 0
  | l :: ls => l + 2 ^ 32 * ofLimbs ls

@[simp] theorem ofLimbs_nil : ofLimbs [] = 0 := rfl
@[simp] theorem ofLimbs_cons (l : ℕ) (ls : List ℕ) : ofLimbs (l :: ls) = l + 2 ^ 32 * ofLimbs ls :=
  rfl

/-- Every limb is a `UInt32` value. -/
def LimbsOK (ls : List ℕ) : Prop := ∀ l ∈ ls, l < 2 ^ 32

theorem ofLimbs_lt {ls : List ℕ} (h : LimbsOK ls) : ofLimbs ls < 2 ^ (32 * ls.length) := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have hl : l < 2 ^ 32 := h l (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    rw [ofLimbs_cons, List.length_cons, Nat.mul_succ, pow_add]
    calc l + 2 ^ 32 * ofLimbs ls < 2 ^ 32 + 2 ^ 32 * ofLimbs ls := by omega
      _ = 2 ^ 32 * (ofLimbs ls + 1) := by ring
      _ ≤ 2 ^ 32 * 2 ^ (32 * ls.length) := Nat.mul_le_mul_left _ ht
      _ = 2 ^ (32 * ls.length) * 2 ^ 32 := Nat.mul_comm _ _

/-- Long division of a little-endian limb vector by `D`, most significant limb first:
    `cur = (rem << 32) | limb; q = cur / D; rem = cur % D`. Returns (quotient limbs, remainder). -/
def divModLimbs32 (D : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | l :: ls =>
    let qr := divModLimbs32 D ls
    ((qr.2 * 2 ^ 32 + l) / D :: qr.1, (qr.2 * 2 ^ 32 + l) % D)

@[simp] theorem length_divModLimbs32 (D : ℕ) (ls : List ℕ) :
    (divModLimbs32 D ls).1.length = ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [divModLimbs32, ih]

/-- Exact value spec of one long-division pass. -/
theorem divModLimbs32_spec {D : ℕ} (hD : 0 < D) (ls : List ℕ) :
    ofLimbs (divModLimbs32 D ls).1 = ofLimbs ls / D ∧ (divModLimbs32 D ls).2 = ofLimbs ls % D := by
  induction ls with
  | nil => simp [divModLimbs32]
  | cons l ls ih =>
    obtain ⟨hq, hr⟩ := ih
    set V := ofLimbs ls
    set cur := (divModLimbs32 D ls).2 * 2 ^ 32 + l with hcur
    have hsplit : l + 2 ^ 32 * V = cur + D * (2 ^ 32 * (V / D)) := by
      rw [hcur, hr]
      have := Nat.mod_add_div V D
      calc l + 2 ^ 32 * V = l + 2 ^ 32 * (V % D + D * (V / D)) := by rw [this]
        _ = V % D * 2 ^ 32 + l + D * (2 ^ 32 * (V / D)) := by ring
    simp only [divModLimbs32, ofLimbs_cons]
    rw [← hcur, hq, hsplit, Nat.add_mul_div_left _ _ hD, Nat.add_mul_mod_self_left]
    exact ⟨rfl, rfl⟩

/-- One division step never overflows 64 bits and yields a 32-bit quotient limb. -/
theorem divStep_noOverflow {D r l : ℕ} (hr : r < D) (hD : D ≤ 2 ^ 32) (hl : l < 2 ^ 32) :
    r * 2 ^ 32 + l < 2 ^ 64 ∧ (r * 2 ^ 32 + l) / D < 2 ^ 32 := by
  have hD0 : 0 < D := by omega
  have hcur : r * 2 ^ 32 + l < D * 2 ^ 32 := by
    have : (r + 1) * 2 ^ 32 ≤ D * 2 ^ 32 := Nat.mul_le_mul_right _ hr
    nlinarith
  refine ⟨?_, (Nat.div_lt_iff_lt_mul hD0).mpr (by rw [Nat.mul_comm (2 ^ 32) D]; exact hcur)⟩
  calc r * 2 ^ 32 + l < D * 2 ^ 32 := hcur
    _ ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ hD
    _ = 2 ^ 64 := by norm_num

/-- Long division keeps 32-bit limbs, and its remainder is `< D`. -/
theorem divModLimbs32_ok {D : ℕ} (hD0 : 0 < D) (hD : D ≤ 2 ^ 32) {ls : List ℕ} (h : LimbsOK ls) :
    LimbsOK (divModLimbs32 D ls).1 ∧ (divModLimbs32 D ls).2 < D := by
  induction ls with
  | nil => exact ⟨fun _ hx => by simp [divModLimbs32] at hx, by simp [divModLimbs32]; omega⟩
  | cons l ls ih =>
    obtain ⟨hq, hr⟩ := ih (fun x hx => h x (by simp [hx]))
    have hl : l < 2 ^ 32 := h l (by simp)
    refine ⟨?_, Nat.mod_lt _ hD0⟩
    intro x hx
    simp only [divModLimbs32, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (divStep_noOverflow hr hD hl).2
    · exact hq x hx

/-- Multiply a little-endian limb vector by `D` and add `c`, low limb first:
    `t = limb·D + carry; limb' = t & 0xffffffff; carry = t >> 32`. Returns (limbs, final carry). -/
def mulAddLimbs32 (D : ℕ) : List ℕ → ℕ → List ℕ × ℕ
  | [], c => ([], c)
  | l :: ls, c =>
    let rest := mulAddLimbs32 D ls ((l * D + c) / 2 ^ 32)
    ((l * D + c) % 2 ^ 32 :: rest.1, rest.2)

@[simp] theorem length_mulAddLimbs32 (D : ℕ) (ls : List ℕ) (c : ℕ) :
    (mulAddLimbs32 D ls c).1.length = ls.length := by
  induction ls generalizing c with
  | nil => rfl
  | cons l ls ih => simp [mulAddLimbs32, ih]

/-- Exact value spec: `limbs' + 2^(32·n)·carry' = limbs·D + c`. -/
theorem mulAddLimbs32_spec (D : ℕ) (ls : List ℕ) (c : ℕ) :
    ofLimbs (mulAddLimbs32 D ls c).1 + 2 ^ (32 * ls.length) * (mulAddLimbs32 D ls c).2 =
      ofLimbs ls * D + c := by
  induction ls generalizing c with
  | nil => simp [mulAddLimbs32]
  | cons l ls ih =>
    have h := ih ((l * D + c) / 2 ^ 32)
    simp only [mulAddLimbs32, ofLimbs_cons, List.length_cons]
    have hm := Nat.mod_add_div (l * D + c) (2 ^ 32)
    rw [Nat.mul_succ, pow_add]
    calc (l * D + c) % 2 ^ 32 + 2 ^ 32 * ofLimbs (mulAddLimbs32 D ls ((l * D + c) / 2 ^ 32)).1 +
          2 ^ (32 * ls.length) * 2 ^ 32 * (mulAddLimbs32 D ls ((l * D + c) / 2 ^ 32)).2
        = (l * D + c) % 2 ^ 32 + 2 ^ 32 *
            (ofLimbs (mulAddLimbs32 D ls ((l * D + c) / 2 ^ 32)).1 +
              2 ^ (32 * ls.length) * (mulAddLimbs32 D ls ((l * D + c) / 2 ^ 32)).2) := by ring
      _ = (l * D + c) % 2 ^ 32 + 2 ^ 32 * (ofLimbs ls * D + (l * D + c) / 2 ^ 32) := by rw [h]
      _ = ((l * D + c) % 2 ^ 32 + 2 ^ 32 * ((l * D + c) / 2 ^ 32)) + 2 ^ 32 * ofLimbs ls * D := by
          ring
      _ = (l + 2 ^ 32 * ofLimbs ls) * D + c := by rw [hm]; ring

/-- One multiply-add step never overflows 64 bits and carries a 32-bit value. -/
theorem mulAddStep_noOverflow {D l c : ℕ} (hD : D ≤ 2 ^ 32) (hl : l < 2 ^ 32) (hc : c < 2 ^ 32) :
    l * D + c < 2 ^ 64 ∧ (l * D + c) / 2 ^ 32 < 2 ^ 32 := by
  have hlD : l * D ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul (by omega) hD
  have h64 : l * D + c < 2 ^ 64 := by
    have : (2 ^ 32 - 1) * 2 ^ 32 + 2 ^ 32 = (2 : ℕ) ^ 64 := by norm_num
    omega
  exact ⟨h64, (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by norm_num at h64 ⊢; omega)⟩

theorem mulAddLimbs32_ok {D : ℕ} (hD : D ≤ 2 ^ 32) {ls : List ℕ} (h : LimbsOK ls) {c : ℕ}
    (hc : c < 2 ^ 32) : LimbsOK (mulAddLimbs32 D ls c).1 ∧ (mulAddLimbs32 D ls c).2 < 2 ^ 32 := by
  induction ls generalizing c with
  | nil => exact ⟨fun _ hx => by simp [mulAddLimbs32] at hx, hc⟩
  | cons l ls ih =>
    have hl : l < 2 ^ 32 := h l (by simp)
    obtain ⟨h1, h2⟩ := ih (fun x hx => h x (by simp [hx])) (mulAddStep_noOverflow hD hl hc).2
    refine ⟨?_, h2⟩
    intro x hx
    simp only [mulAddLimbs32, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (by norm_num)
    · exact h1 x hx

/-! ## Full codec on limbs -/

/-- Limb decoder: repeated long division, one digit per radix (low digit first). Returns the digits
    and the final quotient limbs; the canonical range check is "final quotient = 0". -/
def decodeLimbs32 : List ℕ → List ℕ → List ℕ × List ℕ
  | [], ls => ([], ls)
  | r :: rs, ls =>
    let qr := divModLimbs32 r ls
    let rest := decodeLimbs32 rs qr.1
    (qr.2 :: rest.1, rest.2)

theorem decodeLimbs32_spec {rs : List ℕ} (hrs : ∀ r ∈ rs, 0 < r) (ls : List ℕ) :
    (decodeLimbs32 rs ls).1 = decode rs (ofLimbs ls) ∧
      ofLimbs (decodeLimbs32 rs ls).2 = ofLimbs ls / rs.prod := by
  induction rs generalizing ls with
  | nil => simp [decodeLimbs32]
  | cons r rs ih =>
    have hr : 0 < r := hrs r (by simp)
    obtain ⟨hq, hrem⟩ := divModLimbs32_spec hr ls
    obtain ⟨h1, h2⟩ := ih (fun x hx => hrs x (by simp [hx])) (divModLimbs32 r ls).1
    simp only [decodeLimbs32, decode_cons, List.prod_cons]
    rw [h1, h2, hq, hrem, Nat.div_div_eq_div_mul]
    exact ⟨rfl, rfl⟩

theorem prod_pos {rs : List ℕ} (hrs : ∀ r ∈ rs, 0 < r) : 0 < rs.prod := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hrs r (by simp)) (ih (fun x hx => hrs x (by simp [hx])))

/-- The limb decoder accepts (final quotient `0`) exactly on the canonical range `v < ∏ rᵢ`, and then
    agrees with `decodeChecked`. -/
theorem decodeLimbs32_checked {rs : List ℕ} (hrs : ∀ r ∈ rs, 0 < r) (ls : List ℕ) :
    (ofLimbs (decodeLimbs32 rs ls).2 = 0 ↔ ofLimbs ls < rs.prod) ∧
      (ofLimbs (decodeLimbs32 rs ls).2 = 0 →
        decodeChecked rs (ofLimbs ls) = some (decodeLimbs32 rs ls).1) := by
  obtain ⟨h1, h2⟩ := decodeLimbs32_spec hrs ls
  have hP : 0 < rs.prod := prod_pos hrs
  have key : ofLimbs (decodeLimbs32 rs ls).2 = 0 ↔ ofLimbs ls < rs.prod := by
    rw [h2, Nat.div_eq_zero_iff]; omega
  refine ⟨key, fun h0 => ?_⟩
  simp [decodeChecked, key.mp h0, h1]

/-- Limb encoder: Horner from the most significant digit, `acc ← acc·rᵢ + xᵢ`, starting from the
    limb vector `z`. Returns the limbs and the sum of all carries out (overflow indicator). -/
def encodeLimbs32 : List ℕ → List ℕ → List ℕ → List ℕ × ℕ
  | r :: rs, x :: xs, z =>
    let inner := encodeLimbs32 rs xs z
    let o := mulAddLimbs32 r inner.1 x
    (o.1, inner.2 + o.2)
  | _, _, z => (z, 0)

@[simp] theorem length_encodeLimbs32 (rs xs z : List ℕ) :
    (encodeLimbs32 rs xs z).1.length = z.length := by
  induction rs generalizing xs with
  | nil => cases xs <;> rfl
  | cons r rs ih => cases xs with
    | nil => rfl
    | cons x xs => simp [encodeLimbs32, ih]

/-- Limb encoder correctness: if the encoding fits the limb vector, no step overflows (all carries
    are `0`) and the limbs hold exactly `encode rs xs`. -/
theorem encodeLimbs32_spec {rs xs : List ℕ} (hv : valid rs xs = true) {z : List ℕ}
    (hz : ofLimbs z = 0) (hfit : encode rs xs < 2 ^ (32 * z.length)) :
    (encodeLimbs32 rs xs z).2 = 0 ∧ ofLimbs (encodeLimbs32 rs xs z).1 = encode rs xs := by
  induction rs generalizing xs with
  | nil => cases xs with
    | nil => exact ⟨rfl, by simpa [encodeLimbs32] using hz⟩
    | cons _ _ => simp [valid] at hv
  | cons r rs ih => cases xs with
    | nil => simp [valid] at hv
    | cons x xs =>
      obtain ⟨hx, hv'⟩ := valid_cons.mp hv
      rw [encode_cons] at hfit
      have hin : encode rs xs < 2 ^ (32 * z.length) := by
        have : encode rs xs ≤ r * encode rs xs := Nat.le_mul_of_pos_left _ (by omega)
        omega
      obtain ⟨h0, hval⟩ := ih hv' hin
      have hs := mulAddLimbs32_spec r (encodeLimbs32 rs xs z).1 x
      rw [length_encodeLimbs32, hval] at hs
      have hc : (mulAddLimbs32 r (encodeLimbs32 rs xs z).1 x).2 = 0 := by
        by_contra hne
        have h1 : 2 ^ (32 * z.length) ≤ 2 ^ (32 * z.length) *
            (mulAddLimbs32 r (encodeLimbs32 rs xs z).1 x).2 :=
          Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
        have h2 : encode rs xs * r = r * encode rs xs := Nat.mul_comm _ _
        omega
      refine ⟨by simp [encodeLimbs32, h0, hc], ?_⟩
      simp only [encodeLimbs32, encode_cons]
      rw [hc, Nat.mul_zero, Nat.add_zero] at hs
      rw [hs, Nat.mul_comm, Nat.add_comm]

/-! ## `S = 2,874 B` instance (carry1 on the `2,881 B` leader, `9L5` Butterfly)

The SMALL integer holds, LSB-first, the four full PR counter digits (radices `htMaxCtr l`), the `13` step-1 slot
`hi` digits (base `150`: `9` BGS leaf guards, `4` HT step-1 chains), the `165` chain / Merkle `hi` digits
(base `69`: `45` BGS edge guards, `80` HT non-step-1 chains, `4` BGS tree auth, `36` HT auth) and the top node's
quotient digit `sq` (base `64`, Merkle slot `40` = `auth[3][8]`). `R` is a raw 97-bit field (no `hi` digit). All
factors of two go raw (`M_c = 69·2^122`, `M_a = 69·2^121`, `M_1 = 150·2^121`; the top-node slot `64·2^42`): SMALL
has `1,189` bits (`183` digits). FracCodec chunking: 4 counter passes, `3` chunks of `150^4` + `1` digit of
`150^1`, `33` chunks of `69^5`, `1` digit of `64`, then the quotient must be 0. -/

namespace Inst2899

/-- Transmitted counter radices: the full PR counter ranges `[1208151, 1208151, 1136753, 1136753]` (one
    candidate per layer). -/
def CTR_RADICES : List ℕ := [1208151, 1208151, 1136753, 1136753]

/-- Radix of the top node's quotient digit `sq` (the last SMALL digit). -/
def SQ_RADIX : ℕ := 64

/-- Number of chain-like (`M_c`), step-1 (`M_1`) and Merkle-type (`M_a`) FRAC nodes. -/
def N_CHAINLIKE : ℕ := 125
def N_STEP1 : ℕ := 13
def N_MERKLE : ℕ := 41

/-- The SMALL radix list in `WIRE_WALK` order: counters, `13` slot digits (`hiS`), `165` chain/Merkle
    digits (`hiC`), the top node's quotient digit (`SQ_RADIX`). Contract: `smallRadices 69 150`. -/
def smallRadices (hiC hiS : ℕ) : List ℕ :=
  CTR_RADICES ++ List.replicate N_STEP1 hiS ++ List.replicate (N_CHAINLIKE + N_MERKLE - 1) hiC ++ [SQ_RADIX]

theorem smallRadices_length (hiC hiS : ℕ) : (smallRadices hiC hiS).length = 183 := by
  simp only [smallRadices, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; rfl

theorem smallRadices_prod (hiC hiS : ℕ) :
    (smallRadices hiC hiS).prod = 1208151 * 1208151 * 1136753 * 1136753 * hiC ^ 165 * hiS ^ 13 * 64 := by
  simp only [smallRadices, CTR_RADICES, SQ_RADIX, N_CHAINLIKE, N_STEP1, N_MERKLE, List.prod_append,
    List.prod_replicate, List.prod_cons, List.prod_nil, Nat.reduceAdd, Nat.reduceSub]
  ring

/-- Contract split `hi ∈ [0,69)` (`radix_split`): the SMALL value has exactly 1,189 bits. -/
theorem small69_bits : 2 ^ 1188 < (smallRadices 69 150).prod ∧
    (smallRadices 69 150).prod < 2 ^ 1189 := by
  rw [smallRadices_prod]; constructor <;> decide +kernel

/-- The total: SMALL + raw `R` (97) + raw `lo` parts + one zero pad bit = 22,992 bits = `8·2874` (the top-node
    Merkle slot has `42` raw bits). -/
theorem total_bits :
    1189 + 13 * 121 + 97 + 125 * 122 + 40 * 121 + 42 + 1 = 22992 ∧ 22992 = 8 * 2874 := by decide

/-- Contract chunking: `183 = 4 + (3·4 + 1) + (33·5 + 1)` digits (the last digit is `sq`, radix `64`),
    `150^4 = 506,250,000`, `69^5 = 1,564,031,349`. -/
theorem chunking : (4 : ℕ) + (3 * 4 + 1) + (33 * 5 + 1) = 183 ∧
    150 ^ 4 = 506250000 ∧ 69 ^ 5 = 1564031349 := by decide

/-- The two splits describe the same FRAC ranges. -/
theorem radix_split_eq : 138 * 2 ^ 121 = 69 * 2 ^ 122 ∧ 138 * 2 ^ 120 = 69 * 2 ^ 121 := by
  constructor <;> norm_num

/-- `divModLimbs32` chunk divisors fit a 32-bit `divu`: four base-138 / five base-69 / four base-150
    digits, and every counter radix. -/
theorem chunk_fits : 138 ^ 4 ≤ 2 ^ 32 ∧ 69 ^ 4 ≤ 2 ^ 32 ∧ 69 ^ 5 ≤ 2 ^ 32 ∧ 150 ^ 4 ≤ 2 ^ 32 ∧
    1208151 ≤ 2 ^ 32 ∧ 1136753 ≤ 2 ^ 32 ∧ SQ_RADIX ≤ 2 ^ 32 := by decide

theorem smallRadices_pos (hiC hiS : ℕ) (hC : 0 < hiC) (hS : 0 < hiS) :
    ∀ r ∈ smallRadices hiC hiS, 0 < r := by
  intro r hr
  simp only [smallRadices, List.mem_append, List.mem_replicate, List.mem_singleton] at hr
  rcases hr with ((hr | ⟨-, rfl⟩) | ⟨-, rfl⟩) | rfl
  · have hpos : ∀ x ∈ CTR_RADICES, 0 < x := by decide
    exact hpos r hr
  · exact hS
  · exact hC
  · decide

end Inst2899

end ShrincsGolfCandidate.Bgs4.Security.WaveD.FracCodec
