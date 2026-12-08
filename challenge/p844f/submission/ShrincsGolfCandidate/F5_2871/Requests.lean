import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Tactic

/-!
# F5_2871 64-byte Random Oracle Request Framing, Fermat-5 Nodes (`M = 5`), and Domain Separation

Every oracle query in `F5_2871` (`S = 2,871 B`, Tier A Master-Ready Pure-Additive Fermat-5:
12-round Guardless/1-Guard Sparse De Bruijn `ALL11_1G_L3` + 8B-header 6-block `WOTS_COMPRESS`
+ PR #291 One-Pass WOTS+C Digest Carry + 97-bit counter-mode salt walk) is either a
1-block (64 B, `n = 0`) or 6-block (384 B, `n = 5`) query.
-/

namespace ShrincsGolfCandidate.F5_2871.Requests

open ShrincsGolf BigOperators

/-- A 16-byte (128-bit) node represented as two 64-bit little-endian words `(lo, hi)`. -/
abbrev Node := BitVec 64 × BitVec 64

/-- Radix-35 chain node (`M = 35 * 2^123`): `(lo64, hi59, dig35)`. -/
abbrev NodeC := BitVec 64 × BitVec 59 × Fin 35

/-- Radix-35 Merkle node (`M = 35 * 2^122`): `(lo64, hi58, dig35)`. -/
abbrev NodeM := BitVec 64 × BitVec 58 × Fin 35

/-- 97-bit counter-mode salt (`lo64` in bits `0..63`, `hi33` in bits `64..96`). -/
abbrev Salt := BitVec 97

/-- Zero Radix-35 chain node (used as `guard` on guardless BGS rounds and `childRoot` at `ri = 11`). -/
def zeroNodeC : NodeC := (0#64, 0#59, ⟨0, by decide⟩)

/-- Zero Radix-35 Merkle node. -/
def zeroNodeM : NodeM := (0#64, 0#58, ⟨0, by decide⟩)

/-- Extract the Radix-35 digit `((w2 % 35) + 16 * (w3 % 35)) % 35 = (w2 + 2^64 * w3) % 35`
    from the upper 128 bits of a 256-bit oracle answer (since `2^64 % 35 = 16`). -/
def quintOf (x : BitVec 256) : Fin 35 :=
  ⟨((x.extractLsb' 128 64).toNat % 35 + 16 * ((x.extractLsb' 192 64).toNat % 35)) % 35,
   Nat.mod_lt _ (by decide)⟩

theorem quintOf_eq_hi128_mod (x : BitVec 256) :
    (quintOf x).val = (x.extractLsb' 128 128).toNat % 35 := by
  unfold quintOf; dsimp only
  have h128 : (x.extractLsb' 128 128).toNat =
      (x.extractLsb' 128 64).toNat + 2 ^ 64 * (x.extractLsb' 192 64).toNat := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hdiv : x.toNat / 2 ^ 192 = (x.toNat / 2 ^ 128) / 2 ^ 64 := by
      rw [Nat.div_div_eq_div_mul]; rfl
    have hmod : ((x.toNat / 2 ^ 128) % 2 ^ 128) =
        (x.toNat / 2 ^ 128) % 2 ^ 64 + 2 ^ 64 * (((x.toNat / 2 ^ 128) / 2 ^ 64) % 2 ^ 64) := by
      set v := x.toNat / 2 ^ 128
      have h1 : v = v % 2 ^ 64 + 2 ^ 64 * (v / 2 ^ 64) := (Nat.mod_add_div v (2 ^ 64)).symm
      have h2 : v / 2 ^ 64 = (v / 2 ^ 64) % 2 ^ 64 + 2 ^ 64 * ((v / 2 ^ 64) / 2 ^ 64) :=
        (Nat.mod_add_div (v / 2 ^ 64) (2 ^ 64)).symm
      have hlt : v % 2 ^ 64 + 2 ^ 64 * ((v / 2 ^ 64) % 2 ^ 64) < 2 ^ 128 := by
        have ha := Nat.mod_lt v (by decide : 0 < 2 ^ 64)
        have hb := Nat.mod_lt (v / 2 ^ 64) (by decide : 0 < 2 ^ 64)
        omega
      calc v % 2 ^ 128
          = (v % 2 ^ 64 + 2 ^ 64 * ((v / 2 ^ 64) % 2 ^ 64) +
              2 ^ 128 * ((v / 2 ^ 64) / 2 ^ 64)) % 2 ^ 128 := by
            congr 1
            calc v = v % 2 ^ 64 + 2 ^ 64 * (v / 2 ^ 64) := h1
              _ = v % 2 ^ 64 + 2 ^ 64 * ((v / 2 ^ 64) % 2 ^ 64 + 2 ^ 64 * ((v / 2 ^ 64) / 2 ^ 64)) := by
                conv_lhs => rw [h2]
              _ = v % 2 ^ 64 + 2 ^ 64 * ((v / 2 ^ 64) % 2 ^ 64) +
                  2 ^ 128 * ((v / 2 ^ 64) / 2 ^ 64) := by ring
        _ = (v % 2 ^ 64 + 2 ^ 64 * ((v / 2 ^ 64) % 2 ^ 64)) % 2 ^ 128 :=
            Nat.add_mul_mod_self_left _ _ _
        _ = v % 2 ^ 64 + 2 ^ 64 * ((v / 2 ^ 64) % 2 ^ 64) := Nat.mod_eq_of_lt hlt
    rw [hdiv, ← hmod]
  rw [h128]
  have h16 : (2 ^ 64 : Nat) % 35 = 16 := by decide
  conv_rhs => rw [Nat.add_mod, Nat.mul_mod, h16]
  simp [Nat.add_mod, Nat.mul_mod]

/-- Extract a 128-bit `Node` from the low 128 bits of a 256-bit oracle answer. -/
def loNode (x : BitVec 256) : Node :=
  (x.extractLsb' 0 64, x.extractLsb' 64 64)

/-- Extract a Radix-35 chain node `NodeC` from a 256-bit oracle answer. -/
def loNodeC (x : BitVec 256) : NodeC :=
  (x.extractLsb' 0 64, x.extractLsb' 64 59, quintOf x)

/-- Extract a Radix-35 Merkle node `NodeM` from a 256-bit oracle answer. -/
def loNodeM (x : BitVec 256) : NodeM :=
  (x.extractLsb' 0 64, x.extractLsb' 64 58, quintOf x)

/-- Extract a 97-bit `Salt` from the low 97 bits of a 256-bit oracle answer. -/
def saltOf (x : BitVec 256) : Salt :=
  x.extractLsb' 0 97

/-- Low 64 bits of a 97-bit salt (`w2` of `H_MSG`). -/
def saltLo (s : Salt) : BitVec 64 := s.extractLsb' 0 64

/-- High 33 bits of a 97-bit salt, zero-extended to 64 bits (`w3` of `H_MSG`). -/
def saltHi (s : Salt) : BitVec 64 := s.extractLsb' 64 64

/-- Reassemble a 97-bit salt from `(lo, hi)` (only the low 33 bits of `hi` are used). -/
def mkSalt (lo hi : BitVec 64) : Salt :=
  hi.extractLsb' 0 33 ++ lo

/-- Counter-mode salt walk: the `i`-th salt of the walk from `s` is `s + i (mod 2^97)`. -/
def foldSalt (s : Salt) (i : Nat) : Salt :=
  s + BitVec.ofNat 97 i

theorem saltHi_lt (s : Salt) : (saltHi s).toNat < 2 ^ 33 := by
  unfold saltHi
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hs : s.toNat < 2 ^ 97 := s.isLt
  have hd : s.toNat / 2 ^ 64 < 2 ^ 33 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc s.toNat < 2 ^ 97 := hs
      _ = 2 ^ 33 * 2 ^ 64 := by norm_num
  exact lt_of_le_of_lt (Nat.mod_le _ _) hd

theorem mkSalt_parts (s : Salt) : mkSalt (saltLo s) (saltHi s) = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold mkSalt saltLo saltHi
  rw [BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · rw [if_pos h64, BitVec.getLsbD_extractLsb']; simp [h64]
  · rw [if_neg h64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    have h1 : i - 64 < 33 := by omega
    have h2 : i - 64 < 64 := by omega
    have h3 : 64 + (i - 64) = i := by omega
    simp [h1, h2, h3]

theorem saltLo_mkSalt (lo hi : BitVec 64) : saltLo (mkSalt lo hi) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [saltLo, mkSalt, BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, Nat.zero_add]
  rw [BitVec.getLsbD_append, if_pos hi']

theorem saltHi_mkSalt (lo hi : BitVec 64) (hhi : hi.toNat < 2 ^ 33) : saltHi (mkSalt lo hi) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [saltHi, mkSalt, BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)), Nat.add_sub_cancel_left,
    BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases h33 : i < 33
  · simp [h33]
  · have hz : hi.getLsbD i = false := by
      rw [← BitVec.testBit_toNat]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h33, hz]

theorem salt_eq_of_parts {a b : Salt}
    (hlo : saltLo a = saltLo b) (hhi : saltHi a = saltHi b) : a = b := by
  rw [← mkSalt_parts a, ← mkSalt_parts b, hlo, hhi]

theorem foldSalt_injective_salt (i : Nat) : Function.Injective (fun s : Salt => foldSalt s i) := by
  intro a b h
  have h' : a + BitVec.ofNat 97 i = b + BitVec.ofNat 97 i := h
  have := congrArg (fun z => z - BitVec.ofNat 97 i) h'
  simpa only [BitVec.add_sub_cancel] using this

theorem foldSalt_injective_step (s : Salt) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : foldSalt s i = foldSalt s j) : i = j := by
  have h' : s + BitVec.ofNat 97 i = s + BitVec.ofNat 97 j := h
  have hbv : BitVec.ofNat 97 i = BitVec.ofNat 97 j := by
    have := congrArg (fun z => z - s) h'
    simpa only [BitVec.add_comm s, BitVec.add_sub_cancel] using this
  have hn := congrArg BitVec.toNat hbv
  have hi' : i < 2 ^ 97 := lt_trans hi (by norm_num)
  have hj' : j < 2 ^ 97 := lt_trans hj (by norm_num)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hn

/-- Lossless 2-word (128-bit) packing of a Radix-35 Merkle node `NodeM`:
    `w0 = lo64`, `w1 = hi58.zeroExtend 64 ||| (dig35.val <<< 58)`. -/
def packNodeM (n : NodeM) : Node :=
  (n.1, n.2.1.zeroExtend 64 ||| (BitVec.ofNat 64 n.2.2.val <<< 58))

/-- Radix-35 Merkle-form 2-word projection of a 256-bit oracle answer (`lo = w0`,
    `hi = (w1 & (2^58-1)) + quintOf(x) * 2^58`). -/
def merkleWords (x : BitVec 256) : Node :=
  packNodeM (loNodeM x)

theorem packNodeM_snd_toNat (n : NodeM) :
    (packNodeM n).2.toNat = n.2.1.toNat + n.2.2.val * 2 ^ 58 := by
  have h1 : n.2.1.toNat < 2 ^ 58 := n.2.1.isLt
  have hq : n.2.2.val < 35 := n.2.2.isLt
  have hsum : n.2.1.toNat + n.2.2.val * 2 ^ 58 < 2 ^ 64 := by omega
  have hbv : (packNodeM n).2 = BitVec.ofNat 64 (n.2.1.toNat + n.2.2.val * 2 ^ 58) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [packNodeM, BitVec.getLsbD_or, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h58 : i < 58
    · simp only [h58, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ 58 = 2 ^ i * 2 ^ (58 - i) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hrew : n.2.1.toNat + n.2.2.val * 2 ^ 58 =
          n.2.1.toNat + (n.2.2.val * 2 ^ (58 - i)) * 2 ^ i := by rw [hpow]; ring
      rw [hrew, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
      obtain ⟨k, hk⟩ : 2 ∣ 2 ^ (58 - i) := dvd_pow_self 2 (by omega)
      rw [hk, show n.2.2.val * (2 * k) = 2 * (n.2.2.val * k) by ring, Nat.add_mul_mod_self_left]
    · have hge : 58 ≤ i := by omega
      have hsub : i - 58 < 64 := by omega
      have hn0 : n.2.1.getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hge))
      simp only [h58, decide_false, Bool.not_false, Bool.true_and, hsub, decide_true, hn0, Bool.false_or]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ i = 2 ^ 58 * 2 ^ (i - 58) := by rw [← pow_add, Nat.add_sub_cancel' hge]
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt h1, Nat.zero_add]
  have h2 := congrArg BitVec.toNat hbv
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum] using h2

theorem packNodeM_snd_lt (n : NodeM) : (packNodeM n).2.toNat < 35 * 2 ^ 58 := by
  rw [packNodeM_snd_toNat]
  have h1 := n.2.1.isLt
  have h2 := n.2.2.isLt
  omega

theorem packNodeM_injective : Function.Injective packNodeM := by
  rintro ⟨a0, a1, aq⟩ ⟨b0, b1, bq⟩ h
  have h0 : a0 = b0 := congrArg Prod.fst h
  have h1 : (packNodeM (a0, a1, aq)).2.toNat = (packNodeM (b0, b1, bq)).2.toNat :=
    congrArg (fun p : Node => p.2.toNat) h
  rw [packNodeM_snd_toNat, packNodeM_snd_toNat] at h1
  dsimp only at h1
  have ha1 := a1.isLt; have hb1 := b1.isLt
  have haq := aq.isLt; have hbq := bq.isLt
  have heq1 : a1 = b1 := BitVec.eq_of_toNat_eq (by omega)
  have heqq : aq = bq := Fin.ext (by omega)
  subst h0; subst heq1; subst heqq; rfl

/-- Embed a base-35 digit as a 64-bit word (`0..34`). -/
def quint64 (q : Fin 35) : BitVec 64 := BitVec.ofNat 64 q.val

theorem quint64_toNat (q : Fin 35) : (quint64 q).toNat = q.val := by
  simp only [quint64, BitVec.toNat_ofNat]
  have := q.isLt; omega

theorem quint64_injective : Function.Injective quint64 := by
  intro a b h; apply Fin.ext
  have := congrArg BitVec.toNat h
  simpa only [quint64_toNat] using this

/-- Zero-extended low 123 bits of a chain node `NodeC` as two 64-bit words `(lo64, hi59.zeroExtend 64)`. -/
def nodeCTo128 (n : NodeC) : Node := (n.1, n.2.1.zeroExtend 64)

theorem nodeCTo128_quint_injective {a b : NodeC}
    (h1 : nodeCTo128 a = nodeCTo128 b) (h2 : quint64 a.2.2 = quint64 b.2.2) : a = b := by
  rcases a with ⟨a0, a1, aq⟩; rcases b with ⟨b0, b1, bq⟩
  have h0 : a0 = b0 := congrArg Prod.fst h1
  have hhi : a1.zeroExtend 64 = b1.zeroExtend 64 := congrArg Prod.snd h1
  have ha1 : a1 = b1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (fun v : BitVec 64 => v.getLsbD i) hhi
    simpa [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, show i < 64 by omega] using this
  have hq : aq = bq := quint64_injective h2
  subst h0; subst ha1; subst hq; rfl

/-- Pack a chain node `NodeC` for `WOTS_COMPRESS` into two 64-bit words `(lo64, hi59 ||| ((q % 32) <<< 59))`. -/
def wotsSlotWords (n : NodeC) : Node :=
  (n.1, n.2.1.zeroExtend 64 ||| (BitVec.ofNat 64 (n.2.2.val % 32) <<< 59))

/-- Pack `l ≤ 23` overflow bits `(q_c / 32)` into `w47` of 8B-header `WOTS_COMPRESS` (`< 2^23 < 2^64`). -/
def wotsOverflowMask {l : Nat} (ends : Fin l → NodeC) : BitVec 64 :=
  BitVec.ofNat 64 (∑ c : Fin l, ((ends c).2.2.val / 32) * 2 ^ c.val)

private theorem sum_bits_lt (k : Nat) (f : Fin k → Nat) (hf : ∀ i, f i < 2) :
    (∑ i : Fin k, f i * 2 ^ i.val) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 : f (Fin.last k) ≤ 1 := Nat.lt_succ_iff.mp (hf (Fin.last k))
    have h3 : f (Fin.last k) * 2 ^ k ≤ 2 ^ k := by
      simpa using Nat.mul_le_mul_right (2 ^ k) h2
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

theorem wotsOverflowMask_bit {l : Nat} (hl : l ≤ 23) (ends : Fin l → NodeC) (c : Fin l) :
    ((wotsOverflowMask ends).toNat / 2 ^ c.val) % 2 = (ends c).2.2.val / 32 := by
  have hlt : (∑ i : Fin l, ((ends i).2.2.val / 32) * 2 ^ i.val) < 2 ^ l :=
    sum_bits_lt l (fun i => (ends i).2.2.val / 32) (fun i => by have := (ends i).2.2.isLt; omega)
  have hlt64 : (∑ i : Fin l, ((ends i).2.2.val / 32) * 2 ^ i.val) < 2 ^ 64 :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  have hsplit :
      (∑ i : Fin l, ((ends i).2.2.val / 32) * 2 ^ i.val) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val), ((ends i).2.2.val / 32) * 2 ^ i.val) +
      ((ends c).2.2.val / 32) * 2 ^ c.val +
      (∑ i ∈ Finset.univ.filter (fun i : Fin l => c.val < i.val), ((ends i).2.2.val / 32) * 2 ^ i.val) := by
    have hd1 : Disjoint (Finset.univ.filter (fun i : Fin l => i.val < c.val)) {c} := by
      simp [Finset.disjoint_singleton_right]
    have hd2 : Disjoint ((Finset.univ.filter (fun i : Fin l => i.val < c.val)) ∪ {c})
        (Finset.univ.filter (fun i : Fin l => c.val < i.val)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hu : ((Finset.univ.filter (fun i : Fin l => i.val < c.val)) ∪ {c}) ∪
        (Finset.univ.filter (fun i : Fin l => c.val < i.val)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x.val c.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hu]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hlow : (∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val),
      ((ends i).2.2.val / 32) * 2 ^ i.val) < 2 ^ c.val := by
    have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val),
        ((ends i).2.2.val / 32) * 2 ^ i.val) =
        ∑ i : Fin c.val, ((ends ⟨i.val, by omega⟩).2.2.val / 32) * 2 ^ i.val := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin c.val => x.val) h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    exact sum_bits_lt c.val (fun i => (ends ⟨i.val, by omega⟩).2.2.val / 32)
      (fun i => by have := (ends ⟨i.val, by omega⟩).2.2.isLt; omega)
  have hhi_dvd : (2 ^ (c.val + 1)) ∣
      (∑ i ∈ Finset.univ.filter (fun i : Fin l => c.val < i.val), ((ends i).2.2.val / 32) * 2 ^ i.val) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hgt : c.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hgt) _
  obtain ⟨qhi, hqhi⟩ := hhi_dvd
  rw [wotsOverflowMask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, hsplit, hqhi]
  have hpos : 0 < 2 ^ c.val := Nat.pow_pos (by decide)
  have hpow : 2 ^ (c.val + 1) = 2 * 2 ^ c.val := by rw [pow_succ, mul_comm]
  rw [hpow, show (∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val),
        ((ends i).2.2.val / 32) * 2 ^ i.val) + ((ends c).2.2.val / 32) * 2 ^ c.val +
        2 * 2 ^ c.val * qhi =
      (∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < c.val),
        ((ends i).2.2.val / 32) * 2 ^ i.val) + (((ends c).2.2.val / 32) + 2 * qhi) * 2 ^ c.val by ring]
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.add_mul_mod_self_left]
  have hq : (ends c).2.2.val < 35 := (ends c).2.2.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem wotsSlotWords_and_overflow_injective {a b : NodeC}
    (h1 : wotsSlotWords a = wotsSlotWords b) (h2 : a.2.2.val / 32 = b.2.2.val / 32) : a = b := by
  rcases a with ⟨a0, a1, aq⟩; rcases b with ⟨b0, b1, bq⟩
  have h0 : a0 = b0 := congrArg Prod.fst h1
  have hhi : (a1.zeroExtend 64 ||| (BitVec.ofNat 64 (aq.val % 32) <<< 59)) =
             (b1.zeroExtend 64 ||| (BitVec.ofNat 64 (bq.val % 32) <<< 59)) := congrArg Prod.snd h1
  subst h0
  have ha1 : a1 = b1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (fun v : BitVec 64 => v.getLsbD i) hhi
    have h64 : i < 64 := by omega
    have hlt59 : ¬ (59 ≤ i) := by omega
    simpa [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, hi, h64, hlt59] using this
  subst ha1
  have hmod : aq.val % 32 = bq.val % 32 := by
    have hbv : BitVec.ofNat 5 (aq.val % 32) = BitVec.ofNat 5 (bq.val % 32) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbit := congrArg (fun v : BitVec 64 => v.getLsbD (59 + i)) hhi
      have h64 : 59 + i < 64 := by omega
      have hnot59 : ¬ (59 + i < 59) := by omega
      have hsub : 59 + i - 59 = i := by omega
      simp only [BitVec.getLsbD_or, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_shiftLeft, h64, decide_true, Bool.true_and, hnot59, decide_false,
        Bool.not_false, hsub] at hbit
      have ha1f : a1.getLsbD (59 + i) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le a1.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [ha1f, Bool.false_or, Bool.false_or] at hbit
      simpa only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
        show i < 64 by omega] using hbit
    have hm := congrArg BitVec.toNat hbv
    simp only [BitVec.toNat_ofNat] at hm
    omega
  have haq : aq = bq := by apply Fin.ext; dsimp at h2; omega
  subst haq; rfl

/-! ### Little-endian 64-bit word packing into `Bytes (8 * m)` (`BitVec (64 * m)`) -/

def packWords (m : Nat) (f : Fin m → BitVec 64) : Bytes (8 * m) :=
  BitVec.ofNat (8 * (8 * m)) (∑ i : Fin m, (f i).toNat * 2 ^ (64 * i.val))

def unpackWord {m : Nat} (b : Bytes (8 * m)) (j : Fin m) : BitVec 64 :=
  b.extractLsb' (64 * j.val) 64

private theorem sum_words_lt (m : Nat) (f : Fin m → BitVec 64) :
    (∑ i : Fin m, (f i).toNat * 2 ^ (64 * i.val)) < 2 ^ (64 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => f i.castSucc)
    have h2 : (f (Fin.last m)).toNat < 2 ^ 64 := (f (Fin.last m)).isLt
    have hpow : 2 ^ (64 * (m + 1)) = 2 ^ 64 * 2 ^ (64 * m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hle : (f (Fin.last m)).toNat + 1 ≤ 2 ^ 64 := h2
    calc (∑ i : Fin m, (f i.castSucc).toNat * 2 ^ (64 * i.val)) +
          (f (Fin.last m)).toNat * 2 ^ (64 * m)
        < 2 ^ (64 * m) + (f (Fin.last m)).toNat * 2 ^ (64 * m) := Nat.add_lt_add_right h1 _
      _ = ((f (Fin.last m)).toNat + 1) * 2 ^ (64 * m) := by ring
      _ ≤ 2 ^ 64 * 2 ^ (64 * m) := Nat.mul_le_mul_right _ hle

theorem unpackWord_packWords {m : Nat} (f : Fin m → BitVec 64) (j : Fin m) :
    unpackWord (packWords m f) j = f j := by
  apply BitVec.eq_of_toNat_eq
  simp only [unpackWord, packWords, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
  have hlt := sum_words_lt m f
  have h8 : 8 * (8 * m) = 64 * m := by omega
  rw [h8, Nat.mod_eq_of_lt hlt]
  have hsplit :
      (∑ i : Fin m, (f i).toNat * 2 ^ (64 * i.val)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (64 * i.val)) +
      (f j).toNat * 2 ^ (64 * j.val) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val), (f i).toNat * 2 ^ (64 * i.val)) := by
    have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin m => i.val < j.val)) {j} := by
      simp [Finset.disjoint_singleton_right]
    have hdisj2 : Disjoint ((Finset.univ.filter (fun i : Fin m => i.val < j.val)) ∪ {j})
        (Finset.univ.filter (fun i : Fin m => j.val < i.val)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hunion :
        ((Finset.univ.filter (fun i : Fin m => i.val < j.val)) ∪ {j}) ∪
        (Finset.univ.filter (fun i : Fin m => j.val < i.val)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x.val j.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hlow :
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (64 * i.val)) <
      2 ^ (64 * j.val) := by
    have hbij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (64 * i.val)) =
        ∑ i : Fin j.val, (f ⟨i.val, by omega⟩).toNat * 2 ^ (64 * i.val) := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin j.val => x.val) h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]; exact sum_words_lt j.val (fun i => f ⟨i.val, by omega⟩)
  have hhigh :
      ∃ q, (∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val), (f i).toNat * 2 ^ (64 * i.val)) =
        q * 2 ^ (64 * (j.val + 1)) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val),
      (f i).toNat * 2 ^ (64 * (i.val - (j.val + 1))), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add]; congr 2; omega
  obtain ⟨q, hq⟩ := hhigh
  rw [hsplit, hq]
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (64 * i.val)
  have hpow1 : 2 ^ (64 * (j.val + 1)) = 2 ^ 64 * 2 ^ (64 * j.val) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow1]
  have hrew : lo + (f j).toNat * 2 ^ (64 * j.val) + q * (2 ^ 64 * 2 ^ (64 * j.val)) =
      lo + ((f j).toNat + q * 2 ^ 64) * 2 ^ (64 * j.val) := by ring
  rw [hrew, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (f j).isLt]

theorem packWords_injective {m : Nat} {f g : Fin m → BitVec 64}
    (h : packWords m f = packWords m g) : f = g := by
  funext j
  have := congrArg (fun b => unpackWord b j) h
  simpa only [unpackWord_packWords] using this

/-- Construct a 1-block (64-byte) `Query` from 8 64-bit words. -/
def qBlock1 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) : Query :=
  ⟨0, packWords 8 ![w0, w1, w2, w3, w4, w5, w6, w7]⟩

/-- Construct an 8B-header 6-block (384-byte) `Query` for `WOTS_COMPRESS` with `l ≤ 23`
    Fermat-5 endpoints: `w0` holds `(28, layer, lf, htTree % 2^40)`, `w1..w(2l)` hold the
    `l` chain endpoints, `w47` holds `wotsOverflowMask ends`, unused slots are zero. -/
def qBlock6 (l : Nat) (_hl : l ≤ 23) (w0 : BitVec 64) (ends : Fin l → NodeC) : Query :=
  ⟨5, packWords 48 fun i =>
    if _h0 : i.val = 0 then w0
    else if h : i.val < 1 + 2 * l then
      let c : Fin l := ⟨(i.val - 1) / 2, by omega⟩
      let sw := wotsSlotWords (ends c)
      if (i.val - 1) % 2 = 0 then sw.1 else sw.2
    else if i.val = 47 then wotsOverflowMask ends
    else 0#64⟩

/-- Extract `word0` of any `Query`. -/
def word0Of (q : Query) : BitVec 64 :=
  q.2.extractLsb' 0 64

/-- Domain tag (bits 0..1 of word0): 0=public, 1=PRF_SECRET, 2=PRF_MSG, 3=H_MSG. -/
def tagOf (q : Query) : Nat := (word0Of q).toNat % 4

/-- Sub-kind (bits 2..7 of word0). -/
def kindOf (q : Query) : Nat := ((word0Of q).toNat / 4) % 64

theorem word0Of_qBlock1 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    word0Of (qBlock1 w0 w1 w2 w3 w4 w5 w6 w7) = w0 := by
  have h := unpackWord_packWords ![w0, w1, w2, w3, w4, w5, w6, w7] ⟨0, by decide⟩
  simpa [word0Of, qBlock1, unpackWord] using h

theorem word0Of_qBlock6 (l : Nat) (hl : l ≤ 23) (w0 : BitVec 64) (ends : Fin l → NodeC) :
    word0Of (qBlock6 l hl w0 ends) = w0 := by
  have h := unpackWord_packWords (m := 48) (fun i =>
    if _h0 : i.val = 0 then w0
    else if h : i.val < 1 + 2 * l then
      let c : Fin l := ⟨(i.val - 1) / 2, by omega⟩
      let sw := wotsSlotWords (ends c)
      if (i.val - 1) % 2 = 0 then sw.1 else sw.2
    else if i.val = 47 then wotsOverflowMask ends
    else 0#64) ⟨0, by decide⟩
  simpa [word0Of, qBlock6, unpackWord] using h

/-! ### The 13 F5_2871 Request Constructors (bit-exact with `f5_2871_ref.c`) -/

def w0BgsGuard (ri ow lf st : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16) + 2 ^ 24 * (st % 32))

def w0BgsLeaf (ri ow lf : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (8 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16))

def w0BgsEdge (ri ow d idx st : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) + 2 ^ 23 * (idx % 32) + 2 ^ 28 * (st % 32))

def w0BgsMerge (ri ow d p : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) + 2 ^ 23 * (p % 16))

def w0BgsTopMerge (lvl p : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (20 + 2 ^ 8 * (lvl % 16) + 2 ^ 12 * (p % 64))

def w0WotsStep (layer lf ch st : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (24 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ch % 256) + 2 ^ 32 * (st % 256))

/-- 8B-header `WOTS_COMPRESS` word 0 packing `(28, layer[8..11], lf[12..23], htTree[24..63])`. -/
def w0WotsCompress (layer lf : Nat) (htTree : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (28 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (htTree.toNat % 2 ^ 40))

def w0XmssNode (layer ht p : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (32 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096))

def w0WotsDigest (layer lf ctr : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (36 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ctr % 2 ^ 24))

def w0PrfBgs (ri ow lf : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (1 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16))

def w0PrfWots (layer lf ch : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (5 + 2 ^ 8 * (layer % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ch % 256))

/-- `H_MSG` word 0: the tag `3` (the 97-bit salt is carried in words `2` and `3`). -/
def w0HMsgFolded : BitVec 64 :=
  BitVec.ofNat 64 3

def reqBgsGuard (ri ow lf st : Nat) (treeIdx : BitVec 64) (node : NodeC) : Query :=
  let n := nodeCTo128 node
  qBlock1 (w0BgsGuard ri ow lf st) treeIdx n.1 n.2 0#64 0#64 (quint64 node.2.2) 0#64

def reqBgsLeaf (ri ow lf : Nat) (treeIdx : BitVec 64) (guard child : NodeC) : Query :=
  let g := nodeCTo128 guard
  let c := nodeCTo128 child
  qBlock1 (w0BgsLeaf ri ow lf) treeIdx g.1 g.2 c.1 c.2 (quint64 guard.2.2) (quint64 child.2.2)

def reqBgsEdge (ri ow d idx st : Nat) (treeIdx : BitVec 64) (node : NodeC) : Query :=
  let n := nodeCTo128 node
  qBlock1 (w0BgsEdge ri ow d idx st) treeIdx n.1 n.2 0#64 0#64 (quint64 node.2.2) 0#64

def reqBgsMerge (ri ow d p : Nat) (treeIdx : BitVec 64) (left right : NodeC) : Query :=
  let l := nodeCTo128 left
  let r := nodeCTo128 right
  qBlock1 (w0BgsMerge ri ow d p) treeIdx l.1 l.2 r.1 r.2 (quint64 left.2.2) (quint64 right.2.2)

def reqBgsTopMerge (lvl p : Nat) (treeIdx : BitVec 64) (left right : NodeM) : Query :=
  let l := packNodeM left
  let r := packNodeM right
  qBlock1 (w0BgsTopMerge lvl p) treeIdx l.1 l.2 r.1 r.2 0#64 0#64

/-- Level-5 BGS top-tree merge combining two round-0 `NodeC` owner roots into a `NodeM`. -/
def reqBgsTopMerge5 (p : Nat) (treeIdx : BitVec 64) (left right : NodeC) : Query :=
  let l := nodeCTo128 left
  let r := nodeCTo128 right
  qBlock1 (w0BgsTopMerge 5 p) treeIdx l.1 l.2 r.1 r.2 (quint64 left.2.2) (quint64 right.2.2)

def reqWotsStep (layer lf ch st : Nat) (htTree : BitVec 64) (node : NodeC) : Query :=
  let n := nodeCTo128 node
  qBlock1 (w0WotsStep layer lf ch st) htTree n.1 n.2 0#64 0#64 (quint64 node.2.2) 0#64

def reqWotsCompress (l : Nat) (hl : l ≤ 23) (layer lf : Nat) (htTree : BitVec 64) (ends : Fin l → NodeC) : Query :=
  qBlock6 l hl (w0WotsCompress layer lf htTree) ends

def reqXmssNode (layer ht p : Nat) (htTree : BitVec 64) (left right : NodeM) : Query :=
  let l := packNodeM left
  let r := packNodeM right
  qBlock1 (w0XmssNode layer ht p) htTree l.1 l.2 r.1 r.2 0#64 0#64

/-- Full 256-bit child root in `w2..w5` (1 block, exact `2^-256` input-guess risk). -/
def reqWotsDigest (layer lf ctr : Nat) (htTree : BitVec 64) (childRoot : BitVec 256) : Query :=
  qBlock1 (w0WotsDigest layer lf ctr) htTree
    (childRoot.extractLsb' 0 64) (childRoot.extractLsb' 64 64)
    (childRoot.extractLsb' 128 64) (childRoot.extractLsb' 192 64) 0#64 0#64

def reqPrfBgs (ri ow lf : Nat) (treeIdx : BitVec 64) (skSeed : Node) : Query :=
  qBlock1 (w0PrfBgs ri ow lf) treeIdx skSeed.1 skSeed.2 0#64 0#64 0#64 0#64

def reqPrfWots (layer lf ch : Nat) (htTree : BitVec 64) (skSeed : Node) : Query :=
  qBlock1 (w0PrfWots layer lf ch) htTree skSeed.1 skSeed.2 0#64 0#64 0#64 0#64

def reqPrfMsg (skPrf : Node) (msg : Message) : Query :=
  qBlock1 2#64 0#64 skPrf.1 skPrf.2
    (msg.extractLsb' 0 64) (msg.extractLsb' 64 64)
    (msg.extractLsb' 128 64) (msg.extractLsb' 192 64)

/-- `H_MSG` request on a 97-bit counter-mode salt (zero transmitted counter):
`w0 = 3`, `w2 = salt[0..63]`, `w3 = salt[64..96]` (zero-extended), `w4..w7 = msg`. -/
def reqHMsgFolded (salt : Salt) (msg : Message) : Query :=
  qBlock1 w0HMsgFolded 0#64 (saltLo salt) (saltHi salt)
    (msg.extractLsb' 0 64) (msg.extractLsb' 64 64)
    (msg.extractLsb' 128 64) (msg.extractLsb' 192 64)

/-! ### Tag and Kind lemmas (immediate domain separation) -/

theorem tagOf_reqBgsGuard (ri ow lf st : Nat) (ta : BitVec 64) (n : NodeC) :
    tagOf (reqBgsGuard ri ow lf st ta n) = 0 := by
  simp only [tagOf, reqBgsGuard, word0Of_qBlock1, w0BgsGuard, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsLeaf (ri ow lf : Nat) (ta : BitVec 64) (g c : NodeC) :
    tagOf (reqBgsLeaf ri ow lf ta g c) = 0 := by
  simp only [tagOf, reqBgsLeaf, word0Of_qBlock1, w0BgsLeaf, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsEdge (ri ow d idx st : Nat) (ta : BitVec 64) (n : NodeC) :
    tagOf (reqBgsEdge ri ow d idx st ta n) = 0 := by
  simp only [tagOf, reqBgsEdge, word0Of_qBlock1, w0BgsEdge, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsMerge (ri ow d p : Nat) (ta : BitVec 64) (a b : NodeC) :
    tagOf (reqBgsMerge ri ow d p ta a b) = 0 := by
  simp only [tagOf, reqBgsMerge, word0Of_qBlock1, w0BgsMerge, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsTopMerge (lvl p : Nat) (ta : BitVec 64) (a b : NodeM) :
    tagOf (reqBgsTopMerge lvl p ta a b) = 0 := by
  simp only [tagOf, reqBgsTopMerge, word0Of_qBlock1, w0BgsTopMerge, BitVec.toNat_ofNat]; omega

theorem tagOf_reqBgsTopMerge5 (p : Nat) (ta : BitVec 64) (a b : NodeC) :
    tagOf (reqBgsTopMerge5 p ta a b) = 0 := by
  simp only [tagOf, reqBgsTopMerge5, word0Of_qBlock1, w0BgsTopMerge, BitVec.toNat_ofNat]; omega

theorem tagOf_reqWotsStep (ly lf ch st : Nat) (ta : BitVec 64) (n : NodeC) :
    tagOf (reqWotsStep ly lf ch st ta n) = 0 := by
  simp only [tagOf, reqWotsStep, word0Of_qBlock1, w0WotsStep, BitVec.toNat_ofNat]; omega

theorem tagOf_reqWotsCompress (l : Nat) (hl : l ≤ 23) (ly lf : Nat) (ta : BitVec 64) (e : Fin l → NodeC) :
    tagOf (reqWotsCompress l hl ly lf ta e) = 0 := by
  simp only [tagOf, reqWotsCompress, word0Of_qBlock6, w0WotsCompress, BitVec.toNat_ofNat]; omega

theorem tagOf_reqXmssNode (ly ht p : Nat) (ta : BitVec 64) (a b : NodeM) :
    tagOf (reqXmssNode ly ht p ta a b) = 0 := by
  simp only [tagOf, reqXmssNode, word0Of_qBlock1, w0XmssNode, BitVec.toNat_ofNat]; omega

theorem tagOf_reqWotsDigest (ly lf ctr : Nat) (ta : BitVec 64) (r : BitVec 256) :
    tagOf (reqWotsDigest ly lf ctr ta r) = 0 := by
  simp only [tagOf, reqWotsDigest, word0Of_qBlock1, w0WotsDigest, BitVec.toNat_ofNat]; omega

theorem tagOf_reqPrfBgs (ri ow lf : Nat) (ta : BitVec 64) (s : Node) :
    tagOf (reqPrfBgs ri ow lf ta s) = 1 := by
  simp only [tagOf, reqPrfBgs, word0Of_qBlock1, w0PrfBgs, BitVec.toNat_ofNat]; omega

theorem tagOf_reqPrfWots (ly lf ch : Nat) (ta : BitVec 64) (s : Node) :
    tagOf (reqPrfWots ly lf ch ta s) = 1 := by
  simp only [tagOf, reqPrfWots, word0Of_qBlock1, w0PrfWots, BitVec.toNat_ofNat]; omega

theorem tagOf_reqPrfMsg (sp : Node) (m : Message) :
    tagOf (reqPrfMsg sp m) = 2 := by
  simp [tagOf, reqPrfMsg, word0Of_qBlock1]

theorem tagOf_reqHMsgFolded (s : Salt) (m : Message) :
    tagOf (reqHMsgFolded s m) = 3 := by
  simp only [tagOf, reqHMsgFolded, word0Of_qBlock1, w0HMsgFolded, BitVec.toNat_ofNat] <;> omega

theorem kindOf_reqBgsGuard (ri ow lf st : Nat) (ta : BitVec 64) (n : NodeC) :
    kindOf (reqBgsGuard ri ow lf st ta n) = 1 := by
  simp only [kindOf, reqBgsGuard, word0Of_qBlock1, w0BgsGuard, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsLeaf (ri ow lf : Nat) (ta : BitVec 64) (g c : NodeC) :
    kindOf (reqBgsLeaf ri ow lf ta g c) = 2 := by
  simp only [kindOf, reqBgsLeaf, word0Of_qBlock1, w0BgsLeaf, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsEdge (ri ow d idx st : Nat) (ta : BitVec 64) (n : NodeC) :
    kindOf (reqBgsEdge ri ow d idx st ta n) = 3 := by
  simp only [kindOf, reqBgsEdge, word0Of_qBlock1, w0BgsEdge, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsMerge (ri ow d p : Nat) (ta : BitVec 64) (a b : NodeC) :
    kindOf (reqBgsMerge ri ow d p ta a b) = 4 := by
  simp only [kindOf, reqBgsMerge, word0Of_qBlock1, w0BgsMerge, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsTopMerge (lvl p : Nat) (ta : BitVec 64) (a b : NodeM) :
    kindOf (reqBgsTopMerge lvl p ta a b) = 5 := by
  simp only [kindOf, reqBgsTopMerge, word0Of_qBlock1, w0BgsTopMerge, BitVec.toNat_ofNat]; omega

theorem kindOf_reqBgsTopMerge5 (p : Nat) (ta : BitVec 64) (a b : NodeC) :
    kindOf (reqBgsTopMerge5 p ta a b) = 5 := by
  simp only [kindOf, reqBgsTopMerge5, word0Of_qBlock1, w0BgsTopMerge, BitVec.toNat_ofNat]; omega

theorem kindOf_reqWotsStep (ly lf ch st : Nat) (ta : BitVec 64) (n : NodeC) :
    kindOf (reqWotsStep ly lf ch st ta n) = 6 := by
  simp only [kindOf, reqWotsStep, word0Of_qBlock1, w0WotsStep, BitVec.toNat_ofNat]; omega

theorem kindOf_reqWotsCompress (l : Nat) (hl : l ≤ 23) (ly lf : Nat) (ta : BitVec 64) (e : Fin l → NodeC) :
    kindOf (reqWotsCompress l hl ly lf ta e) = 7 := by
  simp only [kindOf, reqWotsCompress, word0Of_qBlock6, w0WotsCompress, BitVec.toNat_ofNat]; omega

theorem kindOf_reqXmssNode (ly ht p : Nat) (ta : BitVec 64) (a b : NodeM) :
    kindOf (reqXmssNode ly ht p ta a b) = 8 := by
  simp only [kindOf, reqXmssNode, word0Of_qBlock1, w0XmssNode, BitVec.toNat_ofNat]; omega

theorem kindOf_reqWotsDigest (ly lf ctr : Nat) (ta : BitVec 64) (r : BitVec 256) :
    kindOf (reqWotsDigest ly lf ctr ta r) = 9 := by
  simp only [kindOf, reqWotsDigest, word0Of_qBlock1, w0WotsDigest, BitVec.toNat_ofNat]; omega

theorem kindOf_reqPrfBgs (ri ow lf : Nat) (ta : BitVec 64) (s : Node) :
    kindOf (reqPrfBgs ri ow lf ta s) = 0 := by
  simp only [kindOf, reqPrfBgs, word0Of_qBlock1, w0PrfBgs, BitVec.toNat_ofNat]; omega

theorem kindOf_reqPrfWots (ly lf ch : Nat) (ta : BitVec 64) (s : Node) :
    kindOf (reqPrfWots ly lf ch ta s) = 1 := by
  simp only [kindOf, reqPrfWots, word0Of_qBlock1, w0PrfWots, BitVec.toNat_ofNat]; omega

theorem reqHMsgFolded_salt_injective {s s' : Salt} {m m' : Message}
    (h : reqHMsgFolded s m = reqHMsgFolded s' m') : s = s' := by
  unfold reqHMsgFolded qBlock1 at h
  have hval := eq_of_heq (Sigma.mk.inj h).2
  have heq : ∀ j : Fin 8,
      unpackWord (packWords 8 ![w0HMsgFolded, 0#64, saltLo s, saltHi s,
        m.extractLsb' 0 64, m.extractLsb' 64 64, m.extractLsb' 128 64, m.extractLsb' 192 64]) j =
      unpackWord (packWords 8 ![w0HMsgFolded, 0#64, saltLo s', saltHi s',
        m'.extractLsb' 0 64, m'.extractLsb' 64 64, m'.extractLsb' 128 64, m'.extractLsb' 192 64]) j :=
    fun j => congrArg (fun b => unpackWord b j) hval
  have hw2 : saltLo s = saltLo s' := by
    have := heq 2; simpa [unpackWord_packWords] using this
  have hw3 : saltHi s = saltHi s' := by
    have := heq 3; simpa [unpackWord_packWords] using this
  exact salt_eq_of_parts hw2 hw3

end ShrincsGolfCandidate.F5_2871.Requests
