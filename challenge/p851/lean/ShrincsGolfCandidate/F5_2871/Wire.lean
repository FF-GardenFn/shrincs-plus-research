import ShrincsGolfCandidate.F5_2871.Spec

/-!
# F5_2871 Exact 2,851-Byte Canonical Wire Codec (`WireCodec` instance, radix-155 top symbols, dense labels)

Derived from submission 5e052658's file of the same name (Apache 2.0). Changed for the dense layer labels: the
four carried slots `5, 15, 25, 34` omit their low `htP = 15` bits each (were `13, 13, 12, 11`) and still send the
96 bits just above; their transmitted middle fields become `9` bits each (were `11, 11, 12, 13`), so `mMid` is `340`
bits (was `351`) and `allMid` `475` bits (was `486`): `472` in region 2 (59 bytes, was 60) and `3` in the top field
(was `6`), which is now `204` bits (was `207`); the tail starts at byte `2662` (was `2663`). The gate-carried slot 41
(`GC_BITS = 16`) is unchanged. The three carried-node lemmas take `P ≤ 16` (was `P ≤ 14`) and use `htP_le_16`.
Every public name and every statement shape is kept, `decode_valid` included.

Bit-exact canonical 2,851-byte wire layout (bit `i` of the wire is bit `i % 8` of byte `i / 8`):
- Region 0 (`chainLo`, bytes `0..2024`, bits `0..16199`): `135 × 120b` low bits of `NodeC`
  (`bgs0, bgsHi, bgs5, bgsLo, bgsL, ht[0..3].wots, uPath0`)
- Region 1 (`merkleLo`, bytes `2025..2602`, bits `16200..20823`, `4,624` bits): `37 × 112b` uncarried
  `NodeM` interleaved with `5 × 96b` carried nodes (`auth[l][0]`: `v125 >>> P[l]`, `P = [15, 15, 15, 15]`;
  gate-carried `auth[3][7]`: `v125 >>> 16`)
- Region 2 (`mid`, bytes `2603..2661`, bits `20824..21295`, `472` bits): bits `0..471` of the 475-bit
  `allMid = mMid (340b) ++ cMid (135 × 1b)` (`cMid` in bits `0..134`: hi62 bit 56 of chain node `i` at bit `i`;
  `mMid` in bits `135..474`: 8 bits (hi61 bits `48..55`) per uncarried Merkle node, `24 - P` per carried one);
  `allMid` bits `472..474` ride in the tail as `topBits` bits `201..203`
- Region 3 (`tail`, bytes `2662..2850`, bits `21296..22807`, `1,512` bits): the little-endian integer
  `Σ_{i<177} sym_i 155^i + 155^177 * (ctrHi + 106964 * topBits)`, where `sym_i < 155` is the radix-155 top
  symbol of node `i` (`5 * (top five hi bits) + quint`),
  `ctrHi = ctr0 / 2^18 + 22 * (ctr1 / 2^18 + 22 * (ctr2 / 2^18 + 17 * (ctr3 / 2^18))) < 106964 = 22 * 22 * 17 * 13`,
  and `topBits : BitVec 204 = allMid[472..474] (3b) ++ ctr3Lo (18b) ++ ctr2Lo (18b) ++ ctr1Lo (18b) ++ ctr0Lo (18b)
  ++ salt (129b)` (salt in bits `0..128`). Non-canonical tails (`≥ 155^177 * 106964 * 2^204`) are rejected
  (`validTail = false`).

`mMid` offsets: uncarried `0..39`, slot 5 at `40` (9b), `49..120`, slot 15 at `121` (9b), `130..201`, slot 25 at
`202` (9b), `211..274`, slot 34 at `275` (9b), `284..331`, slot 41 at `332` (8b).

Proves `decode_cleared`, `decode_ctr`, `decode_gc`, `decode_valid`, `decode_encode`, and `encode_decode`
(canonical bijection) and installs the global `WireCodec` instance for `F5_2871`.
-/

namespace ShrincsGolfCandidate.F5_2871.Wire

open ShrincsGolf BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Top39

set_option maxRecDepth 8192
set_option exponentiation.threshold 1600

/-! ### Base-`b` Packing (`Fin k → Fin b`) -/

def packNat (b k : Nat) (f : Fin k → Fin b) : Nat :=
  ∑ i : Fin k, (f i).val * b ^ i.val

theorem packNat_lt (b k : Nat) (f : Fin k → Fin b) : packNat b k f < b ^ k := by
  induction k with
  | zero => simp [packNat]
  | succ k ih =>
    unfold packNat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc)
    unfold packNat at h1; dsimp only at h1
    have h2 : (f (Fin.last k)).val + 1 ≤ b := (f (Fin.last k)).isLt
    have h3 : ((f (Fin.last k)).val + 1) * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at h3
    rw [pow_succ, mul_comm (b ^ k) b]
    omega

theorem unpack_packNat (b k : Nat) (hb : 0 < b) (f : Fin k → Fin b) (j : Fin k) :
    (packNat b k f / b ^ j.val) % b = (f j).val := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    unfold packNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have htail : (∑ i : Fin k, (f i.succ).val * b ^ (i.val + 1)) =
        b * packNat b k (fun i => f i.succ) := by
      unfold packNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']; ring
    rw [htail]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (f 0).isLt
    · intro j'
      simp only [Fin.val_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
      exact ih (fun i => f i.succ) j'

theorem packNat_unpack (b k : Nat) (hb : 0 < b) (x : Nat) (hx : x < b ^ k) :
    packNat b k (fun i => ⟨(x / b ^ i.val) % b, Nat.mod_lt _ hb⟩) = x := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hx; simp [packNat]; omega
  | succ k ih =>
    unfold packNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv : x / b < b ^ k := by
      rw [pow_succ, mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    have htail : (∑ i : Fin k, ((x / b ^ (i.val + 1)) % b) * b ^ (i.val + 1)) =
        b * packNat b k (fun i => ⟨((x / b) / b ^ i.val) % b, Nat.mod_lt _ hb⟩) := by
      unfold packNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [htail, ih (x / b) hdiv, add_comm, Nat.div_add_mod]

/-! ### Fixed-Width Chunk Packing (`k` chunks of `w` bits) -/

def packChunks (w k : Nat) (f : Fin k → BitVec w) : BitVec (w * k) :=
  BitVec.ofNat (w * k) (∑ i : Fin k, (f i).toNat * 2 ^ (w * i.val))

private theorem sum_chunks_lt (w k : Nat) (f : Fin k → BitVec w) :
    (∑ i : Fin k, (f i).toNat * 2 ^ (w * i.val)) < 2 ^ (w * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc)
    have h2 : (f (Fin.last k)).toNat + 1 ≤ 2 ^ w := (f (Fin.last k)).isLt
    have h3 : ((f (Fin.last k)).toNat + 1) * 2 ^ (w * k) ≤ 2 ^ w * 2 ^ (w * k) :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at h3
    have hpow : 2 ^ w * 2 ^ (w * k) = 2 ^ (w * (k + 1)) := by rw [← pow_add]; congr 1; ring
    omega

theorem extractChunk_packChunks {w k : Nat} (f : Fin k → BitVec w) (j : Fin k) :
    (packChunks w k f).extractLsb' (w * j.val) w = f j := by
  apply BitVec.eq_of_toNat_eq
  simp only [packChunks, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (sum_chunks_lt w k f)]
  have hsplit :
      (∑ i : Fin k, (f i).toNat * 2 ^ (w * i.val)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)) +
      (f j).toNat * 2 ^ (w * j.val) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), (f i).toNat * 2 ^ (w * i.val)) := by
    have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin k => i.val < j.val)) {j} := by
      simp [Finset.disjoint_singleton_right]
    have hdisj2 : Disjoint ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j})
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hunion :
        ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j}) ∪
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x.val j.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hlow :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)) <
      2 ^ (w * j.val) := by
    have hbij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)) =
        ∑ i : Fin j.val, (f ⟨i.val, by omega⟩).toNat * 2 ^ (w * i.val) := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]; exact sum_chunks_lt w j.val (fun i => f ⟨i.val, by omega⟩)
  have hhigh :
      ∃ q, (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), (f i).toNat * 2 ^ (w * i.val)) =
        q * 2 ^ (w * (j.val + 1)) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
      (f i).toNat * 2 ^ (w * (i.val - (j.val + 1))), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add]; congr 2
    rw [← Nat.mul_add, Nat.sub_add_cancel hij]
  obtain ⟨q, hq⟩ := hhigh
  rw [hsplit, hq]
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)
  have hpow1 : 2 ^ (w * (j.val + 1)) = 2 ^ w * 2 ^ (w * j.val) := by rw [← pow_add]; congr 1; ring
  rw [hpow1, show lo + (f j).toNat * 2 ^ (w * j.val) + q * (2 ^ w * 2 ^ (w * j.val)) =
      lo + ((f j).toNat + q * 2 ^ w) * 2 ^ (w * j.val) by ring]
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (f j).isLt]

theorem packChunks_extractChunk {w k : Nat} (hw : 0 < w) (b : BitVec (w * k)) :
    packChunks w k (fun i : Fin k => b.extractLsb' (w * i.val) w) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro idx hidx
  let j : Fin k := ⟨idx / w, Nat.div_lt_of_lt_mul hidx⟩
  let r := idx % w
  have hr : r < w := Nat.mod_lt _ hw
  have hdm : w * j.val + r = idx := Nat.div_add_mod idx w
  have h1 := extractChunk_packChunks (fun i : Fin k => b.extractLsb' (w * i.val) w) j
  have h2 := congrArg (fun v : BitVec w => v.getLsbD r) h1
  simpa only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and, hdm] using h2

/-! ### Helper Slice Lemmas for Clean Round-Trip Proofs -/

private theorem extract_append_lo {a b : Nat} (hi : BitVec b) (lo : BitVec a) :
    (hi ++ lo).extractLsb' 0 a = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_append, ↓reduceIte]

private theorem extract_append_hi {a b : Nat} (hi : BitVec b) (lo : BitVec a) :
    (hi ++ lo).extractLsb' a b = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (a + i < a) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extract_append_shift {a b s w : Nat} (hi : BitVec b) (lo : BitVec a) (hs : a ≤ s) :
    (hi ++ lo).extractLsb' s w = hi.extractLsb' (s - a) w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (s + i < a) by omega, ↓reduceIte]
  congr 1; omega

private theorem append_extract_split (a b : Nat) (x : BitVec (b + a)) :
    x.extractLsb' a b ++ x.extractLsb' 0 a = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases ha : i < a
  · simp only [ha, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [ha, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - a < b by omega,
      decide_true, Bool.true_and, show a + (i - a) = i by omega]

private theorem append_extract_cat {n : Nat} (a b c : Nat) (x : BitVec n) :
    x.extractLsb' (a + b) c ++ x.extractLsb' a b = x.extractLsb' a (c + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases hb : i < b
  · simp only [hb, ↓reduceIte, BitVec.getLsbD_extractLsb', show i < c + b by omega,
      decide_true, Bool.true_and]
  · simp only [hb, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - b < c by omega,
      show i < c + b by omega, decide_true, Bool.true_and, show a + b + (i - b) = a + i by omega]

private theorem extractLsb'_self {n : Nat} (x : BitVec n) : x.extractLsb' 0 n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]

private theorem extract_extract {n : Nat} (x : BitVec n) (a b c d : Nat) (h : c + d ≤ b) :
    (x.extractLsb' a b).extractLsb' c d = x.extractLsb' (a + c) d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show c + i < b by omega,
    show a + (c + i) = a + c + i by omega]

/-- The top five bits of an `n`-bit vector, as a number, are its value divided by `2^(n-5)`. -/
private theorem top5_toNat {n : Nat} (x : BitVec n) (s : Nat) (hs : s + 5 = n) :
    (x.extractLsb' s 5).toNat = x.toNat / 2 ^ s := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, hs]
  exact x.isLt

/-! ### Chain, Uncarried Merkle, and Carried Merkle Low/Mid Node Splitting -/

def chainLo120 (n : NodeC) : BitVec 120 := n.2.1.extractLsb' 0 56 ++ n.1
def chainMid6 (n : NodeC) : BitVec 6 := n.2.1.extractLsb' 56 6
def mkNodeC (lo120 : BitVec 120) (mid6 : BitVec 6) (q : Fin 5) : NodeC :=
  (lo120.extractLsb' 0 64, mid6 ++ lo120.extractLsb' 64 56, q)

theorem mkNodeC_parts (n : NodeC) : mkNodeC (chainLo120 n) (chainMid6 n) n.2.2 = n := by
  rcases n with ⟨w0, w1, q⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkNodeC, chainLo120, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkNodeC, chainLo120, chainMid6, BitVec.getLsbD_append]
    by_cases h56 : i < 56
    · simp only [h56, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
        BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, Nat.add_sub_cancel_left, Nat.zero_add]
    · simp only [h56, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 56 < 6 by omega,
        decide_true, Bool.true_and, show 56 + (i - 56) = i by omega]

theorem chainLo120_mkNodeC (lo120 : BitVec 120) (mid6 : BitVec 6) (q : Fin 5) :
    chainLo120 (mkNodeC lo120 mid6 q) = lo120 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [chainLo120, mkNodeC, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 56 by omega,
      decide_true, Bool.true_and, Nat.zero_add, BitVec.getLsbD_append,
      show 64 + (i - 64) = i by omega]

theorem chainMid6_mkNodeC (lo120 : BitVec 120) (mid6 : BitVec 6) (q : Fin 5) :
    chainMid6 (mkNodeC lo120 mid6 q) = mid6 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [chainMid6, mkNodeC, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (56 + i < 56) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

def merkleLo112 (n : NodeM) : BitVec 112 := n.2.1.extractLsb' 0 48 ++ n.1
def merkleMid13 (n : NodeM) : BitVec 13 := n.2.1.extractLsb' 48 13
def mkNodeM (lo112 : BitVec 112) (mid13 : BitVec 13) (q : Fin 5) : NodeM :=
  (lo112.extractLsb' 0 64, mid13 ++ lo112.extractLsb' 64 48, q)

theorem mkNodeM_parts (n : NodeM) : mkNodeM (merkleLo112 n) (merkleMid13 n) n.2.2 = n := by
  rcases n with ⟨w0, w1, q⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkNodeM, merkleLo112, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [mkNodeM, merkleLo112, merkleMid13, BitVec.getLsbD_append]
    by_cases h48 : i < 48
    · simp only [h48, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
        BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, Nat.add_sub_cancel_left, Nat.zero_add]
    · simp only [h48, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 48 < 13 by omega,
        decide_true, Bool.true_and, show 48 + (i - 48) = i by omega]

theorem merkleLo112_mkNodeM (lo112 : BitVec 112) (mid13 : BitVec 13) (q : Fin 5) :
    merkleLo112 (mkNodeM lo112 mid13 q) = lo112 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [merkleLo112, mkNodeM, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 48 by omega,
      decide_true, Bool.true_and, Nat.zero_add, BitVec.getLsbD_append,
      show 64 + (i - 64) = i by omega]

theorem merkleMid13_mkNodeM (lo112 : BitVec 112) (mid13 : BitVec 13) (q : Fin 5) :
    merkleMid13 (mkNodeM lo112 mid13 q) = mid13 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [merkleMid13, mkNodeM, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (48 + i < 48) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Non-quint 125-bit value of a `NodeM`: `hi61 ++ lo64`. -/
def nodeM125 (n : NodeM) : BitVec 125 := n.2.1 ++ n.1

/-- Low 96 bits of `v125 >>> P` for a carried `auth[l][0]` (`P ≤ 16`). -/
def carriedLo96 (P : Nat) (n : NodeM) : BitVec 96 :=
  (nodeM125 n).extractLsb' P 96

/-- Upper `(5 + (24 - P))` bits of `v125 >>> P` for a carried `auth[l][0]`. -/
def carriedMid (P : Nat) (n : NodeM) : BitVec ((5 + (24 - P))) :=
  (nodeM125 n).extractLsb' (P + 96) ((5 + (24 - P)))

/-- Reconstruct a canonically cleared carried `NodeM` from `(lo96, mid_{29-P}, q)` by shifting left by `P`. -/
def mkCarriedNodeM (P : Nat) (lo96 : BitVec 96) (mid : BitVec ((5 + (24 - P)))) (q : Fin 5) : NodeM :=
  let v125 : BitVec 125 := BitVec.ofNat 125 (((mid ++ lo96).toNat) * 2 ^ P)
  (v125.extractLsb' 0 64, v125.extractLsb' 64 61, q)

theorem nodeM125_mkCarriedNodeM (P : Nat) (_hP : P ≤ 16) (lo96 : BitVec 96)
    (mid : BitVec ((5 + (24 - P)))) (q : Fin 5) :
    nodeM125 (mkCarriedNodeM P lo96 mid q) = BitVec.ofNat 125 ((mid ++ lo96).toNat * 2 ^ P) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeM125, mkCarriedNodeM, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 61 by omega,
      decide_true, Bool.true_and, show 64 + (i - 64) = i by omega]

theorem carryTarget_mkCarriedNodeM (l : Fin 4) (lo96 : BitVec 96)
    (mid : BitVec ((5 + (24 - htP l)))) (q : Fin 5) :
    carryTarget l (mkCarriedNodeM (htP l) lo96 mid q) = 0 := by
  have hP := htP_le_16 l
  have hlt : (mid ++ lo96).toNat * 2 ^ htP l < 2 ^ 125 := by
    have hm : (mid ++ lo96).toNat < 2 ^ ((5 + (24 - htP l)) + 96) := (mid ++ lo96).isLt
    have heq : (5 + (24 - htP l)) + 96 + htP l = 125 := by omega
    calc (mid ++ lo96).toNat * 2 ^ htP l
        < 2 ^ ((5 + (24 - htP l)) + 96) * 2 ^ htP l := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 125 := by rw [← pow_add, heq]
  unfold carryTarget mkCarriedNodeM
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdvd : 2 ^ htP l ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact Nat.mul_mod_left _ _

theorem carriedLo96_mkCarriedNodeM (P : Nat) (hP : P ≤ 16) (lo96 : BitVec 96)
    (mid : BitVec ((5 + (24 - P)))) (q : Fin 5) :
    carriedLo96 P (mkCarriedNodeM P lo96 mid q) = lo96 := by
  unfold carriedLo96
  rw [nodeM125_mkCarriedNodeM P hP]
  have hlt : (mid ++ lo96).toNat * 2 ^ P < 2 ^ 125 := by
    have hm : (mid ++ lo96).toNat < 2 ^ ((5 + (24 - P)) + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ P
        < 2 ^ ((5 + (24 - P)) + 96) * 2 ^ P := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 125 := by rw [← pow_add]; congr 1; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ P)]
  have h96 : (mid ++ lo96).extractLsb' 0 96 = lo96 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append, ↓reduceIte]
  have := congrArg BitVec.toNat h96
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using this

theorem carriedMid_mkCarriedNodeM (P : Nat) (hP : P ≤ 16) (lo96 : BitVec 96)
    (mid : BitVec ((5 + (24 - P)))) (q : Fin 5) :
    carriedMid P (mkCarriedNodeM P lo96 mid q) = mid := by
  unfold carriedMid
  rw [nodeM125_mkCarriedNodeM P hP]
  have hlt : (mid ++ lo96).toNat * 2 ^ P < 2 ^ 125 := by
    have hm : (mid ++ lo96).toNat < 2 ^ ((5 + (24 - P)) + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ P
        < 2 ^ ((5 + (24 - P)) + 96) * 2 ^ P := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 125 := by rw [← pow_add]; congr 1; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ P)]
  have hm : (mid ++ lo96).extractLsb' 96 ((5 + (24 - P))) = mid := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (96 + i < 96) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have := congrArg BitVec.toNat hm
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_add] using this

theorem mkCarriedNodeM_parts (l : Fin 4) (n : NodeM) (hcl : carryTarget l n = 0) :
    mkCarriedNodeM (htP l) (carriedLo96 (htP l) n) (carriedMid (htP l) n) n.2.2 = n := by
  have hP := htP_le_16 l
  have h125 : (carriedMid (htP l) n ++ carriedLo96 (htP l) n).toNat * 2 ^ htP l =
      (nodeM125 n).toNat := by
    have hrem : (nodeM125 n).toNat % 2 ^ htP l = 0 := by
      have hlo : (nodeM125 n).extractLsb' 0 64 = n.1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [nodeM125, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
      have hmod64 : (nodeM125 n).toNat % 2 ^ 64 = n.1.toNat := by
        have := congrArg BitVec.toNat hlo
        simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using this
      have hdvd : 2 ^ htP l ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd (nodeM125 n).toNat hdvd, hmod64]
      exact hcl
    have happ : (carriedMid (htP l) n ++ carriedLo96 (htP l) n).toNat =
        (nodeM125 n).toNat / 2 ^ htP l := by
      have hbv : (carriedMid (htP l) n ++ carriedLo96 (htP l) n) =
          (nodeM125 n).extractLsb' (htP l) ((5 + (24 - htP l)) + 96) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [carriedMid, carriedLo96, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
          hi, decide_true, Bool.true_and]
        by_cases h96 : i < 96
        · simp only [h96, ↓reduceIte, decide_true, Bool.true_and]
        · simp only [h96, ↓reduceIte, show i - 96 < (5 + (24 - htP l)) by omega, decide_true, Bool.true_and]
          congr 1; omega
      have hto := congrArg BitVec.toNat hbv
      rw [hto, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have hlt : (nodeM125 n).toNat / 2 ^ htP l < 2 ^ ((5 + (24 - htP l)) + 96) := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show htP l + ((5 + (24 - htP l)) + 96) = 125 by omega]
        exact (nodeM125 n).isLt
      exact Nat.mod_eq_of_lt hlt
    rw [happ, mul_comm]
    have hdm := Nat.div_add_mod (nodeM125 n).toNat (2 ^ htP l)
    omega
  rcases n with ⟨w0, w1, q⟩
  unfold mkCarriedNodeM
  rw [h125]
  have hself : BitVec.ofNat 125 (nodeM125 (w0, w1, q)).toNat = nodeM125 (w0, w1, q) :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hself]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM125, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM125, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-! ### Carried nodes with a wider payload (`P ≤ 24`; the gate-carried `auth[3][7]` has `P = 16`) -/

theorem nodeM125_mkCarriedNodeM' (P : Nat) (lo96 : BitVec 96)
    (mid : BitVec ((5 + (24 - P)))) (q : Fin 5) :
    nodeM125 (mkCarriedNodeM P lo96 mid q) = BitVec.ofNat 125 ((mid ++ lo96).toNat * 2 ^ P) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeM125, mkCarriedNodeM, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 61 by omega,
      decide_true, Bool.true_and, show 64 + (i - 64) = i by omega]

theorem carriedLo96_mkCarriedNodeM' (P : Nat) (hP : P ≤ 24) (lo96 : BitVec 96)
    (mid : BitVec ((5 + (24 - P)))) (q : Fin 5) :
    carriedLo96 P (mkCarriedNodeM P lo96 mid q) = lo96 := by
  unfold carriedLo96
  rw [nodeM125_mkCarriedNodeM' P]
  have hlt : (mid ++ lo96).toNat * 2 ^ P < 2 ^ 125 := by
    have hm : (mid ++ lo96).toNat < 2 ^ ((5 + (24 - P)) + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ P
        < 2 ^ ((5 + (24 - P)) + 96) * 2 ^ P := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 125 := by rw [← pow_add]; congr 1; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ P)]
  have h96 : (mid ++ lo96).extractLsb' 0 96 = lo96 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append, ↓reduceIte]
  have := congrArg BitVec.toNat h96
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using this

theorem carriedMid_mkCarriedNodeM' (P : Nat) (hP : P ≤ 24) (lo96 : BitVec 96)
    (mid : BitVec ((5 + (24 - P)))) (q : Fin 5) :
    carriedMid P (mkCarriedNodeM P lo96 mid q) = mid := by
  unfold carriedMid
  rw [nodeM125_mkCarriedNodeM' P]
  have hlt : (mid ++ lo96).toNat * 2 ^ P < 2 ^ 125 := by
    have hm : (mid ++ lo96).toNat < 2 ^ ((5 + (24 - P)) + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ P
        < 2 ^ ((5 + (24 - P)) + 96) * 2 ^ P := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 125 := by rw [← pow_add]; congr 1; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ P)]
  have hm : (mid ++ lo96).extractLsb' 96 ((5 + (24 - P))) = mid := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (96 + i < 96) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have := congrArg BitVec.toNat hm
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_add] using this

theorem gcTarget_mkCarriedNodeM (lo96 : BitVec 96) (mid : BitVec ((5 + (24 - GC_BITS)))) (q : Fin 5) :
    gcTarget (mkCarriedNodeM GC_BITS lo96 mid q) = 0 := by
  have hlt : (mid ++ lo96).toNat * 2 ^ GC_BITS < 2 ^ 125 := by
    have hm : (mid ++ lo96).toNat < 2 ^ ((5 + (24 - GC_BITS)) + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ GC_BITS
        < 2 ^ ((5 + (24 - GC_BITS)) + 96) * 2 ^ GC_BITS := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 125 := by rw [← pow_add]; unfold GC_BITS; norm_num
  unfold gcTarget mkCarriedNodeM
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdvd : 2 ^ GC_BITS ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by decide)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact Nat.mul_mod_left _ _

/-- Reconstruction of a carried node whose low `P` bits are zero (`P ≤ 24`). -/
theorem mkCarriedNodeM_parts_P (P : Nat) (hP : P ≤ 24) (n : NodeM) (hcl : n.1.toNat % 2 ^ P = 0) :
    mkCarriedNodeM P (carriedLo96 P n) (carriedMid P n) n.2.2 = n := by
  have h125 : (carriedMid P n ++ carriedLo96 P n).toNat * 2 ^ P =
      (nodeM125 n).toNat := by
    have hrem : (nodeM125 n).toNat % 2 ^ P = 0 := by
      have hlo : (nodeM125 n).extractLsb' 0 64 = n.1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [nodeM125, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
      have hmod64 : (nodeM125 n).toNat % 2 ^ 64 = n.1.toNat := by
        have := congrArg BitVec.toNat hlo
        simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using this
      have hdvd : 2 ^ P ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd (nodeM125 n).toNat hdvd, hmod64]
      exact hcl
    have happ : (carriedMid P n ++ carriedLo96 P n).toNat =
        (nodeM125 n).toNat / 2 ^ P := by
      have hbv : (carriedMid P n ++ carriedLo96 P n) =
          (nodeM125 n).extractLsb' P ((5 + (24 - P)) + 96) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [carriedMid, carriedLo96, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
          hi, decide_true, Bool.true_and]
        by_cases h96 : i < 96
        · simp only [h96, ↓reduceIte, decide_true, Bool.true_and]
        · simp only [h96, ↓reduceIte, show i - 96 < (5 + (24 - P)) by omega, decide_true, Bool.true_and]
          congr 1; omega
      have hto := congrArg BitVec.toNat hbv
      rw [hto, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have hlt : (nodeM125 n).toNat / 2 ^ P < 2 ^ ((5 + (24 - P)) + 96) := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show P + ((5 + (24 - P)) + 96) = 125 by omega]
        exact (nodeM125 n).isLt
      exact Nat.mod_eq_of_lt hlt
    rw [happ, mul_comm]
    have hdm := Nat.div_add_mod (nodeM125 n).toNat (2 ^ P)
    omega
  rcases n with ⟨w0, w1, q⟩
  unfold mkCarriedNodeM
  rw [h125]
  have hself : BitVec.ofNat 125 (nodeM125 (w0, w1, q)).toNat = nodeM125 (w0, w1, q) :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hself]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM125, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM125, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- The gate-carried slot (`P = 16`): reconstruction of a cleared `auth[3][7]`. -/
theorem mkCarriedNodeM_parts_gc (n : NodeM) (hcl : gcTarget n = 0) :
    mkCarriedNodeM GC_BITS (carriedLo96 GC_BITS n) (carriedMid GC_BITS n) n.2.2 = n :=
  mkCarriedNodeM_parts_P GC_BITS (by decide) n hcl

/-! ### Radix-155 Top Symbol: `(top 5 mid bits, quint) ↔ one base-155 digit`

A node's old mid field `x : BitVec (5 + w)` (top `5` bits above `w` transmitted mid bits) and its quint `q`
form the top symbol `5 * top5 + q < 160`; valid nodes have symbol `< 155`, sent as one base-155 digit. -/

/-- The `w` low (transmitted) bits of a mid field. -/
def hiMid (w : Nat) (x : BitVec (5 + w)) : BitVec w := x.extractLsb' 0 w

/-- The top five bits of a mid field, as a number `< 32`. -/
def hiTop (w : Nat) (x : BitVec (5 + w)) : Nat := (x.extractLsb' w 5).toNat

/-- Top symbol `5 * top5 + q` of a mid field and quint. -/
def symOf (w : Nat) (x : BitVec (5 + w)) (q : Fin 5) : Nat := 5 * hiTop w x + q.val

/-- Rebuild a mid field from its transmitted bits and the base-155 symbol. -/
def hiOf (w : Nat) (mid : BitVec w) (t : Fin 155) : BitVec (5 + w) := BitVec.ofNat 5 (t.val / 5) ++ mid

/-- The quint of a base-155 symbol. -/
def qOf (t : Fin 155) : Fin 5 := ⟨t.val % 5, Nat.mod_lt _ (by decide)⟩

theorem hiMid_hiOf (w : Nat) (mid : BitVec w) (t : Fin 155) : hiMid w (hiOf w mid t) = mid :=
  extract_append_lo _ _

theorem symOf_hiOf (w : Nat) (mid : BitVec w) (t : Fin 155) : symOf w (hiOf w mid t) (qOf t) = t.val := by
  unfold symOf hiTop hiOf qOf
  rw [extract_append_hi, BitVec.toNat_ofNat]
  have := t.isLt
  dsimp only
  have h8 : t.val / 5 % 2 ^ 5 = t.val / 5 := Nat.mod_eq_of_lt (by omega)
  rw [h8]
  omega

theorem hiOf_parts (w : Nat) (x : BitVec (5 + w)) (q : Fin 5) (t : Fin 155) (ht : t.val = symOf w x q) :
    hiOf w (hiMid w x) t = x := by
  unfold hiOf hiMid
  have h1 : t.val / 5 = (x.extractLsb' w 5).toNat := by
    unfold symOf hiTop at ht; have := q.isLt; omega
  rw [h1]
  have hself : BitVec.ofNat 5 (x.extractLsb' w 5).toNat = x.extractLsb' w 5 :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hself]
  exact append_extract_split w 5 x

theorem qOf_parts (w : Nat) (x : BitVec (5 + w)) (q : Fin 5) (t : Fin 155) (ht : t.val = symOf w x q) :
    qOf t = q := by
  apply Fin.ext
  unfold qOf symOf at *
  have := q.isLt
  dsimp only
  omega

theorem topC_eq (n : NodeC) : topC n = symOf 1 (chainMid6 n) n.2.2 := by
  unfold topC symOf hiTop chainMid6
  rw [extract_extract _ 56 6 1 5 (by decide), top5_toNat _ (56 + 1) (by decide)]

theorem topM_eq (n : NodeM) : topM n = symOf 8 (merkleMid13 n) n.2.2 := by
  unfold topM symOf hiTop merkleMid13
  rw [extract_extract _ 48 13 8 5 (by decide), top5_toNat _ (48 + 8) (by decide)]

theorem topM_eq_carried (P : Nat) (hP : P ≤ 24) (n : NodeM) :
    topM n = symOf (24 - P) (carriedMid P n) n.2.2 := by
  unfold topM symOf hiTop carriedMid
  rw [extract_extract _ (P + 96) _ (24 - P) 5 (by omega)]
  have h122 : (nodeM125 n).extractLsb' (P + 96 + (24 - P)) 5 = n.2.1.extractLsb' 56 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeM125, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (P + 96 + (24 - P) + i < 64) by omega, ↓reduceIte]
    congr 1; omega
  rw [h122, top5_toNat _ 56 (by decide)]

/-! #### Node constructors from `(lo, transmitted mid, base-155 symbol)` -/

def chainMid1 (n : NodeC) : BitVec 1 := hiMid 1 (chainMid6 n)
def mkNodeC' (lo120 : BitVec 120) (mid1 : BitVec 1) (t : Fin 155) : NodeC :=
  mkNodeC lo120 (hiOf 1 mid1 t) (qOf t)

theorem chainLo120_mkNodeC' (lo120 : BitVec 120) (mid1 : BitVec 1) (t : Fin 155) :
    chainLo120 (mkNodeC' lo120 mid1 t) = lo120 := chainLo120_mkNodeC _ _ _

theorem chainMid1_mkNodeC' (lo120 : BitVec 120) (mid1 : BitVec 1) (t : Fin 155) :
    chainMid1 (mkNodeC' lo120 mid1 t) = mid1 := by
  unfold chainMid1 mkNodeC'
  rw [chainMid6_mkNodeC, hiMid_hiOf]

theorem topC_mkNodeC' (lo120 : BitVec 120) (mid1 : BitVec 1) (t : Fin 155) :
    topC (mkNodeC' lo120 mid1 t) = t.val := by
  rw [topC_eq]
  unfold mkNodeC'
  rw [chainMid6_mkNodeC]
  exact symOf_hiOf 1 mid1 t

theorem validC_mkNodeC' (lo120 : BitVec 120) (mid1 : BitVec 1) (t : Fin 155) :
    ValidC (mkNodeC' lo120 mid1 t) := by
  unfold ValidC; rw [topC_mkNodeC']; exact t.isLt

theorem mkNodeC'_parts (n : NodeC) (t : Fin 155) (ht : t.val = topC n) :
    mkNodeC' (chainLo120 n) (chainMid1 n) t = n := by
  rw [topC_eq] at ht
  unfold mkNodeC' chainMid1
  rw [hiOf_parts 1 (chainMid6 n) n.2.2 t ht, qOf_parts 1 (chainMid6 n) n.2.2 t ht]
  exact mkNodeC_parts n

def merkleMid8 (n : NodeM) : BitVec 8 := hiMid 8 (merkleMid13 n)
def mkNodeM' (lo112 : BitVec 112) (mid8 : BitVec 8) (t : Fin 155) : NodeM :=
  mkNodeM lo112 (hiOf 8 mid8 t) (qOf t)

theorem merkleLo112_mkNodeM' (lo112 : BitVec 112) (mid8 : BitVec 8) (t : Fin 155) :
    merkleLo112 (mkNodeM' lo112 mid8 t) = lo112 := merkleLo112_mkNodeM _ _ _

theorem merkleMid8_mkNodeM' (lo112 : BitVec 112) (mid8 : BitVec 8) (t : Fin 155) :
    merkleMid8 (mkNodeM' lo112 mid8 t) = mid8 := by
  unfold merkleMid8 mkNodeM'
  rw [merkleMid13_mkNodeM, hiMid_hiOf]

theorem topM_mkNodeM' (lo112 : BitVec 112) (mid8 : BitVec 8) (t : Fin 155) :
    topM (mkNodeM' lo112 mid8 t) = t.val := by
  rw [topM_eq]
  unfold mkNodeM'
  rw [merkleMid13_mkNodeM]
  exact symOf_hiOf 8 mid8 t

theorem mkNodeM'_parts (n : NodeM) (t : Fin 155) (ht : t.val = topM n) :
    mkNodeM' (merkleLo112 n) (merkleMid8 n) t = n := by
  rw [topM_eq] at ht
  unfold mkNodeM' merkleMid8
  rw [hiOf_parts 8 (merkleMid13 n) n.2.2 t ht, qOf_parts 8 (merkleMid13 n) n.2.2 t ht]
  exact mkNodeM_parts n

/-- Transmitted mid bits (`24 - P`) of a carried node. -/
def carriedMid' (P : Nat) (n : NodeM) : BitVec (24 - P) := hiMid (24 - P) (carriedMid P n)
def mkCarried' (P : Nat) (lo96 : BitVec 96) (mid : BitVec (24 - P)) (t : Fin 155) : NodeM :=
  mkCarriedNodeM P lo96 (hiOf (24 - P) mid t) (qOf t)

theorem carriedLo96_mkCarried' (P : Nat) (hP : P ≤ 24) (lo96 : BitVec 96) (mid : BitVec (24 - P))
    (t : Fin 155) : carriedLo96 P (mkCarried' P lo96 mid t) = lo96 :=
  carriedLo96_mkCarriedNodeM' P hP _ _ _

theorem carriedMid'_mkCarried' (P : Nat) (hP : P ≤ 24) (lo96 : BitVec 96) (mid : BitVec (24 - P))
    (t : Fin 155) : carriedMid' P (mkCarried' P lo96 mid t) = mid := by
  unfold carriedMid' mkCarried'
  rw [carriedMid_mkCarriedNodeM' P hP, hiMid_hiOf]

theorem topM_mkCarried' (P : Nat) (hP : P ≤ 24) (lo96 : BitVec 96) (mid : BitVec (24 - P))
    (t : Fin 155) : topM (mkCarried' P lo96 mid t) = t.val := by
  rw [topM_eq_carried P hP]
  unfold mkCarried'
  rw [carriedMid_mkCarriedNodeM' P hP]
  exact symOf_hiOf (24 - P) mid t

theorem mkCarried'_parts (l : Fin 4) (n : NodeM) (hcl : carryTarget l n = 0) (t : Fin 155)
    (ht : t.val = topM n) :
    mkCarried' (htP l) (carriedLo96 (htP l) n) (carriedMid' (htP l) n) t = n := by
  have hP : htP l ≤ 24 := le_trans (htP_le_16 l) (by decide)
  rw [topM_eq_carried (htP l) hP] at ht
  unfold mkCarried' carriedMid'
  rw [hiOf_parts _ (carriedMid (htP l) n) n.2.2 t ht, qOf_parts _ (carriedMid (htP l) n) n.2.2 t ht]
  exact mkCarriedNodeM_parts l n hcl

theorem mkCarried'_parts_gc (n : NodeM) (hcl : gcTarget n = 0) (t : Fin 155)
    (ht : t.val = topM n) :
    mkCarried' GC_BITS (carriedLo96 GC_BITS n) (carriedMid' GC_BITS n) t = n := by
  rw [topM_eq_carried GC_BITS (by decide)] at ht
  unfold mkCarried' carriedMid'
  rw [hiOf_parts _ (carriedMid GC_BITS n) n.2.2 t ht, qOf_parts _ (carriedMid GC_BITS n) n.2.2 t ht]
  exact mkCarriedNodeM_parts_gc n hcl

/-! ### Flat Node Indexing (`135` Chain + `42` Merkle) -/

def sigChainNode (s : Sig) (i : Fin N_CHAIN) : NodeC :=
  if h0 : i.val < 4 then s.bgs0 ⟨i.val, h0⟩
  else if h1 : i.val < 20 then s.bgsHi ⟨(i.val - 4) / 4, by omega⟩ ⟨(i.val - 4) % 4, Nat.mod_lt _ (by decide)⟩
  else if h2 : i.val = 20 then s.bgs5.guard
  else if h3 : i.val < 25 then s.bgs5.edges ⟨i.val - 21, by omega⟩
  else if h4 : i.val < 45 then s.bgsLo ⟨(i.val - 25) / 4, by omega⟩ ⟨(i.val - 25) % 4, Nat.mod_lt _ (by decide)⟩
  else if h5 : i.val = 45 then s.bgsL.guard
  else if h6 : i.val < 49 then s.bgsL.edges ⟨i.val - 46, by omega⟩
  else if h7 : i.val < 71 then (s.ht ⟨0, by decide⟩).wots ⟨i.val - 49, by change i.val - 49 < 22; omega⟩
  else if h8 : i.val < 93 then (s.ht ⟨1, by decide⟩).wots ⟨i.val - 71, by change i.val - 71 < 22; omega⟩
  else if h9 : i.val < 114 then (s.ht ⟨2, by decide⟩).wots ⟨i.val - 93, by change i.val - 93 < 21; omega⟩
  else if h10 : i.val < 134 then (s.ht ⟨3, by decide⟩).wots ⟨i.val - 114, by change i.val - 114 < 20; omega⟩
  else s.uPath0

def sigMerkleNode (s : Sig) (j : Fin N_MERKLE) : NodeM :=
  if h0 : j.val < 5 then s.uPath ⟨j.val, h0⟩
  else if h1 : j.val < 15 then (s.ht ⟨0, by decide⟩).auth ⟨j.val - 5, by change j.val - 5 < 10; omega⟩
  else if h2 : j.val < 25 then (s.ht ⟨1, by decide⟩).auth ⟨j.val - 15, by change j.val - 15 < 10; omega⟩
  else if h3 : j.val < 34 then (s.ht ⟨2, by decide⟩).auth ⟨j.val - 25, by change j.val - 25 < 9; omega⟩
  else (s.ht ⟨3, by decide⟩).auth ⟨j.val - 34, by have := j.isLt; unfold N_MERKLE at this; change j.val - 34 < 8; omega⟩

def sigFromNodes (getC : Fin N_CHAIN → NodeC) (getM : Fin N_MERKLE → NodeM)
    (salt : Salt) (c0 : BitVec 23) (c1 : BitVec 23) (c2 : BitVec 23) (c3 : BitVec 22)
    (valid : Bool) : Sig :=
  { salt := salt
    uPath0 := getC ⟨134, by decide⟩
    uPath := fun i => getM ⟨i.val, by unfold N_MERKLE; omega⟩
    bgs0 := fun d => getC ⟨d.val, by unfold N_CHAIN; omega⟩
    bgsHi := fun r d => getC ⟨4 + 4 * r.val + d.val, by unfold N_CHAIN; omega⟩
    bgs5 := { guard := getC ⟨20, by decide⟩, edges := fun d => getC ⟨21 + d.val, by unfold N_CHAIN; omega⟩ }
    bgsLo := fun r d => getC ⟨25 + 4 * r.val + d.val, by unfold N_CHAIN; omega⟩
    bgsL := { guard := getC ⟨45, by decide⟩, edges := fun d => getC ⟨46 + d.val, by unfold N_CHAIN; omega⟩ }
    ht := fun l =>
      match l with
      | ⟨0, _⟩ => { wots := fun c => getC ⟨49 + c.val, by have h := c.isLt; change c.val < 22 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨5 + h.val, by have hh := h.isLt; change h.val < 10 at hh; unfold N_MERKLE; omega⟩
                    ctr := c0 }
      | ⟨1, _⟩ => { wots := fun c => getC ⟨71 + c.val, by have h := c.isLt; change c.val < 22 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨15 + h.val, by have hh := h.isLt; change h.val < 10 at hh; unfold N_MERKLE; omega⟩
                    ctr := c1 }
      | ⟨2, _⟩ => { wots := fun c => getC ⟨93 + c.val, by have h := c.isLt; change c.val < 21 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨25 + h.val, by have hh := h.isLt; change h.val < 9 at hh; unfold N_MERKLE; omega⟩
                    ctr := c2 }
      | ⟨3, _⟩ => { wots := fun c => getC ⟨114 + c.val, by have h := c.isLt; change c.val < 20 at h; unfold N_CHAIN; omega⟩
                    auth := fun h => getM ⟨34 + h.val, by have hh := h.isLt; change h.val < 8 at hh; unfold N_MERKLE; omega⟩
                    ctr := c3 }
    validTail := valid }

theorem sigChainNode_sigFromNodes (getC : Fin N_CHAIN → NodeC) (getM : Fin N_MERKLE → NodeM)
    (salt : Salt) (c0 : BitVec 23) (c1 : BitVec 23) (c2 : BitVec 23) (c3 : BitVec 22) (v : Bool)
    (i : Fin N_CHAIN) :
    sigChainNode (sigFromNodes getC getM salt c0 c1 c2 c3 v) i = getC i := by
  unfold sigChainNode sigFromNodes; dsimp only
  by_cases h0 : i.val < 4
  · rw [dif_pos h0]
  · rw [dif_neg h0]
    by_cases h1 : i.val < 20
    · rw [dif_pos h1]; exact congrArg getC (Fin.ext (by dsimp; have := Nat.div_add_mod (i.val - 4) 4; omega))
    · rw [dif_neg h1]
      by_cases h2 : i.val = 20
      · rw [dif_pos h2]; exact congrArg getC (Fin.ext h2.symm)
      · rw [dif_neg h2]
        by_cases h3 : i.val < 25
        · rw [dif_pos h3]; exact congrArg getC (Fin.ext (by dsimp; omega))
        · rw [dif_neg h3]
          by_cases h4 : i.val < 45
          · rw [dif_pos h4]; exact congrArg getC (Fin.ext (by dsimp; have := Nat.div_add_mod (i.val - 25) 4; omega))
          · rw [dif_neg h4]
            by_cases h5 : i.val = 45
            · rw [dif_pos h5]; exact congrArg getC (Fin.ext h5.symm)
            · rw [dif_neg h5]
              by_cases h6 : i.val < 49
              · rw [dif_pos h6]; exact congrArg getC (Fin.ext (by dsimp; omega))
              · rw [dif_neg h6]
                by_cases h7 : i.val < 71
                · rw [dif_pos h7]; exact congrArg getC (Fin.ext (by dsimp; omega))
                · rw [dif_neg h7]
                  by_cases h8 : i.val < 93
                  · rw [dif_pos h8]; exact congrArg getC (Fin.ext (by dsimp; omega))
                  · rw [dif_neg h8]
                    by_cases h9 : i.val < 114
                    · rw [dif_pos h9]; exact congrArg getC (Fin.ext (by dsimp; omega))
                    · rw [dif_neg h9]
                      by_cases h10 : i.val < 134
                      · rw [dif_pos h10]; exact congrArg getC (Fin.ext (by dsimp; omega))
                      · rw [dif_neg h10]
                        exact congrArg getC (Fin.ext (by have := i.isLt; unfold N_CHAIN at this; dsimp; omega))

theorem sigMerkleNode_sigFromNodes (getC : Fin N_CHAIN → NodeC) (getM : Fin N_MERKLE → NodeM)
    (salt : Salt) (c0 : BitVec 23) (c1 : BitVec 23) (c2 : BitVec 23) (c3 : BitVec 22) (v : Bool)
    (j : Fin N_MERKLE) :
    sigMerkleNode (sigFromNodes getC getM salt c0 c1 c2 c3 v) j = getM j := by
  unfold sigMerkleNode sigFromNodes; dsimp only
  by_cases h0 : j.val < 5
  · rw [dif_pos h0]
  · rw [dif_neg h0]
    by_cases h1 : j.val < 15
    · rw [dif_pos h1]; exact congrArg getM (Fin.ext (by dsimp; omega))
    · rw [dif_neg h1]
      by_cases h2 : j.val < 25
      · rw [dif_pos h2]; exact congrArg getM (Fin.ext (by dsimp; omega))
      · rw [dif_neg h2]
        by_cases h3 : j.val < 34
        · rw [dif_pos h3]; exact congrArg getM (Fin.ext (by dsimp; omega))
        · rw [dif_neg h3]; exact congrArg getM (Fin.ext (by dsimp; omega))

theorem sigFromNodes_self (s : Sig) :
    sigFromNodes (sigChainNode s) (sigMerkleNode s) s.salt
      (s.ht ⟨0, by decide⟩).ctr (s.ht ⟨1, by decide⟩).ctr
      (s.ht ⟨2, by decide⟩).ctr (s.ht ⟨3, by decide⟩).ctr s.validTail = s := by
  cases s with
  | mk salt uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL ht validTail =>
    unfold sigFromNodes
    congr 1
    · funext i; simp [sigMerkleNode, i.isLt]
    · funext d; simp [sigChainNode, d.isLt]
    · funext r d
      have hr := r.isLt; have hd := d.isLt
      unfold sigChainNode
      rw [dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
      dsimp only
      have hsub : 4 + 4 * r.val + d.val - 4 = 4 * r.val + d.val := by omega
      have hdiv : (4 * r.val + d.val) / 4 = r.val := by
        rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hd, Nat.add_zero]
      have hmod : (4 * r.val + d.val) % 4 = d.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
      simp only [hsub, hdiv, hmod, Fin.eta]
    · cases bgs5 with
      | mk g e =>
        congr 1
        funext d
        simp [sigChainNode, show ¬ (21 + d.val < 4) by omega,
          show ¬ (21 + d.val < 20) by omega, show 21 + d.val ≠ 20 by omega,
          show 21 + d.val < 25 by omega]
    · funext r d
      have hr := r.isLt; have hd := d.isLt
      unfold sigChainNode
      rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega),
        dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
      dsimp only
      have hsub : 25 + 4 * r.val + d.val - 25 = 4 * r.val + d.val := by omega
      have hdiv : (4 * r.val + d.val) / 4 = r.val := by
        rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hd, Nat.add_zero]
      have hmod : (4 * r.val + d.val) % 4 = d.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
      simp only [hsub, hdiv, hmod, Fin.eta]
    · cases bgsL with
      | mk g e =>
        congr 1
        funext d
        simp [sigChainNode, show ¬ (46 + d.val < 4) by omega,
          show ¬ (46 + d.val < 20) by omega, show 46 + d.val ≠ 20 by omega,
          show ¬ (46 + d.val < 25) by omega, show ¬ (46 + d.val < 45) by omega,
          show 46 + d.val ≠ 45 by omega, show 46 + d.val < 49 by omega]
    · funext l
      fin_cases l <;> dsimp only
      · cases h0 : ht ⟨0, by decide⟩ with
        | mk w a c =>
          congr 1
          · funext i
            have hi := i.isLt; change i.val < 22 at hi
            simp only [sigChainNode, show ¬ (49 + i.val < 4) by omega, show ¬ (49 + i.val < 20) by omega,
              show 49 + i.val ≠ 20 by omega, show ¬ (49 + i.val < 25) by omega,
              show ¬ (49 + i.val < 45) by omega, show 49 + i.val ≠ 45 by omega,
              show ¬ (49 + i.val < 49) by omega, show 49 + i.val < 71 by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h0]
          · funext i
            have hi := i.isLt; change i.val < 10 at hi
            simp only [sigMerkleNode, show ¬ (5 + i.val < 5) by omega, show 5 + i.val < 15 by omega,
              ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, h0]
      · cases h1 : ht ⟨1, by decide⟩ with
        | mk w a c =>
          congr 1
          · funext i
            have hi := i.isLt; change i.val < 22 at hi
            simp only [sigChainNode, show ¬ (71 + i.val < 4) by omega, show ¬ (71 + i.val < 20) by omega,
              show 71 + i.val ≠ 20 by omega, show ¬ (71 + i.val < 25) by omega,
              show ¬ (71 + i.val < 45) by omega, show 71 + i.val ≠ 45 by omega,
              show ¬ (71 + i.val < 49) by omega, show ¬ (71 + i.val < 71) by omega,
              show 71 + i.val < 93 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, h1]
          · funext i
            have hi := i.isLt; change i.val < 10 at hi
            simp only [sigMerkleNode, show ¬ (15 + i.val < 5) by omega, show ¬ (15 + i.val < 15) by omega,
              show 15 + i.val < 25 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, h1]
      · cases h2 : ht ⟨2, by decide⟩ with
        | mk w a c =>
          congr 1
          · funext i
            have hi := i.isLt; change i.val < 21 at hi
            simp only [sigChainNode, show ¬ (93 + i.val < 4) by omega, show ¬ (93 + i.val < 20) by omega,
              show 93 + i.val ≠ 20 by omega, show ¬ (93 + i.val < 25) by omega,
              show ¬ (93 + i.val < 45) by omega, show 93 + i.val ≠ 45 by omega,
              show ¬ (93 + i.val < 49) by omega, show ¬ (93 + i.val < 71) by omega,
              show ¬ (93 + i.val < 93) by omega, show 93 + i.val < 114 by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h2]
          · funext i
            have hi := i.isLt; change i.val < 9 at hi
            simp only [sigMerkleNode, show ¬ (25 + i.val < 5) by omega, show ¬ (25 + i.val < 15) by omega,
              show ¬ (25 + i.val < 25) by omega, show 25 + i.val < 34 by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h2]
      · cases h3 : ht ⟨3, by decide⟩ with
        | mk w a c =>
          congr 1
          · funext i
            have hi := i.isLt; change i.val < 20 at hi
            simp only [sigChainNode, show ¬ (114 + i.val < 4) by omega, show ¬ (114 + i.val < 20) by omega,
              show 114 + i.val ≠ 20 by omega, show ¬ (114 + i.val < 25) by omega,
              show ¬ (114 + i.val < 45) by omega, show 114 + i.val ≠ 45 by omega,
              show ¬ (114 + i.val < 49) by omega, show ¬ (114 + i.val < 71) by omega,
              show ¬ (114 + i.val < 93) by omega, show ¬ (114 + i.val < 114) by omega,
              show 114 + i.val < 134 by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h3]
          · funext i
            simp only [sigMerkleNode, show ¬ (34 + i.val < 5) by omega, show ¬ (34 + i.val < 15) by omega,
              show ¬ (34 + i.val < 25) by omega, show ¬ (34 + i.val < 34) by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, Fin.eta, h3]

/-- Base-155 top symbol of flat node `k` (`0..134` chain, `135..176` Merkle); `% 155` only matters for invalid
nodes, which the codec never round-trips. -/
def sigSym (s : Sig) (k : Fin N_NODES) : Fin 155 :=
  if h : k.val < N_CHAIN then ⟨topC (sigChainNode s ⟨k.val, h⟩) % 155, Nat.mod_lt _ (by decide)⟩
  else ⟨topM (sigMerkleNode s ⟨k.val - N_CHAIN, by have := k.isLt; unfold N_NODES N_CHAIN N_MERKLE at *; omega⟩) % 155,
    Nat.mod_lt _ (by decide)⟩

private theorem dite_pred {α : Sort _} (P : α → Prop) {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α}
    (ht : ∀ h, P (t h)) (he : ∀ h, P (e h)) : P (dite c t e) := by
  by_cases h : c
  · rw [dif_pos h]; exact ht h
  · rw [dif_neg h]; exact he h

theorem nodesValid_chain (s : Sig) (hv : NodesValid s) (i : Fin N_CHAIN) : ValidC (sigChainNode s i) := by
  obtain ⟨h0, -, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hv
  unfold sigChainNode
  exact dite_pred ValidC (fun _ => h2 _) fun _ => dite_pred ValidC (fun _ => h3 _ _) fun _ =>
    dite_pred ValidC (fun _ => h4) fun _ => dite_pred ValidC (fun _ => h5 _) fun _ =>
    dite_pred ValidC (fun _ => h6 _ _) fun _ => dite_pred ValidC (fun _ => h7) fun _ =>
    dite_pred ValidC (fun _ => h8 _) fun _ => dite_pred ValidC (fun _ => (h9 _).1 _) fun _ =>
    dite_pred ValidC (fun _ => (h9 _).1 _) fun _ => dite_pred ValidC (fun _ => (h9 _).1 _) fun _ =>
    dite_pred ValidC (fun _ => (h9 _).1 _) fun _ => h0

theorem nodesValid_merkle (s : Sig) (hv : NodesValid s) (j : Fin N_MERKLE) : ValidM (sigMerkleNode s j) := by
  obtain ⟨-, h1, -, -, -, -, -, -, -, h9⟩ := hv
  unfold sigMerkleNode
  exact dite_pred ValidM (fun _ => h1 _) fun _ => dite_pred ValidM (fun _ => (h9 _).2 _) fun _ =>
    dite_pred ValidM (fun _ => (h9 _).2 _) fun _ => dite_pred ValidM (fun _ => (h9 _).2 _) fun _ => (h9 _).2 _

theorem nodesValid_sigFromNodes (getC : Fin N_CHAIN → NodeC) (getM : Fin N_MERKLE → NodeM)
    (salt : Salt) (c0 : BitVec 23) (c1 : BitVec 23) (c2 : BitVec 23) (c3 : BitVec 22) (v : Bool)
    (hC : ∀ i, ValidC (getC i)) (hM : ∀ j, ValidM (getM j)) :
    NodesValid (sigFromNodes getC getM salt c0 c1 c2 c3 v) := by
  refine ⟨hC _, fun _ => hM _, fun _ => hC _, fun _ _ => hC _, hC _, fun _ => hC _, fun _ _ => hC _, hC _,
    fun _ => hC _, fun l => ?_⟩
  fin_cases l <;> exact ⟨fun _ => hC _, fun _ => hM _⟩

/-! ### Exact 2,851-Byte Wire Encoder & Decoder (10 Fixed-Width Merkle Regions; `auth[3][7]` gate-carried) -/

def encodeMerkleLo (getM : Fin N_MERKLE → NodeM) : BitVec 4624 :=
  let mU  : BitVec 560  := packChunks 112 5 (fun k => merkleLo112 (getM ⟨k.val, by unfold N_MERKLE; omega⟩))
  let m0c : BitVec 96   := carriedLo96 15 (getM ⟨5, by decide⟩)
  let m0u : BitVec 1008 := packChunks 112 9 (fun k => merkleLo112 (getM ⟨6 + k.val, by unfold N_MERKLE; omega⟩))
  let m1c : BitVec 96   := carriedLo96 15 (getM ⟨15, by decide⟩)
  let m1u : BitVec 1008 := packChunks 112 9 (fun k => merkleLo112 (getM ⟨16 + k.val, by unfold N_MERKLE; omega⟩))
  let m2c : BitVec 96   := carriedLo96 15 (getM ⟨25, by decide⟩)
  let m2u : BitVec 896  := packChunks 112 8 (fun k => merkleLo112 (getM ⟨26 + k.val, by unfold N_MERKLE; omega⟩))
  let m3c : BitVec 96   := carriedLo96 15 (getM ⟨34, by decide⟩)
  let m3u : BitVec 672  := packChunks 112 6 (fun k => merkleLo112 (getM ⟨35 + k.val, by unfold N_MERKLE; omega⟩))
  let m4c : BitVec 96   := carriedLo96 GC_BITS (getM ⟨41, by decide⟩)
  ((((((((m4c ++ m3u) ++ m3c) ++ m2u) ++ m2c) ++ m1u) ++ m1c) ++ m0u) ++ m0c) ++ mU

def encodeMerkleMid (getM : Fin N_MERKLE → NodeM) : BitVec 340 :=
  let mmU  : BitVec 40 := packChunks 8 5 (fun k => merkleMid8 (getM ⟨k.val, by unfold N_MERKLE; omega⟩))
  let mm0c : BitVec 9 := carriedMid' 15 (getM ⟨5, by decide⟩)
  let mm0u : BitVec 72 := packChunks 8 9 (fun k => merkleMid8 (getM ⟨6 + k.val, by unfold N_MERKLE; omega⟩))
  let mm1c : BitVec 9 := carriedMid' 15 (getM ⟨15, by decide⟩)
  let mm1u : BitVec 72 := packChunks 8 9 (fun k => merkleMid8 (getM ⟨16 + k.val, by unfold N_MERKLE; omega⟩))
  let mm2c : BitVec 9 := carriedMid' 15 (getM ⟨25, by decide⟩)
  let mm2u : BitVec 64 := packChunks 8 8 (fun k => merkleMid8 (getM ⟨26 + k.val, by unfold N_MERKLE; omega⟩))
  let mm3c : BitVec 9 := carriedMid' 15 (getM ⟨34, by decide⟩)
  let mm3u : BitVec 48 := packChunks 8 6 (fun k => merkleMid8 (getM ⟨35 + k.val, by unfold N_MERKLE; omega⟩))
  let mm4c : BitVec 8 := carriedMid' GC_BITS (getM ⟨41, by decide⟩)
  ((((((((mm4c ++ mm3u) ++ mm3c) ++ mm2u) ++ mm2c) ++ mm1u) ++ mm1c) ++ mm0u) ++ mm0c) ++ mmU

def decodeMerkleNode (merkleLo : BitVec 4624) (mMid : BitVec 340) (q : Fin N_MERKLE → Fin 155)
    (j : Fin N_MERKLE) : NodeM :=
  if _h0 : j.val < 5 then
    mkNodeM' ((merkleLo.extractLsb' 0 560).extractLsb' (112 * j.val) 112)
            ((mMid.extractLsb' 0 40).extractLsb' (8 * j.val) 8) (q j)
  else if _h1 : j.val = 5 then
    mkCarried' 15 (merkleLo.extractLsb' 560 96) (mMid.extractLsb' 40 9) (q j)
  else if _h2 : j.val < 15 then
    mkNodeM' ((merkleLo.extractLsb' 656 1008).extractLsb' (112 * (j.val - 6)) 112)
            ((mMid.extractLsb' 49 72).extractLsb' (8 * (j.val - 6)) 8) (q j)
  else if _h3 : j.val = 15 then
    mkCarried' 15 (merkleLo.extractLsb' 1664 96) (mMid.extractLsb' 121 9) (q j)
  else if _h4 : j.val < 25 then
    mkNodeM' ((merkleLo.extractLsb' 1760 1008).extractLsb' (112 * (j.val - 16)) 112)
            ((mMid.extractLsb' 130 72).extractLsb' (8 * (j.val - 16)) 8) (q j)
  else if _h5 : j.val = 25 then
    mkCarried' 15 (merkleLo.extractLsb' 2768 96) (mMid.extractLsb' 202 9) (q j)
  else if _h6 : j.val < 34 then
    mkNodeM' ((merkleLo.extractLsb' 2864 896).extractLsb' (112 * (j.val - 26)) 112)
            ((mMid.extractLsb' 211 64).extractLsb' (8 * (j.val - 26)) 8) (q j)
  else if _h7 : j.val = 34 then
    mkCarried' 15 (merkleLo.extractLsb' 3760 96) (mMid.extractLsb' 275 9) (q j)
  else if _h8 : j.val < 41 then
    mkNodeM' ((merkleLo.extractLsb' 3856 672).extractLsb' (112 * (j.val - 35)) 112)
            ((mMid.extractLsb' 284 48).extractLsb' (8 * (j.val - 35)) 8) (q j)
  else
    mkCarried' GC_BITS (merkleLo.extractLsb' 4528 96) (mMid.extractLsb' 332 8) (q j)

/-- Mixed-radix counter high digit
`ctr0 / 2^18 + 22 * (ctr1 / 2^18 + 22 * (ctr2 / 2^18 + 17 * (ctr3 / 2^18))) < 106,964`. -/
def ctrHiOf (c0 : BitVec 23) (c1 : BitVec 23) (c2 : BitVec 23) (c3 : BitVec 22) : Nat :=
  c0.toNat / 2 ^ 18 + 22 * (c1.toNat / 2 ^ 18 + 22 * (c2.toNat / 2 ^ 18 + 17 * (c3.toNat / 2 ^ 18)))

def encodeSig (s : Sig) : Bytes SIG_BYTES :=
  let chainLo : BitVec 16200 := packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode s i))
  let merkleLo : BitVec 4624 := encodeMerkleLo (sigMerkleNode s)
  let allMid : BitVec 475 :=
    encodeMerkleMid (sigMerkleNode s) ++ packChunks 1 N_CHAIN (fun i => chainMid1 (sigChainNode s i))
  let c0 : BitVec 23 := (s.ht ⟨0, by decide⟩).ctr
  let c1 : BitVec 23 := (s.ht ⟨1, by decide⟩).ctr
  let c2 : BitVec 23 := (s.ht ⟨2, by decide⟩).ctr
  let c3 : BitVec 22 := (s.ht ⟨3, by decide⟩).ctr
  let topBits : BitVec TOP_BITS :=
    ((((allMid.extractLsb' 472 3 ++ c3.extractLsb' 0 18) ++ c2.extractLsb' 0 18) ++ c1.extractLsb' 0 18) ++
      c0.extractLsb' 0 18) ++ s.salt
  let tail : BitVec 1512 := BitVec.ofNat 1512
    (packNat 155 N_NODES (sigSym s) + 155 ^ N_NODES * (ctrHiOf c0 c1 c2 c3 + 106964 * topBits.toNat))
  ((tail ++ allMid.extractLsb' 0 472) ++ merkleLo) ++ chainLo

private def decodeSigParts (chainLo : BitVec 16200) (merkleLo : BitVec 4624)
    (midLo : BitVec 472) (tail : BitVec 1512) : Sig :=
  let tailNat : Nat := tail.toNat
  let valid : Bool := decide (tailNat < TAIL_LIMIT)
  let dNat : Nat := tailNat % 155 ^ N_NODES
  let rest : Nat := tailNat / 155 ^ N_NODES
  let ctrHi : Nat := rest % 106964
  let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS (rest / 106964)
  let salt : Salt := topBits.extractLsb' 0 129
  let ctr0 : BitVec 23 := BitVec.ofNat 23 ((topBits.extractLsb' 129 18).toNat + 2 ^ 18 * (ctrHi % 22))
  let ctr1 : BitVec 23 := BitVec.ofNat 23 ((topBits.extractLsb' 147 18).toNat + 2 ^ 18 * (ctrHi / 22 % 22))
  let ctr2 : BitVec 23 := BitVec.ofNat 23 ((topBits.extractLsb' 165 18).toNat + 2 ^ 18 * (ctrHi / 484 % 17))
  let ctr3 : BitVec 22 := BitVec.ofNat 22 ((topBits.extractLsb' 183 18).toNat + 2 ^ 18 * (ctrHi / 8228))
  let allMid : BitVec 475 := topBits.extractLsb' 201 3 ++ midLo
  let cMid : BitVec 135 := allMid.extractLsb' 0 135
  let mMid : BitVec 340 := allMid.extractLsb' 135 340
  let getC (i : Fin N_CHAIN) : NodeC :=
    mkNodeC' (chainLo.extractLsb' (120 * i.val) 120)
            (cMid.extractLsb' (1 * i.val) 1)
            ⟨(dNat / 155 ^ i.val) % 155, Nat.mod_lt _ (by decide)⟩
  let getM : Fin N_MERKLE → NodeM :=
    decodeMerkleNode merkleLo mMid (fun j => ⟨(dNat / 155 ^ (N_CHAIN + j.val)) % 155, Nat.mod_lt _ (by decide)⟩)
  sigFromNodes getC getM salt ctr0 ctr1 ctr2 ctr3 valid

def decodeSig (raw : Bytes SIG_BYTES) : Sig :=
  decodeSigParts (raw.extractLsb' 0 16200) (raw.extractLsb' 16200 4624)
    (raw.extractLsb' 20824 472) (raw.extractLsb' 21296 1512)

/-! ### Merkle Region Round-Trip Lemmas -/

private theorem decodeMerkleNode_encode (getM : Fin N_MERKLE → NodeM)
    (hc0 : carryTarget ⟨0, by decide⟩ (getM ⟨5, by decide⟩) = 0)
    (hc1 : carryTarget ⟨1, by decide⟩ (getM ⟨15, by decide⟩) = 0)
    (hc2 : carryTarget ⟨2, by decide⟩ (getM ⟨25, by decide⟩) = 0)
    (hc3 : carryTarget ⟨3, by decide⟩ (getM ⟨34, by decide⟩) = 0)
    (hc4 : gcTarget (getM ⟨41, by decide⟩) = 0)
    (q : Fin N_MERKLE → Fin 155) (hq : ∀ k, (q k).val = topM (getM k))
    (j : Fin N_MERKLE) :
    decodeMerkleNode (encodeMerkleLo getM) (encodeMerkleMid getM) q j = getM j := by
  unfold decodeMerkleNode encodeMerkleLo encodeMerkleMid
  dsimp only
  by_cases h0 : j.val < 5
  · rw [dif_pos h0, extract_append_lo, extract_append_lo]
    rw [extractChunk_packChunks (w := 112) (k := 5) _ ⟨j.val, h0⟩,
        extractChunk_packChunks (w := 8) (k := 5) _ ⟨j.val, h0⟩]
    exact mkNodeM'_parts _ _ (hq j)
  · rw [dif_neg h0]
    by_cases h1 : j.val = 5
    · rw [dif_pos h1, extract_append_shift _ _ (by decide), extract_append_lo,
          extract_append_shift _ _ (by decide), extract_append_lo]
      have hj : j = ⟨5, by decide⟩ := Fin.ext h1
      subst hj; exact mkCarried'_parts ⟨0, by decide⟩ _ hc0 _ (hq _)
    · rw [dif_neg h1]
      by_cases h2 : j.val < 15
      · rw [dif_pos h2]
        rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
        rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
        rw [extractChunk_packChunks (w := 112) (k := 9) _ ⟨j.val - 6, by omega⟩,
            extractChunk_packChunks (w := 8) (k := 9) _ ⟨j.val - 6, by omega⟩]
        have hj : (⟨6 + (j.val - 6), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
        rw [hj]; exact mkNodeM'_parts _ _ (hq j)
      · rw [dif_neg h2]
        by_cases h3 : j.val = 15
        · rw [dif_pos h3]
          rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
              extract_append_shift _ _ (by decide), extract_append_lo]
          rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
              extract_append_shift _ _ (by decide), extract_append_lo]
          have hj : j = ⟨15, by decide⟩ := Fin.ext h3
          subst hj; exact mkCarried'_parts ⟨1, by decide⟩ _ hc1 _ (hq _)
        · rw [dif_neg h3]
          by_cases h4 : j.val < 25
          · rw [dif_pos h4]
            rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
            rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
            rw [extractChunk_packChunks (w := 112) (k := 9) _ ⟨j.val - 16, by omega⟩,
                extractChunk_packChunks (w := 8) (k := 9) _ ⟨j.val - 16, by omega⟩]
            have hj : (⟨16 + (j.val - 16), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
            rw [hj]; exact mkNodeM'_parts _ _ (hq j)
          · rw [dif_neg h4]
            by_cases h5 : j.val = 25
            · rw [dif_pos h5]
              rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                  extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                  extract_append_shift _ _ (by decide), extract_append_lo]
              rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                  extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                  extract_append_shift _ _ (by decide), extract_append_lo]
              have hj : j = ⟨25, by decide⟩ := Fin.ext h5
              subst hj; exact mkCarried'_parts ⟨2, by decide⟩ _ hc2 _ (hq _)
            · rw [dif_neg h5]
              by_cases h6 : j.val < 34
              · rw [dif_pos h6]
                rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                    extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                    extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                    extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                    extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                rw [extractChunk_packChunks (w := 112) (k := 8) _ ⟨j.val - 26, by omega⟩,
                    extractChunk_packChunks (w := 8) (k := 8) _ ⟨j.val - 26, by omega⟩]
                have hj : (⟨26 + (j.val - 26), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
                rw [hj]; exact mkNodeM'_parts _ _ (hq j)
              · rw [dif_neg h6]
                by_cases h7 : j.val = 34
                · rw [dif_pos h7]
                  rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_lo]
                  rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                      extract_append_shift _ _ (by decide), extract_append_lo]
                  have hj : j = ⟨34, by decide⟩ := Fin.ext h7
                  subst hj; exact mkCarried'_parts ⟨3, by decide⟩ _ hc3 _ (hq _)
                · rw [dif_neg h7]
                  by_cases h8 : j.val < 41
                  · rw [dif_pos h8]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
                    have hlt6 : j.val - 35 < 6 := by omega
                    rw [extractChunk_packChunks (w := 112) (k := 6) _ ⟨j.val - 35, hlt6⟩,
                        extractChunk_packChunks (w := 8) (k := 6) _ ⟨j.val - 35, hlt6⟩]
                    have hj : (⟨35 + (j.val - 35), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
                    rw [hj]; exact mkNodeM'_parts _ _ (hq j)
                  · rw [dif_neg h8]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
                    have h41 : j.val = 41 := by have := j.isLt; unfold N_MERKLE at this; omega
                    have hj : j = ⟨41, by decide⟩ := Fin.ext h41
                    subst hj; exact mkCarried'_parts_gc _ hc4 _ (hq _)

private theorem encodeMerkleLo_decode (merkleLo : BitVec 4624) (mMid : BitVec 340) (q : Fin N_MERKLE → Fin 155) :
    encodeMerkleLo (decodeMerkleNode merkleLo mMid q) = merkleLo := by
  unfold encodeMerkleLo
  have hU : packChunks 112 5 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 0 560 := by
    have hf : (fun k : Fin 5 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 5 => (merkleLo.extractLsb' 0 560).extractLsb' (112 * k.val) 112) := by
      funext k; simp only [decodeMerkleNode, k.isLt, ↓reduceDIte, merkleLo112_mkNodeM']
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h0c : carriedLo96 15 (decodeMerkleNode merkleLo mMid q ⟨5, by decide⟩) =
      merkleLo.extractLsb' 560 96 := by
    simp only [decodeMerkleNode, show ¬ (5 < 5) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarried' 15 (by decide) _ _ _
  have h0u : packChunks 112 9 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 656 1008 := by
    have hf : (fun k : Fin 9 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (merkleLo.extractLsb' 656 1008).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (6 + k.val < 5) by omega, show 6 + k.val ≠ 5 by omega,
        show 6 + k.val < 15 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM']
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h1c : carriedLo96 15 (decodeMerkleNode merkleLo mMid q ⟨15, by decide⟩) =
      merkleLo.extractLsb' 1664 96 := by
    simp only [decodeMerkleNode, show ¬ (15 < 5) by decide, show (15 : Nat) ≠ 5 by decide,
      show ¬ (15 < 15) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarried' 15 (by decide) _ _ _
  have h1u : packChunks 112 9 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 1760 1008 := by
    have hf : (fun k : Fin 9 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (merkleLo.extractLsb' 1760 1008).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (16 + k.val < 5) by omega, show 16 + k.val ≠ 5 by omega,
        show ¬ (16 + k.val < 15) by omega, show 16 + k.val ≠ 15 by omega,
        show 16 + k.val < 25 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM']
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h2c : carriedLo96 15 (decodeMerkleNode merkleLo mMid q ⟨25, by decide⟩) =
      merkleLo.extractLsb' 2768 96 := by
    simp only [decodeMerkleNode, show ¬ (25 < 5) by decide, show (25 : Nat) ≠ 5 by decide,
      show ¬ (25 < 15) by decide, show (25 : Nat) ≠ 15 by decide, show ¬ (25 < 25) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarried' 15 (by decide) _ _ _
  have h2u : packChunks 112 8 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 2864 896 := by
    have hf : (fun k : Fin 8 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 8 => (merkleLo.extractLsb' 2864 896).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (26 + k.val < 5) by omega, show 26 + k.val ≠ 5 by omega,
        show ¬ (26 + k.val < 15) by omega, show 26 + k.val ≠ 15 by omega,
        show ¬ (26 + k.val < 25) by omega, show 26 + k.val ≠ 25 by omega,
        show 26 + k.val < 34 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM']
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3c : carriedLo96 15 (decodeMerkleNode merkleLo mMid q ⟨34, by decide⟩) =
      merkleLo.extractLsb' 3760 96 := by
    simp only [decodeMerkleNode, show ¬ (34 < 5) by decide, show (34 : Nat) ≠ 5 by decide,
      show ¬ (34 < 15) by decide, show (34 : Nat) ≠ 15 by decide, show ¬ (34 < 25) by decide,
      show (34 : Nat) ≠ 25 by decide, show ¬ (34 < 34) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarried' 15 (by decide) _ _ _
  have h3u : packChunks 112 6 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 3856 672 := by
    have hf : (fun k : Fin 6 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 6 => (merkleLo.extractLsb' 3856 672).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (35 + k.val < 5) by omega, show 35 + k.val ≠ 5 by omega,
        show ¬ (35 + k.val < 15) by omega, show 35 + k.val ≠ 15 by omega,
        show ¬ (35 + k.val < 25) by omega, show 35 + k.val ≠ 25 by omega,
        show ¬ (35 + k.val < 34) by omega, show 35 + k.val ≠ 34 by omega,
        show 35 + k.val < 41 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM']
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h4c : carriedLo96 GC_BITS (decodeMerkleNode merkleLo mMid q ⟨41, by decide⟩) =
      merkleLo.extractLsb' 4528 96 := by
    simp only [decodeMerkleNode, show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide,
      show ¬ (41 < 15) by decide, show (41 : Nat) ≠ 15 by decide, show ¬ (41 < 25) by decide,
      show (41 : Nat) ≠ 25 by decide, show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide,
      show ¬ (41 < 41) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarried' GC_BITS (by decide) _ _ _
  dsimp only
  rw [hU, h0c, h0u, h1c, h1u, h2c, h2u, h3c, h3u, h4c]
  rw [append_extract_cat 3856 672 96 merkleLo,
      append_extract_cat 3760 96 (96 + 672) merkleLo,
      append_extract_cat 2864 896 (96 + 672 + 96) merkleLo,
      append_extract_cat 2768 96 (96 + 672 + 96 + 896) merkleLo,
      append_extract_cat 1760 1008 (96 + 672 + 96 + 896 + 96) merkleLo,
      append_extract_cat 1664 96 (96 + 672 + 96 + 896 + 96 + 1008) merkleLo,
      append_extract_cat 656 1008 (96 + 672 + 96 + 896 + 96 + 1008 + 96) merkleLo,
      append_extract_cat 560 96 (96 + 672 + 96 + 896 + 96 + 1008 + 96 + 1008) merkleLo,
      append_extract_cat 0 560 (96 + 672 + 96 + 896 + 96 + 1008 + 96 + 1008 + 96) merkleLo]
  exact extractLsb'_self merkleLo

private theorem encodeMerkleMid_decode (merkleLo : BitVec 4624) (mMid : BitVec 340) (q : Fin N_MERKLE → Fin 155) :
    encodeMerkleMid (decodeMerkleNode merkleLo mMid q) = mMid := by
  unfold encodeMerkleMid
  have hU : packChunks 8 5 (fun k => merkleMid8 (decodeMerkleNode merkleLo mMid q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 0 40 := by
    have hf : (fun k : Fin 5 => merkleMid8 (decodeMerkleNode merkleLo mMid q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 5 => (mMid.extractLsb' 0 40).extractLsb' (8 * k.val) 8) := by
      funext k; simp only [decodeMerkleNode, k.isLt, ↓reduceDIte, merkleMid8_mkNodeM']
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h0c : carriedMid' 15 (decodeMerkleNode merkleLo mMid q ⟨5, by decide⟩) =
      mMid.extractLsb' 40 9 := by
    simp only [decodeMerkleNode, show ¬ (5 < 5) by decide, ↓reduceDIte]
    exact carriedMid'_mkCarried' 15 (by decide) _ _ _
  have h0u : packChunks 8 9 (fun k => merkleMid8 (decodeMerkleNode merkleLo mMid q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 49 72 := by
    have hf : (fun k : Fin 9 => merkleMid8 (decodeMerkleNode merkleLo mMid q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (mMid.extractLsb' 49 72).extractLsb' (8 * k.val) 8) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (6 + k.val < 5) by omega, show 6 + k.val ≠ 5 by omega,
        show 6 + k.val < 15 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid8_mkNodeM']
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h1c : carriedMid' 15 (decodeMerkleNode merkleLo mMid q ⟨15, by decide⟩) =
      mMid.extractLsb' 121 9 := by
    simp only [decodeMerkleNode, show ¬ (15 < 5) by decide, show (15 : Nat) ≠ 5 by decide,
      show ¬ (15 < 15) by decide, ↓reduceDIte]
    exact carriedMid'_mkCarried' 15 (by decide) _ _ _
  have h1u : packChunks 8 9 (fun k => merkleMid8 (decodeMerkleNode merkleLo mMid q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 130 72 := by
    have hf : (fun k : Fin 9 => merkleMid8 (decodeMerkleNode merkleLo mMid q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (mMid.extractLsb' 130 72).extractLsb' (8 * k.val) 8) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (16 + k.val < 5) by omega, show 16 + k.val ≠ 5 by omega,
        show ¬ (16 + k.val < 15) by omega, show 16 + k.val ≠ 15 by omega,
        show 16 + k.val < 25 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid8_mkNodeM']
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h2c : carriedMid' 15 (decodeMerkleNode merkleLo mMid q ⟨25, by decide⟩) =
      mMid.extractLsb' 202 9 := by
    simp only [decodeMerkleNode, show ¬ (25 < 5) by decide, show (25 : Nat) ≠ 5 by decide,
      show ¬ (25 < 15) by decide, show (25 : Nat) ≠ 15 by decide, show ¬ (25 < 25) by decide, ↓reduceDIte]
    exact carriedMid'_mkCarried' 15 (by decide) _ _ _
  have h2u : packChunks 8 8 (fun k => merkleMid8 (decodeMerkleNode merkleLo mMid q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 211 64 := by
    have hf : (fun k : Fin 8 => merkleMid8 (decodeMerkleNode merkleLo mMid q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 8 => (mMid.extractLsb' 211 64).extractLsb' (8 * k.val) 8) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (26 + k.val < 5) by omega, show 26 + k.val ≠ 5 by omega,
        show ¬ (26 + k.val < 15) by omega, show 26 + k.val ≠ 15 by omega,
        show ¬ (26 + k.val < 25) by omega, show 26 + k.val ≠ 25 by omega,
        show 26 + k.val < 34 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid8_mkNodeM']
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3c : carriedMid' 15 (decodeMerkleNode merkleLo mMid q ⟨34, by decide⟩) =
      mMid.extractLsb' 275 9 := by
    simp only [decodeMerkleNode, show ¬ (34 < 5) by decide, show (34 : Nat) ≠ 5 by decide,
      show ¬ (34 < 15) by decide, show (34 : Nat) ≠ 15 by decide, show ¬ (34 < 25) by decide,
      show (34 : Nat) ≠ 25 by decide, show ¬ (34 < 34) by decide, ↓reduceDIte]
    exact carriedMid'_mkCarried' 15 (by decide) _ _ _
  have h3u : packChunks 8 6 (fun k => merkleMid8 (decodeMerkleNode merkleLo mMid q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 284 48 := by
    have hf : (fun k : Fin 6 => merkleMid8 (decodeMerkleNode merkleLo mMid q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 6 => (mMid.extractLsb' 284 48).extractLsb' (8 * k.val) 8) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (35 + k.val < 5) by omega, show 35 + k.val ≠ 5 by omega,
        show ¬ (35 + k.val < 15) by omega, show 35 + k.val ≠ 15 by omega,
        show ¬ (35 + k.val < 25) by omega, show 35 + k.val ≠ 25 by omega,
        show ¬ (35 + k.val < 34) by omega, show 35 + k.val ≠ 34 by omega,
        show 35 + k.val < 41 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid8_mkNodeM']
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h4c : carriedMid' GC_BITS (decodeMerkleNode merkleLo mMid q ⟨41, by decide⟩) =
      mMid.extractLsb' 332 8 := by
    simp only [decodeMerkleNode, show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide,
      show ¬ (41 < 15) by decide, show (41 : Nat) ≠ 15 by decide, show ¬ (41 < 25) by decide,
      show (41 : Nat) ≠ 25 by decide, show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide,
      show ¬ (41 < 41) by decide, ↓reduceDIte]
    exact carriedMid'_mkCarried' GC_BITS (by decide) _ _ _
  dsimp only
  rw [hU, h0c, h0u, h1c, h1u, h2c, h2u, h3c, h3u, h4c]
  rw [append_extract_cat 284 48 8 mMid,
      append_extract_cat 275 9 (8 + 48) mMid,
      append_extract_cat 211 64 (8 + 48 + 9) mMid,
      append_extract_cat 202 9 (8 + 48 + 9 + 64) mMid,
      append_extract_cat 130 72 (8 + 48 + 9 + 64 + 9) mMid,
      append_extract_cat 121 9 (8 + 48 + 9 + 64 + 9 + 72) mMid,
      append_extract_cat 49 72 (8 + 48 + 9 + 64 + 9 + 72 + 9) mMid,
      append_extract_cat 40 9 (8 + 48 + 9 + 64 + 9 + 72 + 9 + 72) mMid,
      append_extract_cat 0 40 (8 + 48 + 9 + 64 + 9 + 72 + 9 + 72 + 9) mMid]
  exact extractLsb'_self mMid

private theorem decodeMerkleNode_top (merkleLo : BitVec 4624) (mMid : BitVec 340)
    (q : Fin N_MERKLE → Fin 155) (j : Fin N_MERKLE) :
    topM (decodeMerkleNode merkleLo mMid q j) = (q j).val := by
  unfold decodeMerkleNode
  split_ifs <;> first | exact topM_mkNodeM' _ _ _ | exact topM_mkCarried' _ (by decide) _ _ _

private theorem validM_decodeMerkleNode (merkleLo : BitVec 4624) (mMid : BitVec 340)
    (q : Fin N_MERKLE → Fin 155) (j : Fin N_MERKLE) : ValidM (decodeMerkleNode merkleLo mMid q j) := by
  unfold ValidM; rw [decodeMerkleNode_top]; exact (q j).isLt

/-! ### Main Wire Codec Theorems & Global `WireCodec` Instance -/

theorem decode_cleared (raw : Bytes SIG_BYTES) : CarryCleared (decodeSig raw) := by
  intro l
  unfold decodeSig decodeSigParts sigFromNodes authZero
  fin_cases l <;> dsimp only
  · simp only [decodeMerkleNode, show ¬ (5 < 5) by decide, ↓reduceDIte]
    exact carryTarget_mkCarriedNodeM ⟨0, by decide⟩ _ _ _
  · simp only [decodeMerkleNode, show ¬ (15 < 5) by decide, show (15 : Nat) ≠ 5 by decide,
      show ¬ (15 < 15) by decide, ↓reduceDIte]
    exact carryTarget_mkCarriedNodeM ⟨1, by decide⟩ _ _ _
  · simp only [decodeMerkleNode, show ¬ (25 < 5) by decide, show (25 : Nat) ≠ 5 by decide,
      show ¬ (25 < 15) by decide, show (25 : Nat) ≠ 15 by decide, show ¬ (25 < 25) by decide, ↓reduceDIte]
    exact carryTarget_mkCarriedNodeM ⟨2, by decide⟩ _ _ _
  · simp only [decodeMerkleNode, show ¬ (34 < 5) by decide, show (34 : Nat) ≠ 5 by decide,
      show ¬ (34 < 15) by decide, show (34 : Nat) ≠ 15 by decide, show ¬ (34 < 25) by decide,
      show (34 : Nat) ≠ 25 by decide, show ¬ (34 < 34) by decide, ↓reduceDIte]
    exact carryTarget_mkCarriedNodeM ⟨3, by decide⟩ _ _ _

private theorem ofNat_lo_hi_lt (n e k : Nat) (lo : BitVec e) (hi : Nat) (hhi : hi < k)
    (hcap : k * 2 ^ e ≤ 2 ^ n) :
    (BitVec.ofNat n (lo.toNat + 2 ^ e * hi)).toNat = lo.toNat + 2 ^ e * hi ∧
      lo.toNat + 2 ^ e * hi < k * 2 ^ e := by
  have hlo := lo.isLt
  have hlt : lo.toNat + 2 ^ e * hi < k * 2 ^ e := by
    have : 2 ^ e * hi + 2 ^ e ≤ 2 ^ e * k := by
      rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ hhi
    rw [mul_comm k]; omega
  refine ⟨?_, hlt⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hcap)]

private theorem ofNat_lo_hi_bound (n e k : Nat) (lo : BitVec e) (hi : Nat) (hhi : hi < k)
    (hcap : k * 2 ^ e ≤ 2 ^ n) : (BitVec.ofNat n (lo.toNat + 2 ^ e * hi)).toNat < k * 2 ^ e := by
  rw [(ofNat_lo_hi_lt n e k lo hi hhi hcap).1]; exact (ofNat_lo_hi_lt n e k lo hi hhi hcap).2

theorem decode_ctr (raw : Bytes SIG_BYTES) : CtrInBounds (decodeSig raw) := by
  intro l
  unfold decodeSig decodeSigParts sigFromNodes
  fin_cases l <;> dsimp only
  · exact ofNat_lo_hi_bound 23 18 22 _ _ (Nat.mod_lt _ (by decide)) (by decide)
  · exact ofNat_lo_hi_bound 23 18 22 _ _ (Nat.mod_lt _ (by decide)) (by decide)
  · exact ofNat_lo_hi_bound 23 18 17 _ _ (Nat.mod_lt _ (by decide)) (by decide)
  · exact ofNat_lo_hi_bound 22 18 13 _ _ (by omega) (by decide)

/-- The decoded `auth[3][7]` is a carried node with `P = 16`, so its gate-carried bits are zero. -/
theorem decode_gc (raw : Bytes SIG_BYTES) : GcCleared (decodeSig raw) := by
  unfold GcCleared decodeSig decodeSigParts sigFromNodes gcIdx
  dsimp only
  simp only [decodeMerkleNode, show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide,
    show ¬ (41 < 15) by decide, show (41 : Nat) ≠ 15 by decide, show ¬ (41 < 25) by decide,
    show (41 : Nat) ≠ 25 by decide, show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide,
    show ¬ (41 < 41) by decide, ↓reduceDIte]
  exact gcTarget_mkCarriedNodeM _ _ _

/-- Every decoded node has a radix-155 top symbol (`< 155`). -/
theorem decode_valid (raw : Bytes SIG_BYTES) : NodesValid (decodeSig raw) := by
  unfold decodeSig decodeSigParts
  exact nodesValid_sigFromNodes _ _ _ _ _ _ _ _ (fun _ => validC_mkNodeC' _ _ _)
    (fun _ => validM_decodeMerkleNode _ _ _ _)

private theorem decodeSigParts_of (chainLo : BitVec 16200) (merkleLo : BitVec 4624)
    (midLo : BitVec 472) (tail : BitVec 1512)
    (dNat ctrHi : Nat) (topBits : BitVec TOP_BITS)
    (hlt : tail.toNat < TAIL_LIMIT)
    (hq : tail.toNat % 155 ^ N_NODES = dNat)
    (hh : tail.toNat / 155 ^ N_NODES % 106964 = ctrHi)
    (htop : BitVec.ofNat TOP_BITS (tail.toNat / 155 ^ N_NODES / 106964) = topBits) :
    decodeSigParts chainLo merkleLo midLo tail =
      sigFromNodes
        (fun i => mkNodeC' (chainLo.extractLsb' (120 * i.val) 120)
            (((topBits.extractLsb' 201 3 ++ midLo).extractLsb' 0 135).extractLsb' (1 * i.val) 1)
            ⟨(dNat / 155 ^ i.val) % 155, Nat.mod_lt _ (by decide)⟩)
        (decodeMerkleNode merkleLo ((topBits.extractLsb' 201 3 ++ midLo).extractLsb' 135 340)
            (fun j => ⟨(dNat / 155 ^ (N_CHAIN + j.val)) % 155, Nat.mod_lt _ (by decide)⟩))
        (topBits.extractLsb' 0 129)
        (BitVec.ofNat 23 ((topBits.extractLsb' 129 18).toNat + 2 ^ 18 * (ctrHi % 22)))
        (BitVec.ofNat 23 ((topBits.extractLsb' 147 18).toNat + 2 ^ 18 * (ctrHi / 22 % 22)))
        (BitVec.ofNat 23 ((topBits.extractLsb' 165 18).toNat + 2 ^ 18 * (ctrHi / 484 % 17)))
        (BitVec.ofNat 22 ((topBits.extractLsb' 183 18).toNat + 2 ^ 18 * (ctrHi / 8228))) true := by
  unfold decodeSigParts; dsimp only
  simp only [decide_eq_true hlt, hq, hh, htop]

/-- Low `e` bits plus `2^e *` high digit rebuild a counter below `k * 2^e`. -/
private theorem ctr_split_eq {n : Nat} (c : BitVec n) (e : Nat) (_hen : e ≤ n) :
    BitVec.ofNat n ((c.extractLsb' 0 e).toNat + 2 ^ e * (c.toNat / 2 ^ e)) = c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_add_div, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt c.isLt]

theorem decode_encode (s : Sig) (hv : s.validTail = true) (hcl : CarryCleared s)
    (hctr : CtrInBounds s) (hgc : GcCleared s) (hnv : NodesValid s) :
    decodeSig (encodeSig s) = s := by
  let chainLo : BitVec 16200 := packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode s i))
  let merkleLo : BitVec 4624 := encodeMerkleLo (sigMerkleNode s)
  let cMid : BitVec 135 := packChunks 1 N_CHAIN (fun i => chainMid1 (sigChainNode s i))
  let mMid : BitVec 340 := encodeMerkleMid (sigMerkleNode s)
  let allMid : BitVec 475 := mMid ++ cMid
  let c0 : BitVec 23 := (s.ht ⟨0, by decide⟩).ctr
  let c1 : BitVec 23 := (s.ht ⟨1, by decide⟩).ctr
  let c2 : BitVec 23 := (s.ht ⟨2, by decide⟩).ctr
  let c3 : BitVec 22 := (s.ht ⟨3, by decide⟩).ctr
  let topBits : BitVec TOP_BITS :=
    ((((allMid.extractLsb' 472 3 ++ c3.extractLsb' 0 18) ++ c2.extractLsb' 0 18) ++ c1.extractLsb' 0 18) ++
      c0.extractLsb' 0 18) ++ s.salt
  let ctrHi : Nat := ctrHiOf c0 c1 c2 c3
  let X : Nat := ctrHi + 106964 * topBits.toNat
  let tailNat := packNat 155 N_NODES (sigSym s) + 155 ^ N_NODES * X
  have hb0 : c0.toNat < 22 * 2 ^ 18 := hctr ⟨0, by decide⟩
  have hb1 : c1.toNat < 22 * 2 ^ 18 := hctr ⟨1, by decide⟩
  have hb2 : c2.toNat < 17 * 2 ^ 18 := hctr ⟨2, by decide⟩
  have hb3 : c3.toNat < 13 * 2 ^ 18 := hctr ⟨3, by decide⟩
  have hd0 : c0.toNat / 2 ^ 18 < 22 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb0)
  have hd1 : c1.toNat / 2 ^ 18 < 22 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb1)
  have hd2 : c2.toNat / 2 ^ 18 < 17 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb2)
  have hd3 : c3.toNat / 2 ^ 18 < 13 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb3)
  have hHlt : ctrHi < 106964 := by dsimp only [ctrHi, ctrHiOf]; omega
  have hqlt : packNat 155 N_NODES (sigSym s) < 155 ^ N_NODES := packNat_lt _ _ _
  have hT : TAIL_LIMIT = 155 ^ N_NODES * (106964 * 2 ^ TOP_BITS) := by
    unfold TAIL_LIMIT CTR_HI_RADIX; rw [mul_assoc]
  have htail_lt : tailNat < TAIL_LIMIT := by
    have ht : topBits.toNat < 2 ^ TOP_BITS := topBits.isLt
    have hX : X + 1 ≤ 106964 * 2 ^ TOP_BITS := by dsimp only [X]; omega
    have hmul : 155 ^ N_NODES * X + 155 ^ N_NODES ≤ 155 ^ N_NODES * (106964 * 2 ^ TOP_BITS) := by
      rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ hX
    rw [hT]; dsimp only [tailNat]; omega
  have htail1512 : tailNat < 2 ^ 1512 := lt_trans htail_lt tail_limit_lt
  have hraw : encodeSig s = ((BitVec.ofNat 1512 tailNat ++ allMid.extractLsb' 0 472) ++ merkleLo) ++ chainLo := rfl
  have hex_chain : (encodeSig s).extractLsb' 0 16200 = chainLo := by rw [hraw]; exact extract_append_lo _ _
  have hex_merkle : (encodeSig s).extractLsb' 16200 4624 = merkleLo := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_lo]
  have hex_mid : (encodeSig s).extractLsb' 20824 472 = allMid.extractLsb' 0 472 := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
  have hex_tail : (encodeSig s).extractLsb' 21296 1512 = BitVec.ofNat 1512 tailNat := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
  have htn : (BitVec.ofNat 1512 tailNat).toNat = tailNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htail1512]
  have hqmod : tailNat % 155 ^ N_NODES = packNat 155 N_NODES (sigSym s) := by
    dsimp only [tailNat]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqlt]
  have hrest : tailNat / 155 ^ N_NODES = X := by
    dsimp only [tailNat]; rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hqlt, Nat.zero_add]
  have hHmod : X % 106964 = ctrHi := by
    dsimp only [X]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hHlt]
  have hXdiv : X / 106964 = topBits.toNat := by
    dsimp only [X]; rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hHlt, Nat.zero_add]
  have htop_bv : BitVec.ofNat TOP_BITS topBits.toNat = topBits := BitVec.eq_of_toNat_eq (by simp)
  have hsalt : topBits.extractLsb' 0 129 = s.salt := extract_append_lo _ _
  have hc0Lo : topBits.extractLsb' 129 18 = c0.extractLsb' 0 18 := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_lo]
  have hc1Lo : topBits.extractLsb' 147 18 = c1.extractLsb' 0 18 := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_lo]
  have hc2Lo : topBits.extractLsb' 165 18 = c2.extractLsb' 0 18 := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_lo]
  have hc3Lo : topBits.extractLsb' 183 18 = c3.extractLsb' 0 18 := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
  have hmidHi : topBits.extractLsb' 201 3 = allMid.extractLsb' 472 3 := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
  have hallMid : topBits.extractLsb' 201 3 ++ allMid.extractLsb' 0 472 = allMid := by
    rw [hmidHi]; exact append_extract_split 472 3 allMid
  have hh0 : ctrHi % 22 = c0.toNat / 2 ^ 18 := by dsimp only [ctrHi, ctrHiOf]; omega
  have hh1 : ctrHi / 22 % 22 = c1.toNat / 2 ^ 18 := by dsimp only [ctrHi, ctrHiOf]; omega
  have hh2 : ctrHi / 484 % 17 = c2.toNat / 2 ^ 18 := by dsimp only [ctrHi, ctrHiOf]; omega
  have hh3 : ctrHi / 8228 = c3.toNat / 2 ^ 18 := by dsimp only [ctrHi, ctrHiOf]; omega
  have hc0Re : BitVec.ofNat 23 ((topBits.extractLsb' 129 18).toNat + 2 ^ 18 * (ctrHi % 22)) = c0 := by
    rw [hc0Lo, hh0]; exact ctr_split_eq c0 18 (by decide)
  have hc1Re : BitVec.ofNat 23 ((topBits.extractLsb' 147 18).toNat + 2 ^ 18 * (ctrHi / 22 % 22)) = c1 := by
    rw [hc1Lo, hh1]; exact ctr_split_eq c1 18 (by decide)
  have hc2Re : BitVec.ofNat 23 ((topBits.extractLsb' 165 18).toNat + 2 ^ 18 * (ctrHi / 484 % 17)) = c2 := by
    rw [hc2Lo, hh2]; exact ctr_split_eq c2 18 (by decide)
  have hc3Re : BitVec.ofNat 22 ((topBits.extractLsb' 183 18).toNat + 2 ^ 18 * (ctrHi / 8228)) = c3 := by
    rw [hc3Lo, hh3]; exact ctr_split_eq c3 18 (by decide)
  have hcMid_eq : allMid.extractLsb' 0 135 = cMid := extract_append_lo _ _
  have hmMid_eq : allMid.extractLsb' 135 340 = mMid := extract_append_hi _ _
  have hsym : ∀ k : Fin N_NODES, (packNat 155 N_NODES (sigSym s) / 155 ^ k.val) % 155 = (sigSym s k).val :=
    fun k => unpack_packNat 155 N_NODES (by decide) (sigSym s) k
  have hgetC :
      (fun i : Fin N_CHAIN =>
        mkNodeC' (chainLo.extractLsb' (120 * i.val) 120)
                (cMid.extractLsb' (1 * i.val) 1)
                ⟨(packNat 155 N_NODES (sigSym s) / 155 ^ i.val) % 155, Nat.mod_lt _ (by decide)⟩) =
      sigChainNode s := by
    funext i
    rw [extractChunk_packChunks (w := 120) (k := N_CHAIN) _ i,
        extractChunk_packChunks (w := 1) (k := N_CHAIN) _ i]
    apply mkNodeC'_parts
    dsimp only
    rw [hsym ⟨i.val, by have := i.isLt; unfold N_CHAIN N_NODES at *; omega⟩]
    have hvi := nodesValid_chain s hnv i
    unfold ValidC at hvi
    simp only [sigSym, i.isLt, ↓reduceDIte, Fin.eta]
    exact Nat.mod_eq_of_lt hvi
  have hqM : ∀ j : Fin N_MERKLE,
      ((⟨(packNat 155 N_NODES (sigSym s) / 155 ^ (N_CHAIN + j.val)) % 155, Nat.mod_lt _ (by decide)⟩ : Fin 155)).val =
        topM (sigMerkleNode s j) := by
    intro j
    have hjlt := j.isLt; unfold N_MERKLE at hjlt
    dsimp only
    rw [hsym ⟨N_CHAIN + j.val, by unfold N_CHAIN N_NODES; omega⟩]
    have hvj := nodesValid_merkle s hnv j
    unfold ValidM at hvj
    simp only [sigSym, show ¬ (N_CHAIN + j.val < N_CHAIN) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
      Fin.eta]
    exact Nat.mod_eq_of_lt hvj
  have hc4 : gcTarget (sigMerkleNode s ⟨41, by decide⟩) = 0 := by
    have hm : sigMerkleNode s ⟨41, by decide⟩ = (s.ht ⟨3, by decide⟩).auth gcIdx := by
      simp only [sigMerkleNode, show ¬ (41 < 5) by decide, show ¬ (41 < 15) by decide,
        show ¬ (41 < 25) by decide, show ¬ (41 < 34) by decide, ↓reduceDIte]
      rfl
    rw [hm]; exact hgc
  have hgetM :
      decodeMerkleNode merkleLo mMid
        (fun j => ⟨(packNat 155 N_NODES (sigSym s) / 155 ^ (N_CHAIN + j.val)) % 155, Nat.mod_lt _ (by decide)⟩) =
      sigMerkleNode s := by
    funext j
    exact decodeMerkleNode_encode (sigMerkleNode s) (hcl ⟨0, by decide⟩) (hcl ⟨1, by decide⟩)
      (hcl ⟨2, by decide⟩) (hcl ⟨3, by decide⟩) hc4 _ hqM j
  unfold decodeSig
  rw [hex_chain, hex_merkle, hex_mid, hex_tail]
  rw [decodeSigParts_of chainLo merkleLo (allMid.extractLsb' 0 472) (BitVec.ofNat 1512 tailNat)
        (packNat 155 N_NODES (sigSym s)) ctrHi topBits
        (by rw [htn]; exact htail_lt)
        (by rw [htn]; exact hqmod)
        (by rw [htn, hrest]; exact hHmod)
        (by rw [htn, hrest, hXdiv]; exact htop_bv)]
  rw [hallMid, hcMid_eq, hmMid_eq, hsalt, hc0Re, hc1Re, hc2Re, hc3Re, hgetC, hgetM, ← hv]
  exact sigFromNodes_self s

theorem encode_decode (raw : Bytes SIG_BYTES) (hv : (decodeSig raw).validTail = true) :
    encodeSig (decodeSig raw) = raw := by
  let chainLo : BitVec 16200 := raw.extractLsb' 0 16200
  let merkleLo : BitVec 4624 := raw.extractLsb' 16200 4624
  let midLo : BitVec 472 := raw.extractLsb' 20824 472
  let tail : BitVec 1512 := raw.extractLsb' 21296 1512
  let tailNat : Nat := tail.toNat
  have hlt : tailNat < TAIL_LIMIT := by
    unfold decodeSig decodeSigParts sigFromNodes at hv; dsimp only at hv
    exact of_decide_eq_true hv
  let dNat := tailNat % 155 ^ N_NODES
  let rest := tailNat / 155 ^ N_NODES
  let ctrHi := rest % 106964
  let topNat := rest / 106964
  have hT : TAIL_LIMIT = 155 ^ N_NODES * (106964 * 2 ^ TOP_BITS) := by
    unfold TAIL_LIMIT CTR_HI_RADIX; rw [mul_assoc]
  have hrest_lt : rest < 106964 * 2 ^ TOP_BITS := Nat.div_lt_of_lt_mul (hT ▸ hlt)
  have htop_lt : topNat < 2 ^ TOP_BITS := Nat.div_lt_of_lt_mul hrest_lt
  have hHlt : ctrHi < 106964 := Nat.mod_lt _ (by decide)
  let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS topNat
  let salt : Salt := topBits.extractLsb' 0 129
  let lo0 : BitVec 18 := topBits.extractLsb' 129 18
  let lo1 : BitVec 18 := topBits.extractLsb' 147 18
  let lo2 : BitVec 18 := topBits.extractLsb' 165 18
  let lo3 : BitVec 18 := topBits.extractLsb' 183 18
  let ctr0 : BitVec 23 := BitVec.ofNat 23 (lo0.toNat + 2 ^ 18 * (ctrHi % 22))
  let ctr1 : BitVec 23 := BitVec.ofNat 23 (lo1.toNat + 2 ^ 18 * (ctrHi / 22 % 22))
  let ctr2 : BitVec 23 := BitVec.ofNat 23 (lo2.toNat + 2 ^ 18 * (ctrHi / 484 % 17))
  let ctr3 : BitVec 22 := BitVec.ofNat 22 (lo3.toNat + 2 ^ 18 * (ctrHi / 8228))
  let midHi : BitVec 3 := topBits.extractLsb' 201 3
  let allMid : BitVec 475 := midHi ++ midLo
  let cMid : BitVec 135 := allMid.extractLsb' 0 135
  let mMid : BitVec 340 := allMid.extractLsb' 135 340
  let getC (i : Fin N_CHAIN) : NodeC :=
    mkNodeC' (chainLo.extractLsb' (120 * i.val) 120)
            (cMid.extractLsb' (1 * i.val) 1)
            ⟨(dNat / 155 ^ i.val) % 155, Nat.mod_lt _ (by decide)⟩
  let getM : Fin N_MERKLE → NodeM :=
    decodeMerkleNode merkleLo mMid (fun j => ⟨(dNat / 155 ^ (N_CHAIN + j.val)) % 155, Nat.mod_lt _ (by decide)⟩)
  have hdec : decodeSig raw = sigFromNodes getC getM salt ctr0 ctr1 ctr2 ctr3 true := by
    unfold decodeSig decodeSigParts; dsimp only; rw [decide_eq_true hlt]
  have hchain : ∀ i : Fin N_CHAIN, sigChainNode (decodeSig raw) i = getC i := by
    intro i; rw [hdec]; exact sigChainNode_sigFromNodes ..
  have hmerkle : sigMerkleNode (decodeSig raw) = getM := by
    funext j; rw [hdec]; exact sigMerkleNode_sigFromNodes ..
  have hchainLo : packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode (decodeSig raw) i)) = chainLo := by
    have hf : (fun i : Fin N_CHAIN => chainLo120 (sigChainNode (decodeSig raw) i)) =
        (fun i => chainLo.extractLsb' (120 * i.val) 120) := by
      funext i; rw [hchain i]; exact chainLo120_mkNodeC' ..
    rw [hf]; exact packChunks_extractChunk (w := 120) (k := N_CHAIN) (by decide) chainLo
  have hmerkleLo : encodeMerkleLo (sigMerkleNode (decodeSig raw)) = merkleLo := by
    rw [hmerkle]
    exact encodeMerkleLo_decode merkleLo mMid _
  have hcMid : packChunks 1 N_CHAIN (fun i => chainMid1 (sigChainNode (decodeSig raw) i)) = cMid := by
    have hf : (fun i : Fin N_CHAIN => chainMid1 (sigChainNode (decodeSig raw) i)) =
        (fun i => cMid.extractLsb' (1 * i.val) 1) := by
      funext i; rw [hchain i]; exact chainMid1_mkNodeC' ..
    rw [hf]; exact packChunks_extractChunk (w := 1) (k := N_CHAIN) (by decide) cMid
  have hmMid : encodeMerkleMid (sigMerkleNode (decodeSig raw)) = mMid := by
    rw [hmerkle]
    exact encodeMerkleMid_decode merkleLo mMid _
  have hallMid : mMid ++ cMid = allMid := append_extract_split 135 340 allMid
  have hmidHiRe : allMid.extractLsb' 472 3 = midHi := extract_append_hi _ _
  have hmidLoRe : allMid.extractLsb' 0 472 = midLo := extract_append_lo _ _
  have hc0 := ofNat_lo_hi_lt 23 18 22 lo0 (ctrHi % 22) (Nat.mod_lt _ (by decide)) (by decide)
  have hc1 := ofNat_lo_hi_lt 23 18 22 lo1 (ctrHi / 22 % 22) (Nat.mod_lt _ (by decide)) (by decide)
  have hc2 := ofNat_lo_hi_lt 23 18 17 lo2 (ctrHi / 484 % 17) (Nat.mod_lt _ (by decide)) (by decide)
  have hc3 := ofNat_lo_hi_lt 22 18 13 lo3 (ctrHi / 8228) (by omega) (by decide)
  have hlo0 := lo0.isLt
  have hlo1 := lo1.isLt
  have hlo2 := lo2.isLt
  have hlo3 := lo3.isLt
  have hc0Lo : ctr0.extractLsb' 0 18 = lo0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hc0.1]; omega
  have hc1Lo : ctr1.extractLsb' 0 18 = lo1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hc1.1]; omega
  have hc2Lo : ctr2.extractLsb' 0 18 = lo2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hc2.1]; omega
  have hc3Lo : ctr3.extractLsb' 0 18 = lo3 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hc3.1]; omega
  have hHi : ctrHiOf ctr0 ctr1 ctr2 ctr3 = ctrHi := by
    unfold ctrHiOf
    rw [hc0.1, hc1.1, hc2.1, hc3.1]
    omega
  have htopRe : ((((midHi ++ lo3) ++ lo2) ++ lo1) ++ lo0) ++ salt = topBits := by
    dsimp only [midHi, lo3, lo2, lo1, lo0, salt]
    rw [append_extract_cat 183 18 3 topBits,
        append_extract_cat 165 18 (3 + 18) topBits,
        append_extract_cat 147 18 (3 + 18 + 18) topBits,
        append_extract_cat 129 18 (3 + 18 + 18 + 18) topBits,
        append_extract_cat 0 129 (3 + 18 + 18 + 18 + 18) topBits]
    exact extractLsb'_self topBits
  have hsymPack : packNat 155 N_NODES (sigSym (decodeSig raw)) = dNat := by
    have hq : sigSym (decodeSig raw) = fun k : Fin N_NODES =>
        ⟨(dNat / 155 ^ k.val) % 155, Nat.mod_lt _ (by decide)⟩ := by
      funext k; unfold sigSym
      apply Fin.ext
      by_cases hk : k.val < N_CHAIN
      · rw [dif_pos hk]; dsimp only; rw [hchain]
        dsimp only [getC]
        rw [topC_mkNodeC']
        exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      · rw [dif_neg hk]; dsimp only; rw [hmerkle]
        dsimp only [getM]
        rw [decodeMerkleNode_top]
        dsimp only
        rw [Nat.add_sub_of_le (by omega)]
        exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    rw [hq]
    exact packNat_unpack 155 N_NODES (by decide) dNat (Nat.mod_lt _ (by positivity))
  have htailRe : BitVec.ofNat 1512 (dNat + 155 ^ N_NODES * (ctrHi + 106964 * topBits.toNat)) = tail := by
    have htopN : topBits.toNat = topNat := by
      simp only [topBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop_lt]
    rw [htopN, Nat.mod_add_div rest 106964, Nat.mod_add_div tailNat (155 ^ N_NODES)]
    exact BitVec.eq_of_toNat_eq (by simp [tailNat])
  unfold encodeSig
  dsimp only
  rw [hchainLo, hmerkleLo, hcMid, hmMid, hallMid]
  have hs0 : (decodeSig raw).salt = salt := by rw [hdec]; rfl
  have hc0' : ((decodeSig raw).ht ⟨0, by decide⟩).ctr = ctr0 := by rw [hdec]; rfl
  have hc1' : ((decodeSig raw).ht ⟨1, by decide⟩).ctr = ctr1 := by rw [hdec]; rfl
  have hc2' : ((decodeSig raw).ht ⟨2, by decide⟩).ctr = ctr2 := by rw [hdec]; rfl
  have hc3' : ((decodeSig raw).ht ⟨3, by decide⟩).ctr = ctr3 := by rw [hdec]; rfl
  rw [hs0, hc0', hc1', hc2', hc3', hc0Lo, hc1Lo, hc2Lo, hc3Lo, hmidHiRe, htopRe, hHi, hsymPack, htailRe,
    hmidLoRe]
  dsimp only [tail, midLo, merkleLo, chainLo]
  rw [append_extract_cat 20824 472 1512 raw,
      append_extract_cat 16200 4624 (1512 + 472) raw,
      append_extract_cat 0 16200 (1512 + 472 + 4624) raw]
  exact extractLsb'_self raw

instance : WireCodec where
  encodeSig := encodeSig
  decodeSig := decodeSig
  decode_cleared := decode_cleared
  decode_ctr := decode_ctr
  decode_gc := decode_gc
  decode_valid := decode_valid
  decode_encode := decode_encode
  encode_decode := encode_decode

end ShrincsGolfCandidate.F5_2871.Wire

#print axioms ShrincsGolfCandidate.F5_2871.Wire.decode_encode
#print axioms ShrincsGolfCandidate.F5_2871.Wire.encode_decode
