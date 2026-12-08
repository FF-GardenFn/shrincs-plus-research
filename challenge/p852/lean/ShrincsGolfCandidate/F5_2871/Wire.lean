import ShrincsGolfCandidate.F5_2871.Spec

/-!
# F5_2871 Exact 2,852-Byte Canonical Wire Codec (`WireCodec` instance, GL-RETUNE node layout, dense labels)

Derived from submission 23aece34's file of the same name (Apache 2.0). Changed for the dense layer labels: the
four carried slots `5, 15, 25, 34` omit their low `htP = 15` bits each (were `13, 13, 12, 11`) and still send the 96
bits just above; their middle widths become `14` each (were `16, 16, 17, 18`), so the Merkle middle is `550` bits (was
`561`), all middle bits `1,360` (was `1,371`), `1,352` of them in region 2 (was `1,368`) and `8` in the tail (was
`3`); the top field is `225` bits (was `220`) and the tail starts at byte `2772` (was `2774`). The gate-carried slot
41 (`GC_BITS = 16`) is unchanged. `mkCarriedNodeM_parts` and `carryTarget_mkCarriedNodeM` use `htP_le_16` (was
`htP_le_14`). Every public name and every statement shape is kept.

Bit-exact canonical 2,852-byte wire layout:
- Region 0 (`chainLo`, bytes `0..2024`, `16,200` bits): `135 × 120b` low bits of `NodeC`
  (`bgs0, bgsHi, bgs5, bgsLo, bgsL, ht[0..3].wots, uPath0`)
- Region 1 (`merkleLo`, bytes `2025..2602`, `4,624` bits): `37 × 112b` uncarried `NodeM`
  interleaved with `4 × 96b` carried `auth[l][0]` (`v125 >>> P[l]`, low `P[l] = 15` bits omitted) and the
  gate-carried `auth[3][7]` (slot 41, `v125 >>> 16`, `96b`; its low 16 bits ride in the `H_MSG` gate)
- Region 2 (`midLo`, bytes `2603..2771`, `1,352` bits): low `1,352` bits of `allMid` (`1,360` bits)
- Region 3 (`tail640`, bytes `2772..2851`, `640` bits): `pack5Nat 178 quints + 5^178 * topBits`
  where quint `177` is `ctr2 / 2^20 : Fin 5` (`ctr2 < 5 * 2^20`), and
  `topBits : BitVec 225 = ctr3 (22b) ++ ctr2Lo (20b) ++ ctr1 (23b) ++ ctr0 (23b) ++ salt (129b) ++ remMid (8b)`
  (low first: `remMid` at `0`, `salt` at `8`, `ctr0` at `137`, `ctr1` at `160`, `ctr2Lo` at `183`, `ctr3` at `203`);
  a tail `≥ 5^178 * 2^225` (`TAIL_LIMIT`) decodes with `validTail = false`.

Merkle middle offsets (`mMid`, 550 bits): uncarried `0..64`, slot 5 at `65` (14b), `79..195`, slot 15 at `196`
(14b), `210..326`, slot 25 at `327` (14b), `341..444`, slot 34 at `445` (14b), `459..536`, slot 41 at `537` (13b).

Proves `decode_cleared`, `decode_ctr`, `decode_gc`, `decode_encode`, and `encode_decode` (canonical bijection)
and installs the global `WireCodec` instance for `F5_2871`.
-/
namespace ShrincsGolfCandidate.F5_2871.Wire

open ShrincsGolf BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec

set_option maxRecDepth 8192
set_option exponentiation.threshold 1000

/-! ### Base-5 Packing (`Fin N_NODES → Fin 5`) -/

def pack5Nat (k : Nat) (f : Fin k → Fin 5) : Nat :=
  ∑ i : Fin k, (f i).val * 5 ^ i.val

theorem pack5Nat_lt (k : Nat) (f : Fin k → Fin 5) : pack5Nat k f < 5 ^ k := by
  induction k with
  | zero => simp [pack5Nat]
  | succ k ih =>
    unfold pack5Nat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc)
    unfold pack5Nat at h1; dsimp only at h1
    have h2 : (f (Fin.last k)).val + 1 ≤ 5 := (f (Fin.last k)).isLt
    have h3 : ((f (Fin.last k)).val + 1) * 5 ^ k ≤ 5 * 5 ^ k := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at h3
    rw [pow_succ, mul_comm (5 ^ k) 5]
    omega

theorem unpack5_pack5Nat (k : Nat) (f : Fin k → Fin 5) (j : Fin k) :
    (pack5Nat k f / 5 ^ j.val) % 5 = (f j).val := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    unfold pack5Nat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have htail : (∑ i : Fin k, (f i.succ).val * 5 ^ (i.val + 1)) =
        5 * pack5Nat k (fun i => f i.succ) := by
      unfold pack5Nat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']; ring
    rw [htail]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (f 0).isLt
    · intro j'
      simp only [Fin.val_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
      exact ih (fun i => f i.succ) j'

theorem pack5Nat_unpack5 (k : Nat) (x : Nat) (hx : x < 5 ^ k) :
    pack5Nat k (fun i => ⟨(x / 5 ^ i.val) % 5, Nat.mod_lt _ (by decide)⟩) = x := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hx; simp [pack5Nat]; omega
  | succ k ih =>
    unfold pack5Nat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv : x / 5 < 5 ^ k := by
      rw [pow_succ, mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    have htail : (∑ i : Fin k, ((x / 5 ^ (i.val + 1)) % 5) * 5 ^ (i.val + 1)) =
        5 * pack5Nat k (fun i => ⟨((x / 5) / 5 ^ i.val) % 5, Nat.mod_lt _ (by decide)⟩) := by
      unfold pack5Nat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [htail, ih (x / 5) hdiv, add_comm, Nat.div_add_mod]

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

/-- Low 96 bits of `v125 >>> P` for a carried `auth[l][0]` (`P ≤ 14`). -/
def carriedLo96 (P : Nat) (n : NodeM) : BitVec 96 :=
  (nodeM125 n).extractLsb' P 96

/-- Upper `29 - P` bits of `v125 >>> P` for a carried `auth[l][0]`. -/
def carriedMid (P : Nat) (n : NodeM) : BitVec (29 - P) :=
  (nodeM125 n).extractLsb' (P + 96) (29 - P)

/-- Reconstruct a canonically cleared carried `NodeM` from `(lo96, mid_{29-P}, q)` by shifting left by `P`. -/
def mkCarriedNodeM (P : Nat) (lo96 : BitVec 96) (mid : BitVec (29 - P)) (q : Fin 5) : NodeM :=
  let v125 : BitVec 125 := BitVec.ofNat 125 (((mid ++ lo96).toNat) * 2 ^ P)
  (v125.extractLsb' 0 64, v125.extractLsb' 64 61, q)

theorem nodeM125_mkCarriedNodeM (P : Nat) (_hP : P ≤ 16) (lo96 : BitVec 96)
    (mid : BitVec (29 - P)) (q : Fin 5) :
    nodeM125 (mkCarriedNodeM P lo96 mid q) = BitVec.ofNat 125 ((mid ++ lo96).toNat * 2 ^ P) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeM125, mkCarriedNodeM, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 64 < 61 by omega,
      decide_true, Bool.true_and, show 64 + (i - 64) = i by omega]

theorem carryTarget_mkCarriedNodeM (l : Fin 4) (lo96 : BitVec 96)
    (mid : BitVec (29 - htP l)) (q : Fin 5) :
    carryTarget l (mkCarriedNodeM (htP l) lo96 mid q) = 0 := by
  have hP := htP_le_16 l
  have hlt : (mid ++ lo96).toNat * 2 ^ htP l < 2 ^ 125 := by
    have hm : (mid ++ lo96).toNat < 2 ^ (29 - htP l + 96) := (mid ++ lo96).isLt
    have heq : 29 - htP l + 96 + htP l = 125 := by omega
    calc (mid ++ lo96).toNat * 2 ^ htP l
        < 2 ^ (29 - htP l + 96) * 2 ^ htP l := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 125 := by rw [← pow_add, heq]
  unfold carryTarget mkCarriedNodeM
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdvd : 2 ^ htP l ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact Nat.mul_mod_left _ _

theorem carriedLo96_mkCarriedNodeM (P : Nat) (hP : P ≤ 16) (lo96 : BitVec 96)
    (mid : BitVec (29 - P)) (q : Fin 5) :
    carriedLo96 P (mkCarriedNodeM P lo96 mid q) = lo96 := by
  unfold carriedLo96
  rw [nodeM125_mkCarriedNodeM P hP]
  have hlt : (mid ++ lo96).toNat * 2 ^ P < 2 ^ 125 := by
    have hm : (mid ++ lo96).toNat < 2 ^ (29 - P + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ P
        < 2 ^ (29 - P + 96) * 2 ^ P := Nat.mul_lt_mul_of_pos_right hm (by positivity)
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
    (mid : BitVec (29 - P)) (q : Fin 5) :
    carriedMid P (mkCarriedNodeM P lo96 mid q) = mid := by
  unfold carriedMid
  rw [nodeM125_mkCarriedNodeM P hP]
  have hlt : (mid ++ lo96).toNat * 2 ^ P < 2 ^ 125 := by
    have hm : (mid ++ lo96).toNat < 2 ^ (29 - P + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ P
        < 2 ^ (29 - P + 96) * 2 ^ P := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 125 := by rw [← pow_add]; congr 1; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ P)]
  have hm : (mid ++ lo96).extractLsb' 96 (29 - P) = mid := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (96 + i < 96) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have := congrArg BitVec.toNat hm
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] using this

theorem mkCarriedNodeM_parts_P (P : Nat) (hP : P ≤ 16) (n : NodeM) (hcl : n.1.toNat % 2 ^ P = 0) :
    mkCarriedNodeM P (carriedLo96 P n) (carriedMid P n) n.2.2 = n := by
  have h125 : (carriedMid (P) n ++ carriedLo96 (P) n).toNat * 2 ^ P =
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
    have happ : (carriedMid (P) n ++ carriedLo96 (P) n).toNat =
        (nodeM125 n).toNat / 2 ^ P := by
      have hbv : (carriedMid (P) n ++ carriedLo96 (P) n) =
          (nodeM125 n).extractLsb' (P) (29 - P + 96) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [carriedMid, carriedLo96, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
          hi, decide_true, Bool.true_and]
        by_cases h96 : i < 96
        · simp only [h96, ↓reduceIte, decide_true, Bool.true_and]
        · simp only [h96, ↓reduceIte, show i - 96 < 29 - P by omega, decide_true, Bool.true_and]
          congr 1; omega
      have hto := congrArg BitVec.toNat hbv
      rw [hto, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have hlt : (nodeM125 n).toNat / 2 ^ P < 2 ^ (29 - P + 96) := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show P + (29 - P + 96) = 125 by omega]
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

theorem mkCarriedNodeM_parts (l : Fin 4) (n : NodeM) (hcl : carryTarget l n = 0) :
    mkCarriedNodeM (htP l) (carriedLo96 (htP l) n) (carriedMid (htP l) n) n.2.2 = n :=
  mkCarriedNodeM_parts_P (htP l) (by have := htP_le_16 l; omega) n hcl

/-- The gate-carried slot (`P = 16`): reconstruction of a cleared `auth[3][7]`. -/
theorem mkCarriedNodeM_parts_gc (n : NodeM) (hcl : gcTarget n = 0) :
    mkCarriedNodeM GC_BITS (carriedLo96 GC_BITS n) (carriedMid GC_BITS n) n.2.2 = n :=
  mkCarriedNodeM_parts_P GC_BITS (by decide) n hcl

theorem gcTarget_mkCarriedNodeM (lo96 : BitVec 96) (mid : BitVec (29 - GC_BITS)) (q : Fin 5) :
    gcTarget (mkCarriedNodeM GC_BITS lo96 mid q) = 0 := by
  have hlt : (mid ++ lo96).toNat * 2 ^ GC_BITS < 2 ^ 125 := by
    have hm : (mid ++ lo96).toNat < 2 ^ (29 - GC_BITS + 96) := (mid ++ lo96).isLt
    calc (mid ++ lo96).toNat * 2 ^ GC_BITS
        < 2 ^ (29 - GC_BITS + 96) * 2 ^ GC_BITS := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ 125 := by rw [← pow_add]; unfold GC_BITS; norm_num
  unfold gcTarget mkCarriedNodeM
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdvd : 2 ^ GC_BITS ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by decide)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact Nat.mul_mod_left _ _

/-! ### Flat Node Indexing (`135` Chain + `42` Merkle + 178th L2-Counter Quint) -/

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

def sigQuint (s : Sig) (k : Fin N_QUINTS) : Fin 5 :=
  if h : k.val < N_CHAIN then (sigChainNode s ⟨k.val, h⟩).2.2
  else if h2 : k.val < N_NODES then
    (sigMerkleNode s ⟨k.val - N_CHAIN, by unfold N_NODES N_CHAIN N_MERKLE at *; omega⟩).2.2
  else ⟨((s.ht ⟨2, by decide⟩).ctr.toNat / 2 ^ 20) % 5, Nat.mod_lt _ (by decide)⟩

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

/-! ### Exact 2,852-Byte Wire Encoder & Decoder (10 Fixed-Width Merkle Regions) -/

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

def encodeMerkleMid (getM : Fin N_MERKLE → NodeM) : BitVec 550 :=
  let mmU  : BitVec 65  := packChunks 13 5 (fun k => merkleMid13 (getM ⟨k.val, by unfold N_MERKLE; omega⟩))
  let mm0c : BitVec 14  := carriedMid 15 (getM ⟨5, by decide⟩)
  let mm0u : BitVec 117 := packChunks 13 9 (fun k => merkleMid13 (getM ⟨6 + k.val, by unfold N_MERKLE; omega⟩))
  let mm1c : BitVec 14  := carriedMid 15 (getM ⟨15, by decide⟩)
  let mm1u : BitVec 117 := packChunks 13 9 (fun k => merkleMid13 (getM ⟨16 + k.val, by unfold N_MERKLE; omega⟩))
  let mm2c : BitVec 14  := carriedMid 15 (getM ⟨25, by decide⟩)
  let mm2u : BitVec 104 := packChunks 13 8 (fun k => merkleMid13 (getM ⟨26 + k.val, by unfold N_MERKLE; omega⟩))
  let mm3c : BitVec 14  := carriedMid 15 (getM ⟨34, by decide⟩)
  let mm3u : BitVec 78  := packChunks 13 6 (fun k => merkleMid13 (getM ⟨35 + k.val, by unfold N_MERKLE; omega⟩))
  let mm4c : BitVec 13  := carriedMid GC_BITS (getM ⟨41, by decide⟩)
  ((((((((mm4c ++ mm3u) ++ mm3c) ++ mm2u) ++ mm2c) ++ mm1u) ++ mm1c) ++ mm0u) ++ mm0c) ++ mmU

def decodeMerkleNode (merkleLo : BitVec 4624) (mMid : BitVec 550) (q : Fin N_MERKLE → Fin 5)
    (j : Fin N_MERKLE) : NodeM :=
  if _h0 : j.val < 5 then
    mkNodeM ((merkleLo.extractLsb' 0 560).extractLsb' (112 * j.val) 112)
            ((mMid.extractLsb' 0 65).extractLsb' (13 * j.val) 13) (q j)
  else if _h1 : j.val = 5 then
    mkCarriedNodeM 15 (merkleLo.extractLsb' 560 96) (mMid.extractLsb' 65 14) (q j)
  else if _h2 : j.val < 15 then
    mkNodeM ((merkleLo.extractLsb' 656 1008).extractLsb' (112 * (j.val - 6)) 112)
            ((mMid.extractLsb' 79 117).extractLsb' (13 * (j.val - 6)) 13) (q j)
  else if _h3 : j.val = 15 then
    mkCarriedNodeM 15 (merkleLo.extractLsb' 1664 96) (mMid.extractLsb' 196 14) (q j)
  else if _h4 : j.val < 25 then
    mkNodeM ((merkleLo.extractLsb' 1760 1008).extractLsb' (112 * (j.val - 16)) 112)
            ((mMid.extractLsb' 210 117).extractLsb' (13 * (j.val - 16)) 13) (q j)
  else if _h5 : j.val = 25 then
    mkCarriedNodeM 15 (merkleLo.extractLsb' 2768 96) (mMid.extractLsb' 327 14) (q j)
  else if _h6 : j.val < 34 then
    mkNodeM ((merkleLo.extractLsb' 2864 896).extractLsb' (112 * (j.val - 26)) 112)
            ((mMid.extractLsb' 341 104).extractLsb' (13 * (j.val - 26)) 13) (q j)
  else if _h7 : j.val = 34 then
    mkCarriedNodeM 15 (merkleLo.extractLsb' 3760 96) (mMid.extractLsb' 445 14) (q j)
  else if _h8 : j.val < 41 then
    mkNodeM ((merkleLo.extractLsb' 3856 672).extractLsb' (112 * (j.val - 35)) 112)
            ((mMid.extractLsb' 459 78).extractLsb' (13 * (j.val - 35)) 13) (q j)
  else
    mkCarriedNodeM GC_BITS (merkleLo.extractLsb' 4528 96) (mMid.extractLsb' 537 13) (q j)

def encodeSig (s : Sig) : Bytes SIG_BYTES :=
  let chainLo : BitVec 16200 := packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode s i))
  let merkleLo : BitVec 4624 := encodeMerkleLo (sigMerkleNode s)
  let allMid : BitVec 1360 :=
    encodeMerkleMid (sigMerkleNode s) ++ packChunks 6 N_CHAIN (fun i => chainMid6 (sigChainNode s i))
  let midLo : BitVec 1352 := allMid.extractLsb' 0 1352
  let remMid : BitVec 8 := allMid.extractLsb' 1352 8
  let c0 : BitVec 23 := (s.ht ⟨0, by decide⟩).ctr
  let c1 : BitVec 23 := (s.ht ⟨1, by decide⟩).ctr
  let c2Lo : BitVec 20 := (s.ht ⟨2, by decide⟩).ctr.extractLsb' 0 20
  let c3 : BitVec 22 := (s.ht ⟨3, by decide⟩).ctr
  let topBits : BitVec TOP_BITS := ((((c3 ++ c2Lo) ++ c1) ++ c0) ++ s.salt) ++ remMid
  let tail640 : BitVec 640 := BitVec.ofNat 640 (pack5Nat N_QUINTS (sigQuint s) + 5 ^ N_QUINTS * topBits.toNat)
  ((tail640 ++ midLo) ++ merkleLo) ++ chainLo

private def decodeSigParts (chainLo : BitVec 16200) (merkleLo : BitVec 4624)
    (midLo : BitVec 1352) (tail640 : BitVec 640) : Sig :=
  let tailNat : Nat := tail640.toNat
  let valid : Bool := decide (tailNat < TAIL_LIMIT)
  let qNat : Nat := tailNat % 5 ^ N_QUINTS
  let topNat : Nat := tailNat / 5 ^ N_QUINTS
  let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS topNat
  let remMid : BitVec 8 := topBits.extractLsb' 0 8
  let salt : Salt := topBits.extractLsb' 8 129
  let ctr0 : BitVec 23 := topBits.extractLsb' 137 23
  let ctr1 : BitVec 23 := topBits.extractLsb' 160 23
  let ctr2Lo : BitVec 20 := topBits.extractLsb' 183 20
  let ctr2Hi : Nat := (qNat / 5 ^ N_NODES) % 5
  let ctr2 : BitVec 23 := BitVec.ofNat 23 (ctr2Lo.toNat + 2 ^ 20 * ctr2Hi)
  let ctr3 : BitVec 22 := topBits.extractLsb' 203 22
  let allMid : BitVec 1360 := remMid ++ midLo
  let cMid : BitVec 810 := allMid.extractLsb' 0 810
  let mMid : BitVec 550 := allMid.extractLsb' 810 550
  let getC (i : Fin N_CHAIN) : NodeC :=
    mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
            (cMid.extractLsb' (6 * i.val) 6)
            ⟨(qNat / 5 ^ i.val) % 5, Nat.mod_lt _ (by decide)⟩
  let getM : Fin N_MERKLE → NodeM :=
    decodeMerkleNode merkleLo mMid (fun j => ⟨(qNat / 5 ^ (N_CHAIN + j.val)) % 5, Nat.mod_lt _ (by decide)⟩)
  sigFromNodes getC getM salt ctr0 ctr1 ctr2 ctr3 valid

def decodeSig (raw : Bytes SIG_BYTES) : Sig :=
  decodeSigParts (raw.extractLsb' 0 16200) (raw.extractLsb' 16200 4624)
    (raw.extractLsb' 20824 1352) (raw.extractLsb' 22176 640)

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

/-! ### Merkle Region Round-Trip Lemmas -/

private theorem decodeMerkleNode_encode (getM : Fin N_MERKLE → NodeM)
    (hc0 : carryTarget ⟨0, by decide⟩ (getM ⟨5, by decide⟩) = 0)
    (hc1 : carryTarget ⟨1, by decide⟩ (getM ⟨15, by decide⟩) = 0)
    (hc2 : carryTarget ⟨2, by decide⟩ (getM ⟨25, by decide⟩) = 0)
    (hc3 : carryTarget ⟨3, by decide⟩ (getM ⟨34, by decide⟩) = 0)
    (hc4 : gcTarget (getM ⟨41, by decide⟩) = 0)
    (j : Fin N_MERKLE) :
    decodeMerkleNode (encodeMerkleLo getM) (encodeMerkleMid getM) (fun k => (getM k).2.2) j = getM j := by
  unfold decodeMerkleNode encodeMerkleLo encodeMerkleMid
  dsimp only
  by_cases h0 : j.val < 5
  · rw [dif_pos h0, extract_append_lo, extract_append_lo]
    rw [extractChunk_packChunks (w := 112) (k := 5) _ ⟨j.val, h0⟩,
        extractChunk_packChunks (w := 13) (k := 5) _ ⟨j.val, h0⟩, mkNodeM_parts]
  · rw [dif_neg h0]
    by_cases h1 : j.val = 5
    · rw [dif_pos h1, extract_append_shift _ _ (by decide), extract_append_lo,
          extract_append_shift _ _ (by decide), extract_append_lo]
      have hj : j = ⟨5, by decide⟩ := Fin.ext h1
      subst hj; exact mkCarriedNodeM_parts ⟨0, by decide⟩ _ hc0
    · rw [dif_neg h1]
      by_cases h2 : j.val < 15
      · rw [dif_pos h2]
        rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
        rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
        rw [extractChunk_packChunks (w := 112) (k := 9) _ ⟨j.val - 6, by omega⟩,
            extractChunk_packChunks (w := 13) (k := 9) _ ⟨j.val - 6, by omega⟩]
        have hj : (⟨6 + (j.val - 6), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
        rw [hj, mkNodeM_parts]
      · rw [dif_neg h2]
        by_cases h3 : j.val = 15
        · rw [dif_pos h3]
          rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
              extract_append_shift _ _ (by decide), extract_append_lo]
          rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
              extract_append_shift _ _ (by decide), extract_append_lo]
          have hj : j = ⟨15, by decide⟩ := Fin.ext h3
          subst hj; exact mkCarriedNodeM_parts ⟨1, by decide⟩ _ hc1
        · rw [dif_neg h3]
          by_cases h4 : j.val < 25
          · rw [dif_pos h4]
            rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
            rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
            rw [extractChunk_packChunks (w := 112) (k := 9) _ ⟨j.val - 16, by omega⟩,
                extractChunk_packChunks (w := 13) (k := 9) _ ⟨j.val - 16, by omega⟩]
            have hj : (⟨16 + (j.val - 16), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
            rw [hj, mkNodeM_parts]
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
              subst hj; exact mkCarriedNodeM_parts ⟨2, by decide⟩ _ hc2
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
                    extractChunk_packChunks (w := 13) (k := 8) _ ⟨j.val - 26, by omega⟩]
                have hj : (⟨26 + (j.val - 26), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
                rw [hj, mkNodeM_parts]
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
                  subst hj; exact mkCarriedNodeM_parts ⟨3, by decide⟩ _ hc3
                · rw [dif_neg h7]
                  by_cases h8 : j.val < 41
                  · rw [dif_pos h8]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_lo]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_lo]
                    have hlt6 : j.val - 35 < 6 := by omega
                    rw [extractChunk_packChunks (w := 112) (k := 6) _ ⟨j.val - 35, hlt6⟩,
                        extractChunk_packChunks (w := 13) (k := 6) _ ⟨j.val - 35, hlt6⟩]
                    have hj : (⟨35 + (j.val - 35), by omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
                    rw [hj, mkNodeM_parts]
                  · rw [dif_neg h8]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_hi]
                    rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
                        extract_append_hi]
                    have hj : j = ⟨41, by decide⟩ :=
                      Fin.ext (by show j.val = 41; have := j.isLt; unfold N_MERKLE at this; omega)
                    subst hj; exact mkCarriedNodeM_parts_gc _ hc4

private theorem encodeMerkleLo_decode (merkleLo : BitVec 4624) (mMid : BitVec 550) (q : Fin N_MERKLE → Fin 5) :
    encodeMerkleLo (decodeMerkleNode merkleLo mMid q) = merkleLo := by
  unfold encodeMerkleLo
  have hU : packChunks 112 5 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 0 560 := by
    have hf : (fun k : Fin 5 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 5 => (merkleLo.extractLsb' 0 560).extractLsb' (112 * k.val) 112) := by
      funext k; simp only [decodeMerkleNode, k.isLt, ↓reduceDIte, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h0c : carriedLo96 15 (decodeMerkleNode merkleLo mMid q ⟨5, by decide⟩) =
      merkleLo.extractLsb' 560 96 := by
    simp only [decodeMerkleNode, show ¬ (5 < 5) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM 15 (by decide) _ _ _
  have h0u : packChunks 112 9 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 656 1008 := by
    have hf : (fun k : Fin 9 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (merkleLo.extractLsb' 656 1008).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (6 + k.val < 5) by omega, show 6 + k.val ≠ 5 by omega,
        show 6 + k.val < 15 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h1c : carriedLo96 15 (decodeMerkleNode merkleLo mMid q ⟨15, by decide⟩) =
      merkleLo.extractLsb' 1664 96 := by
    simp only [decodeMerkleNode, show ¬ (15 < 5) by decide, show (15 : Nat) ≠ 5 by decide,
      show ¬ (15 < 15) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM 15 (by decide) _ _ _
  have h1u : packChunks 112 9 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 1760 1008 := by
    have hf : (fun k : Fin 9 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (merkleLo.extractLsb' 1760 1008).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (16 + k.val < 5) by omega, show 16 + k.val ≠ 5 by omega,
        show ¬ (16 + k.val < 15) by omega, show 16 + k.val ≠ 15 by omega,
        show 16 + k.val < 25 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h2c : carriedLo96 15 (decodeMerkleNode merkleLo mMid q ⟨25, by decide⟩) =
      merkleLo.extractLsb' 2768 96 := by
    simp only [decodeMerkleNode, show ¬ (25 < 5) by decide, show (25 : Nat) ≠ 5 by decide,
      show ¬ (25 < 15) by decide, show (25 : Nat) ≠ 15 by decide, show ¬ (25 < 25) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM 15 (by decide) _ _ _
  have h2u : packChunks 112 8 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 2864 896 := by
    have hf : (fun k : Fin 8 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 8 => (merkleLo.extractLsb' 2864 896).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (26 + k.val < 5) by omega, show 26 + k.val ≠ 5 by omega,
        show ¬ (26 + k.val < 15) by omega, show 26 + k.val ≠ 15 by omega,
        show ¬ (26 + k.val < 25) by omega, show 26 + k.val ≠ 25 by omega,
        show 26 + k.val < 34 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3c : carriedLo96 15 (decodeMerkleNode merkleLo mMid q ⟨34, by decide⟩) =
      merkleLo.extractLsb' 3760 96 := by
    simp only [decodeMerkleNode, show ¬ (34 < 5) by decide, show (34 : Nat) ≠ 5 by decide,
      show ¬ (34 < 15) by decide, show (34 : Nat) ≠ 15 by decide, show ¬ (34 < 25) by decide,
      show (34 : Nat) ≠ 25 by decide, show ¬ (34 < 34) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM 15 (by decide) _ _ _
  have h3u : packChunks 112 6 (fun k => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
      merkleLo.extractLsb' 3856 672 := by
    have hf : (fun k : Fin 6 => merkleLo112 (decodeMerkleNode merkleLo mMid q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 6 => (merkleLo.extractLsb' 3856 672).extractLsb' (112 * k.val) 112) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (35 + k.val < 5) by omega, show 35 + k.val ≠ 5 by omega,
        show ¬ (35 + k.val < 15) by omega, show 35 + k.val ≠ 15 by omega,
        show ¬ (35 + k.val < 25) by omega, show 35 + k.val ≠ 25 by omega,
        show ¬ (35 + k.val < 34) by omega, show 35 + k.val ≠ 34 by omega,
        show 35 + k.val < 41 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, merkleLo112_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h4c : carriedLo96 GC_BITS (decodeMerkleNode merkleLo mMid q ⟨41, by decide⟩) =
      merkleLo.extractLsb' 4528 96 := by
    simp only [decodeMerkleNode, show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide,
      show ¬ (41 < 15) by decide, show (41 : Nat) ≠ 15 by decide, show ¬ (41 < 25) by decide,
      show (41 : Nat) ≠ 25 by decide, show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide,
      show ¬ (41 < 41) by decide, ↓reduceDIte]
    exact carriedLo96_mkCarriedNodeM GC_BITS (by decide) _ _ _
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

private theorem encodeMerkleMid_decode (merkleLo : BitVec 4624) (mMid : BitVec 550) (q : Fin N_MERKLE → Fin 5) :
    encodeMerkleMid (decodeMerkleNode merkleLo mMid q) = mMid := by
  unfold encodeMerkleMid
  have hU : packChunks 13 5 (fun k => merkleMid13 (decodeMerkleNode merkleLo mMid q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 0 65 := by
    have hf : (fun k : Fin 5 => merkleMid13 (decodeMerkleNode merkleLo mMid q ⟨k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 5 => (mMid.extractLsb' 0 65).extractLsb' (13 * k.val) 13) := by
      funext k; simp only [decodeMerkleNode, k.isLt, ↓reduceDIte, merkleMid13_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h0c : carriedMid 15 (decodeMerkleNode merkleLo mMid q ⟨5, by decide⟩) =
      mMid.extractLsb' 65 14 := by
    simp only [decodeMerkleNode, show ¬ (5 < 5) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM 15 (by decide) _ _ _
  have h0u : packChunks 13 9 (fun k => merkleMid13 (decodeMerkleNode merkleLo mMid q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 79 117 := by
    have hf : (fun k : Fin 9 => merkleMid13 (decodeMerkleNode merkleLo mMid q ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (mMid.extractLsb' 79 117).extractLsb' (13 * k.val) 13) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (6 + k.val < 5) by omega, show 6 + k.val ≠ 5 by omega,
        show 6 + k.val < 15 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid13_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h1c : carriedMid 15 (decodeMerkleNode merkleLo mMid q ⟨15, by decide⟩) =
      mMid.extractLsb' 196 14 := by
    simp only [decodeMerkleNode, show ¬ (15 < 5) by decide, show (15 : Nat) ≠ 5 by decide,
      show ¬ (15 < 15) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM 15 (by decide) _ _ _
  have h1u : packChunks 13 9 (fun k => merkleMid13 (decodeMerkleNode merkleLo mMid q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 210 117 := by
    have hf : (fun k : Fin 9 => merkleMid13 (decodeMerkleNode merkleLo mMid q ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 9 => (mMid.extractLsb' 210 117).extractLsb' (13 * k.val) 13) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (16 + k.val < 5) by omega, show 16 + k.val ≠ 5 by omega,
        show ¬ (16 + k.val < 15) by omega, show 16 + k.val ≠ 15 by omega,
        show 16 + k.val < 25 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid13_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h2c : carriedMid 15 (decodeMerkleNode merkleLo mMid q ⟨25, by decide⟩) =
      mMid.extractLsb' 327 14 := by
    simp only [decodeMerkleNode, show ¬ (25 < 5) by decide, show (25 : Nat) ≠ 5 by decide,
      show ¬ (25 < 15) by decide, show (25 : Nat) ≠ 15 by decide, show ¬ (25 < 25) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM 15 (by decide) _ _ _
  have h2u : packChunks 13 8 (fun k => merkleMid13 (decodeMerkleNode merkleLo mMid q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 341 104 := by
    have hf : (fun k : Fin 8 => merkleMid13 (decodeMerkleNode merkleLo mMid q ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 8 => (mMid.extractLsb' 341 104).extractLsb' (13 * k.val) 13) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (26 + k.val < 5) by omega, show 26 + k.val ≠ 5 by omega,
        show ¬ (26 + k.val < 15) by omega, show 26 + k.val ≠ 15 by omega,
        show ¬ (26 + k.val < 25) by omega, show 26 + k.val ≠ 25 by omega,
        show 26 + k.val < 34 by omega, ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid13_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h3c : carriedMid 15 (decodeMerkleNode merkleLo mMid q ⟨34, by decide⟩) =
      mMid.extractLsb' 445 14 := by
    simp only [decodeMerkleNode, show ¬ (34 < 5) by decide, show (34 : Nat) ≠ 5 by decide,
      show ¬ (34 < 15) by decide, show (34 : Nat) ≠ 15 by decide, show ¬ (34 < 25) by decide,
      show (34 : Nat) ≠ 25 by decide, show ¬ (34 < 34) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM 15 (by decide) _ _ _
  have h3u : packChunks 13 6 (fun k => merkleMid13 (decodeMerkleNode merkleLo mMid q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
      mMid.extractLsb' 459 78 := by
    have hf : (fun k : Fin 6 => merkleMid13 (decodeMerkleNode merkleLo mMid q ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) =
        (fun k : Fin 6 => (mMid.extractLsb' 459 78).extractLsb' (13 * k.val) 13) := by
      funext k; have hk := k.isLt
      simp only [decodeMerkleNode, show ¬ (35 + k.val < 5) by omega, show 35 + k.val ≠ 5 by omega,
        show ¬ (35 + k.val < 15) by omega, show 35 + k.val ≠ 15 by omega,
        show ¬ (35 + k.val < 25) by omega, show 35 + k.val ≠ 25 by omega,
        show ¬ (35 + k.val < 34) by omega, show 35 + k.val ≠ 34 by omega,
        show 35 + k.val < 41 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, merkleMid13_mkNodeM]
    rw [hf]; exact packChunks_extractChunk (by decide) _
  have h4c : carriedMid GC_BITS (decodeMerkleNode merkleLo mMid q ⟨41, by decide⟩) =
      mMid.extractLsb' 537 13 := by
    simp only [decodeMerkleNode, show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide,
      show ¬ (41 < 15) by decide, show (41 : Nat) ≠ 15 by decide, show ¬ (41 < 25) by decide,
      show (41 : Nat) ≠ 25 by decide, show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide,
      show ¬ (41 < 41) by decide, ↓reduceDIte]
    exact carriedMid_mkCarriedNodeM GC_BITS (by decide) _ _ _
  dsimp only
  rw [hU, h0c, h0u, h1c, h1u, h2c, h2u, h3c, h3u, h4c]
  rw [append_extract_cat 459 78 13 mMid,
      append_extract_cat 445 14 (13 + 78) mMid,
      append_extract_cat 341 104 (13 + 78 + 14) mMid,
      append_extract_cat 327 14 (13 + 78 + 14 + 104) mMid,
      append_extract_cat 210 117 (13 + 78 + 14 + 104 + 14) mMid,
      append_extract_cat 196 14 (13 + 78 + 14 + 104 + 14 + 117) mMid,
      append_extract_cat 79 117 (13 + 78 + 14 + 104 + 14 + 117 + 14) mMid,
      append_extract_cat 65 14 (13 + 78 + 14 + 104 + 14 + 117 + 14 + 117) mMid,
      append_extract_cat 0 65 (13 + 78 + 14 + 104 + 14 + 117 + 14 + 117 + 14) mMid]
  exact extractLsb'_self mMid

private theorem decodeMerkleNode_quint (merkleLo : BitVec 4624) (mMid : BitVec 550)
    (q : Fin N_MERKLE → Fin 5) (j : Fin N_MERKLE) :
    (decodeMerkleNode merkleLo mMid q j).2.2 = q j := by
  unfold decodeMerkleNode
  repeat' (split_ifs <;> try rfl)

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

theorem decode_gc (raw : Bytes SIG_BYTES) : GcCleared (decodeSig raw) := by
  unfold GcCleared decodeSig decodeSigParts sigFromNodes gcIdx
  dsimp only
  simp only [decodeMerkleNode, show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide,
    show ¬ (41 < 15) by decide, show (41 : Nat) ≠ 15 by decide, show ¬ (41 < 25) by decide,
    show (41 : Nat) ≠ 25 by decide, show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide,
    show ¬ (41 < 41) by decide, ↓reduceDIte]
  exact gcTarget_mkCarriedNodeM _ _ _

theorem decode_ctr (raw : Bytes SIG_BYTES) : CtrInBounds (decodeSig raw) := by
  intro l
  unfold decodeSig decodeSigParts sigFromNodes
  fin_cases l
  · exact BitVec.isLt _
  · exact BitVec.isLt _
  · dsimp only
    change (BitVec.ofNat 23 (((BitVec.ofNat TOP_BITS _).extractLsb' 183 20).toNat +
      2 ^ 20 * (_ % 5))).toNat < 5 * 2 ^ 20
    have hlo : ((BitVec.ofNat TOP_BITS ((raw.extractLsb' 22176 640).toNat / 5 ^ N_QUINTS)).extractLsb' 183 20).toNat < 2 ^ 20 :=
      BitVec.isLt _
    have hhi : ((raw.extractLsb' 22176 640).toNat % 5 ^ N_QUINTS / 5 ^ N_NODES) % 5 < 5 :=
      Nat.mod_lt _ (by decide)
    have hsum : ((BitVec.ofNat TOP_BITS ((raw.extractLsb' 22176 640).toNat / 5 ^ N_QUINTS)).extractLsb' 183 20).toNat +
        2 ^ 20 * (((raw.extractLsb' 22176 640).toNat % 5 ^ N_QUINTS / 5 ^ N_NODES) % 5) < 5 * 2 ^ 20 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hsum (by decide))]
    exact hsum
  · exact BitVec.isLt _

private theorem decodeSigParts_of (chainLo : BitVec 16200) (merkleLo : BitVec 4624)
    (midLo : BitVec 1352) (tail640 : BitVec 640)
    (qNat : Nat) (topBits : BitVec TOP_BITS) (allMid : BitVec 1360)
    (hlt : tail640.toNat < TAIL_LIMIT)
    (hq : tail640.toNat % 5 ^ N_QUINTS = qNat)
    (htop : BitVec.ofNat TOP_BITS (tail640.toNat / 5 ^ N_QUINTS) = topBits)
    (hall : topBits.extractLsb' 0 8 ++ midLo = allMid) :
    decodeSigParts chainLo merkleLo midLo tail640 =
      sigFromNodes
        (fun i => mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
            ((allMid.extractLsb' 0 810).extractLsb' (6 * i.val) 6)
            ⟨(qNat / 5 ^ i.val) % 5, Nat.mod_lt _ (by decide)⟩)
        (decodeMerkleNode merkleLo (allMid.extractLsb' 810 550)
            (fun j => ⟨(qNat / 5 ^ (N_CHAIN + j.val)) % 5, Nat.mod_lt _ (by decide)⟩))
        (topBits.extractLsb' 8 129)
        (topBits.extractLsb' 137 23) (topBits.extractLsb' 160 23)
        (BitVec.ofNat 23 ((topBits.extractLsb' 183 20).toNat + 2 ^ 20 * ((qNat / 5 ^ N_NODES) % 5)))
        (topBits.extractLsb' 203 22) true := by
  unfold decodeSigParts; dsimp only
  simp only [decide_eq_true hlt, hq, htop, hall]

theorem decode_encode (s : Sig) (hv : s.validTail = true) (hcl : CarryCleared s)
    (hctr : CtrInBounds s) (hgc : GcCleared s) :
    decodeSig (encodeSig s) = s := by
  let chainLo : BitVec 16200 := packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode s i))
  let merkleLo : BitVec 4624 := encodeMerkleLo (sigMerkleNode s)
  let cMid : BitVec 810 := packChunks 6 N_CHAIN (fun i => chainMid6 (sigChainNode s i))
  let mMid : BitVec 550 := encodeMerkleMid (sigMerkleNode s)
  let allMid : BitVec 1360 := mMid ++ cMid
  let midLo : BitVec 1352 := allMid.extractLsb' 0 1352
  let remMid : BitVec 8 := allMid.extractLsb' 1352 8
  let c0 : BitVec 23 := (s.ht ⟨0, by decide⟩).ctr
  let c1 : BitVec 23 := (s.ht ⟨1, by decide⟩).ctr
  let c2 : BitVec 23 := (s.ht ⟨2, by decide⟩).ctr
  let c2Lo : BitVec 20 := c2.extractLsb' 0 20
  let c3 : BitVec 22 := (s.ht ⟨3, by decide⟩).ctr
  let topBits : BitVec TOP_BITS := ((((c3 ++ c2Lo) ++ c1) ++ c0) ++ s.salt) ++ remMid
  let tailNat := pack5Nat N_QUINTS (sigQuint s) + 5 ^ N_QUINTS * topBits.toNat
  have hqlt : pack5Nat N_QUINTS (sigQuint s) < 5 ^ N_QUINTS := pack5Nat_lt _ _
  have htail_lt : tailNat < TAIL_LIMIT := by
    have ht : topBits.toNat + 1 ≤ 2 ^ TOP_BITS := topBits.isLt
    have hmul : 5 ^ N_QUINTS * (topBits.toNat + 1) ≤ TAIL_LIMIT := Nat.mul_le_mul_left _ ht
    rw [Nat.mul_add, mul_one] at hmul; dsimp only [tailNat]; omega
  have htail640 : tailNat < 2 ^ 640 := lt_trans htail_lt tail_limit_lt
  have hraw : encodeSig s = ((BitVec.ofNat 640 tailNat ++ midLo) ++ merkleLo) ++ chainLo := rfl
  have hex_chain : (encodeSig s).extractLsb' 0 16200 = chainLo := by rw [hraw]; exact extract_append_lo _ _
  have hex_merkle : (encodeSig s).extractLsb' 16200 4624 = merkleLo := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_lo]
  have hex_mid : (encodeSig s).extractLsb' 20824 1352 = midLo := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
  have hex_tail : (encodeSig s).extractLsb' 22176 640 = BitVec.ofNat 640 tailNat := by
    rw [hraw, extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
  have htn : (BitVec.ofNat 640 tailNat).toNat = tailNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htail640]
  have hqmod : tailNat % 5 ^ N_QUINTS = pack5Nat N_QUINTS (sigQuint s) := by
    dsimp only [tailNat]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqlt]
  have htopdiv : tailNat / 5 ^ N_QUINTS = topBits.toNat := by
    dsimp only [tailNat]; rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hqlt, Nat.zero_add]
  have htop_bv : BitVec.ofNat TOP_BITS topBits.toNat = topBits := BitVec.eq_of_toNat_eq (by simp)
  have hrem : topBits.extractLsb' 0 8 = remMid := extract_append_lo _ _
  have hsalt : topBits.extractLsb' 8 129 = s.salt := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_lo]
  have hc0 : topBits.extractLsb' 137 23 = c0 := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
  have hc1 : topBits.extractLsb' 160 23 = c1 := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_lo]
  have hc2Lo : topBits.extractLsb' 183 20 = c2Lo := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_lo]
  have hc3 : topBits.extractLsb' 203 22 = c3 := by
    dsimp only [topBits]; rw [extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide),
      extract_append_shift _ _ (by decide), extract_append_shift _ _ (by decide), extract_append_hi]
  have hc2Re : BitVec.ofNat 23 (c2Lo.toNat + 2 ^ 20 * ((pack5Nat N_QUINTS (sigQuint s) / 5 ^ N_NODES) % 5)) = c2 := by
    have hq := unpack5_pack5Nat N_QUINTS (sigQuint s) ⟨N_NODES, by decide⟩
    dsimp only at hq
    rw [hq]
    have hqval : (sigQuint s ⟨N_NODES, by decide⟩).val = (c2.toNat / 2 ^ 20) % 5 := by
      simp [sigQuint, c2, N_NODES, N_CHAIN]; rfl
    rw [hqval]
    have hc2cap : c2.toNat < 5 * 2 ^ 20 := hctr ⟨2, by decide⟩
    have hdiv5 : c2.toNat / 2 ^ 20 < 5 := by omega
    rw [Nat.mod_eq_of_lt hdiv5]
    apply BitVec.eq_of_toNat_eq
    have hloNat : c2Lo.toNat = c2.toNat % 2 ^ 20 := by
      simp only [c2Lo, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    rw [hloNat, add_comm, Nat.div_add_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c2.isLt]
  have hallMid : remMid ++ midLo = allMid := append_extract_split 1352 8 allMid
  have hcMid_eq : allMid.extractLsb' 0 810 = cMid := extract_append_lo _ _
  have hmMid_eq : allMid.extractLsb' 810 550 = mMid := extract_append_hi _ _
  have hgetC :
      (fun i : Fin N_CHAIN =>
        mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
                (cMid.extractLsb' (6 * i.val) 6)
                ⟨(pack5Nat N_QUINTS (sigQuint s) / 5 ^ i.val) % 5, Nat.mod_lt _ (by decide)⟩) =
      sigChainNode s := by
    funext i
    rw [extractChunk_packChunks (w := 120) (k := N_CHAIN) _ i,
        extractChunk_packChunks (w := 6) (k := N_CHAIN) _ i]
    have hq := unpack5_pack5Nat N_QUINTS (sigQuint s) ⟨i.val, by have := i.isLt; unfold N_CHAIN N_QUINTS at *; omega⟩
    have hq' : (⟨(pack5Nat N_QUINTS (sigQuint s) / 5 ^ i.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
        (sigChainNode s i).2.2 := by
      apply Fin.ext; dsimp; rw [hq]; simp [sigQuint, i.isLt]
    rw [hq', mkNodeC_parts]
  have hqM : (fun j : Fin N_MERKLE =>
      (⟨(pack5Nat N_QUINTS (sigQuint s) / 5 ^ (N_CHAIN + j.val)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) =
      fun j => (sigMerkleNode s j).2.2 := by
    funext j
    have hq := unpack5_pack5Nat N_QUINTS (sigQuint s) ⟨N_CHAIN + j.val, by have := j.isLt; unfold N_MERKLE N_CHAIN N_QUINTS at *; omega⟩
    apply Fin.ext; dsimp; rw [hq]
    have hjlt := j.isLt; unfold N_MERKLE at hjlt
    simp [sigQuint, show ¬ (N_CHAIN + j.val < N_CHAIN) by omega, show N_CHAIN + j.val < N_NODES by unfold N_CHAIN N_NODES; omega]
  have hgetM :
      decodeMerkleNode merkleLo mMid (fun j => ⟨(pack5Nat N_QUINTS (sigQuint s) / 5 ^ (N_CHAIN + j.val)) % 5, Nat.mod_lt _ (by decide)⟩) =
      sigMerkleNode s := by
    funext j
    rw [hqM]
    have hc4 : gcTarget (sigMerkleNode s ⟨41, by decide⟩) = 0 := by
      have hm : sigMerkleNode s ⟨41, by decide⟩ = (s.ht ⟨3, by decide⟩).auth gcIdx := by
        simp only [sigMerkleNode, show ¬ (41 < 5) by decide, show ¬ (41 < 15) by decide,
          show ¬ (41 < 25) by decide, show ¬ (41 < 34) by decide, ↓reduceDIte]
        rfl
      rw [hm]; exact hgc
    exact decodeMerkleNode_encode (sigMerkleNode s) (hcl ⟨0, by decide⟩) (hcl ⟨1, by decide⟩)
      (hcl ⟨2, by decide⟩) (hcl ⟨3, by decide⟩) hc4 j
  unfold decodeSig
  rw [hex_chain, hex_merkle, hex_mid, hex_tail]
  rw [decodeSigParts_of chainLo merkleLo midLo (BitVec.ofNat 640 tailNat)
        (pack5Nat N_QUINTS (sigQuint s)) topBits allMid
        (by rw [htn]; exact htail_lt)
        (by rw [htn]; exact hqmod)
        (by rw [htn, htopdiv]; exact htop_bv)
        (by rw [hrem]; exact hallMid)]
  rw [hcMid_eq, hmMid_eq, hsalt, hc0, hc1, hc2Lo, hc2Re, hc3, hgetC, hgetM, ← hv]
  exact sigFromNodes_self s

theorem encode_decode (raw : Bytes SIG_BYTES) (hv : (decodeSig raw).validTail = true) :
    encodeSig (decodeSig raw) = raw := by
  let chainLo : BitVec 16200 := raw.extractLsb' 0 16200
  let merkleLo : BitVec 4624 := raw.extractLsb' 16200 4624
  let midLo : BitVec 1352 := raw.extractLsb' 20824 1352
  let tail640 : BitVec 640 := raw.extractLsb' 22176 640
  let tailNat : Nat := tail640.toNat
  have hlt : tailNat < TAIL_LIMIT := by
    unfold decodeSig decodeSigParts sigFromNodes at hv; dsimp only at hv
    exact of_decide_eq_true hv
  let qNat := tailNat % 5 ^ N_QUINTS
  let topNat := tailNat / 5 ^ N_QUINTS
  have htop_lt : topNat < 2 ^ TOP_BITS := Nat.div_lt_of_lt_mul hlt
  let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS topNat
  let remMid : BitVec 8 := topBits.extractLsb' 0 8
  let salt : Salt := topBits.extractLsb' 8 129
  let ctr0 : BitVec 23 := topBits.extractLsb' 137 23
  let ctr1 : BitVec 23 := topBits.extractLsb' 160 23
  let ctr2Lo : BitVec 20 := topBits.extractLsb' 183 20
  let ctr2Hi : Nat := (qNat / 5 ^ N_NODES) % 5
  let ctr2 : BitVec 23 := BitVec.ofNat 23 (ctr2Lo.toNat + 2 ^ 20 * ctr2Hi)
  let ctr3 : BitVec 22 := topBits.extractLsb' 203 22
  let allMid : BitVec 1360 := remMid ++ midLo
  let cMid : BitVec 810 := allMid.extractLsb' 0 810
  let mMid : BitVec 550 := allMid.extractLsb' 810 550
  let getC (i : Fin N_CHAIN) : NodeC :=
    mkNodeC (chainLo.extractLsb' (120 * i.val) 120)
            (cMid.extractLsb' (6 * i.val) 6)
            ⟨(qNat / 5 ^ i.val) % 5, Nat.mod_lt _ (by decide)⟩
  let getM : Fin N_MERKLE → NodeM :=
    decodeMerkleNode merkleLo mMid (fun j => ⟨(qNat / 5 ^ (N_CHAIN + j.val)) % 5, Nat.mod_lt _ (by decide)⟩)
  have hdec : decodeSig raw = sigFromNodes getC getM salt ctr0 ctr1 ctr2 ctr3 true := by
    unfold decodeSig decodeSigParts; dsimp only; rw [decide_eq_true hlt]
  have hchain : ∀ i : Fin N_CHAIN, sigChainNode (decodeSig raw) i = getC i := by
    intro i; rw [hdec]; exact sigChainNode_sigFromNodes ..
  have hmerkle : sigMerkleNode (decodeSig raw) = getM := by
    funext j; rw [hdec]; exact sigMerkleNode_sigFromNodes ..
  have hchainLo : packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode (decodeSig raw) i)) = chainLo := by
    have hf : (fun i : Fin N_CHAIN => chainLo120 (sigChainNode (decodeSig raw) i)) =
        (fun i => chainLo.extractLsb' (120 * i.val) 120) := by
      funext i; rw [hchain i]; exact chainLo120_mkNodeC ..
    rw [hf]; exact packChunks_extractChunk (w := 120) (k := N_CHAIN) (by decide) chainLo
  have hmerkleLo : encodeMerkleLo (sigMerkleNode (decodeSig raw)) = merkleLo := by
    rw [hmerkle]
    exact encodeMerkleLo_decode merkleLo mMid _
  have hcMid : packChunks 6 N_CHAIN (fun i => chainMid6 (sigChainNode (decodeSig raw) i)) = cMid := by
    have hf : (fun i : Fin N_CHAIN => chainMid6 (sigChainNode (decodeSig raw) i)) =
        (fun i => cMid.extractLsb' (6 * i.val) 6) := by
      funext i; rw [hchain i]; exact chainMid6_mkNodeC ..
    rw [hf]; exact packChunks_extractChunk (w := 6) (k := N_CHAIN) (by decide) cMid
  have hmMid : encodeMerkleMid (sigMerkleNode (decodeSig raw)) = mMid := by
    rw [hmerkle]
    exact encodeMerkleMid_decode merkleLo mMid _
  have hallMid : mMid ++ cMid = allMid := append_extract_split 810 550 allMid
  have hmidLo : allMid.extractLsb' 0 1352 = midLo := extract_append_lo _ _
  have hremMid : allMid.extractLsb' 1352 8 = remMid := extract_append_hi _ _
  have hc2Nat : ctr2.toNat = ctr2Lo.toNat + 2 ^ 20 * ctr2Hi := by
    have hlo := ctr2Lo.isLt
    have hhi : ctr2Hi < 5 := Nat.mod_lt _ (by decide)
    have hsum : ctr2Lo.toNat + 2 ^ 20 * ctr2Hi < 2 ^ 23 := by omega
    simp only [ctr2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  have hc2LoRe : ctr2.extractLsb' 0 20 = ctr2Lo := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hc2Nat, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ctr2Lo.isLt]
  have hc2HiRe : (ctr2.toNat / 2 ^ 20) % 5 = ctr2Hi := by
    rw [hc2Nat, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ctr2Lo.isLt, Nat.zero_add]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have htopRe : ((((ctr3 ++ ctr2Lo) ++ ctr1) ++ ctr0) ++ salt) ++ remMid = topBits := by
    dsimp only [ctr3, ctr2Lo, ctr1, ctr0, salt, remMid]
    rw [append_extract_cat 183 20 22 topBits,
        append_extract_cat 160 23 (22 + 20) topBits,
        append_extract_cat 137 23 (22 + 20 + 23) topBits,
        append_extract_cat 8 129 (22 + 20 + 23 + 23) topBits,
        append_extract_cat 0 8 (22 + 20 + 23 + 23 + 129) topBits]
    exact extractLsb'_self topBits
  have hqPack : pack5Nat N_QUINTS (sigQuint (decodeSig raw)) = qNat := by
    have hq : sigQuint (decodeSig raw) = fun k : Fin N_QUINTS =>
        ⟨(qNat / 5 ^ k.val) % 5, Nat.mod_lt _ (by decide)⟩ := by
      funext k; unfold sigQuint
      by_cases hk : k.val < N_CHAIN
      · rw [dif_pos hk, hchain]; rfl
      · rw [dif_neg hk]
        by_cases hk2 : k.val < N_NODES
        · rw [dif_pos hk2, hmerkle]
          dsimp only [getM]; rw [decodeMerkleNode_quint]
          apply Fin.ext; dsimp; rw [Nat.add_sub_of_le (by omega)]
        · rw [dif_neg hk2]
          have hkeq : k.val = N_NODES := by have := k.isLt; unfold N_QUINTS N_NODES at *; omega
          apply Fin.ext; dsimp only
          have hc2eq : ((decodeSig raw).ht ⟨2, by decide⟩).ctr.toNat = ctr2.toNat := by
            have h : ((decodeSig raw).ht ⟨2, by decide⟩).ctr = ctr2 := by rw [hdec]; rfl
            exact congrArg BitVec.toNat h
          rw [hc2eq, hc2HiRe, hkeq]
    rw [hq]
    exact pack5Nat_unpack5 N_QUINTS qNat (Nat.mod_lt _ (by positivity))
  have htailRe : BitVec.ofNat 640 (qNat + 5 ^ N_QUINTS * topBits.toNat) = tail640 := by
    have htopN : topBits.toNat = topNat := by
      simp only [topBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop_lt]
    rw [htopN, add_comm, Nat.div_add_mod]
    exact BitVec.eq_of_toNat_eq (by simp [tailNat])
  unfold encodeSig
  dsimp only
  rw [hchainLo, hmerkleLo, hcMid, hmMid, hallMid, hmidLo, hremMid]
  have hs0 : (decodeSig raw).salt = salt := by rw [hdec]; rfl
  have hc0' : ((decodeSig raw).ht ⟨0, by decide⟩).ctr = ctr0 := by rw [hdec]; rfl
  have hc1' : ((decodeSig raw).ht ⟨1, by decide⟩).ctr = ctr1 := by rw [hdec]; rfl
  have hc2Lo' : (((decodeSig raw).ht ⟨2, by decide⟩).ctr).extractLsb' 0 20 = ctr2Lo := by
    have h : ((decodeSig raw).ht ⟨2, by decide⟩).ctr = ctr2 := by rw [hdec]; rfl
    exact (congrArg (fun v : BitVec 23 => v.extractLsb' 0 20) h).trans hc2LoRe
  have hc3' : ((decodeSig raw).ht ⟨3, by decide⟩).ctr = ctr3 := by rw [hdec]; rfl
  rw [hs0, hc0', hc1', hc2Lo', hc3', htopRe, hqPack, htailRe]
  dsimp only [tail640, midLo, merkleLo, chainLo]
  rw [append_extract_cat 20824 1352 640 raw,
      append_extract_cat 16200 4624 (640 + 1352) raw,
      append_extract_cat 0 16200 (640 + 1352 + 4624) raw]
  exact extractLsb'_self raw

instance : WireCodec where
  encodeSig := encodeSig
  decodeSig := decodeSig
  decode_cleared := decode_cleared
  decode_ctr := decode_ctr
  decode_gc := decode_gc
  decode_encode := decode_encode
  encode_decode := encode_decode

end ShrincsGolfCandidate.F5_2871.Wire

#print axioms ShrincsGolfCandidate.F5_2871.Wire.decode_encode
#print axioms ShrincsGolfCandidate.F5_2871.Wire.encode_decode
