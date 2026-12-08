import ShrincsGolfCandidate.Tail7.SchemeBase

/-!
# Tail7 on the carry scheme: the dropped byte in the codec

The 2,873-byte signature is a 2,874-byte encoding without its last byte (`dropByte`); the verifier pads it back with
a zero byte (`padByte`) and decodes. The last byte holds node bits `51..57` of `auth[3][8]` (raw bits `35..41` of the
slot-`40` wire value, signature bits `22984..22990`) and the zero pad bit `22991`. For any parsed signature `p`:

* `padByte_dropByte_encodeSig`: `padByte (dropByte (encodeSig p)) = encodeSig (clearSig p)`, where `clearSig p` is
  `p` with raw bits `35..41` of its slot-`40` wire value cleared (`clear7`); `encodable_clearSig`;
* `decodeSigW_padByte_dropByte`: on an encodable `p` the verifier's wire view is `p`'s with the raw field taken
  modulo `2^35`;
* `topRecomp_clear`: the node recomposed from the cleared raw field differs from the full one only in the agreed
  field, so `copy7` of any source agrees on both.
-/

namespace ShrincsGolfCandidate.Tail7

open ShrincsGolf
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Carry1

/-- The slot-`40` wire value with its raw bits `35..41` cleared. -/
def clear7 (w : Node) : Node := BitVec.ofNat 129 (w.toNat % 2 ^ 35 + 2 ^ 42 * (w.toNat / 2 ^ 42))

/-- `p` with raw bits `35..41` of its slot-`40` wire value cleared: what the verifier decodes from the padded
    signature. -/
def clearSig (p : ParsedSig) : ParsedSig := topFillSig p (clear7 (p.merkle ⟨GC_SLOT, by decide⟩))

private theorem clear_le (w : Nat) : w % 2 ^ 35 + 2 ^ 42 * (w / 2 ^ 42) ≤ w := by
  have h4 : w % 2 ^ 35 ≤ w % 2 ^ 42 := by
    rw [← Nat.mod_mod_of_dvd w (pow_dvd_pow 2 (by norm_num : 35 ≤ 42))]
    exact Nat.mod_le _ _
  have h5 : 2 ^ 42 * (w / 2 ^ 42) + w % 2 ^ 42 = w := Nat.div_add_mod _ _
  omega

private theorem clear_div (w : Nat) : (w % 2 ^ 35 + 2 ^ 42 * (w / 2 ^ 42)) / 2 ^ 42 = w / 2 ^ 42 := by
  rw [Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num)), Nat.zero_add]

private theorem clear_mod (w : Nat) : (w % 2 ^ 35 + 2 ^ 42 * (w / 2 ^ 42)) % 2 ^ 42 = w % 2 ^ 42 % 2 ^ 35 := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num)),
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num : 35 ≤ 42))]

theorem clear7_toNat (w : Node) : (clear7 w).toNat = w.toNat % 2 ^ 35 + 2 ^ 42 * (w.toNat / 2 ^ 42) := by
  unfold clear7
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (clear_le w.toNat) w.isLt)]

theorem getLsbD_clear7 (w : Node) (i : Nat) :
    (clear7 w).getLsbD i = (!(decide (35 ≤ i ∧ i < 42)) && w.getLsbD i) := by
  rw [← BitVec.testBit_toNat, clear7_toNat, ← BitVec.testBit_toNat,
    show w.toNat % 2 ^ 35 + 2 ^ 42 * (w.toNat / 2 ^ 42) = 2 ^ 42 * (w.toNat / 2 ^ 42) + w.toNat % 2 ^ 35 by ring,
    Nat.testBit_two_pow_mul_add _ (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num))]
  by_cases h42 : i < 42
  · rw [if_pos h42, Nat.testBit_mod_two_pow]
    by_cases h35 : i < 35
    · have hn : ¬ (35 ≤ i ∧ i < 42) := by omega
      simp [h35, hn]
    · have hy : 35 ≤ i ∧ i < 42 := ⟨by omega, h42⟩
      simp [h35, hy]
  · rw [if_neg h42, Nat.testBit_div_two_pow, show i - 42 + 42 = i by omega]
    have hn : ¬ (35 ≤ i ∧ i < 42) := by omega
    simp [hn]

theorem clearSig_merkle_gc (p : ParsedSig) :
    (clearSig p).merkle ⟨GC_SLOT, by decide⟩ = clear7 (p.merkle ⟨GC_SLOT, by decide⟩) :=
  topFillSig_merkle_gc _ _

theorem clearSig_merkle_ne (p : ParsedSig) {k : Fin MERKLE_SLOTS} (hk : k.val ≠ GC_SLOT) :
    (clearSig p).merkle k = p.merkle k :=
  topFillSig_merkle_ne _ _ hk

theorem getLsbD_clearSig_merkle (p : ParsedSig) (k : Fin MERKLE_SLOTS) (j : Nat) :
    ((clearSig p).merkle k).getLsbD j =
      (!(decide (k.val = GC_SLOT ∧ 35 ≤ j ∧ j < 42)) && (p.merkle k).getLsbD j) := by
  by_cases hk : k.val = GC_SLOT
  · have e : k = ⟨GC_SLOT, by decide⟩ := Fin.ext hk
    subst e
    rw [clearSig_merkle_gc, getLsbD_clear7]
    simp
  · rw [clearSig_merkle_ne p hk]
    simp [hk]

/-! ### The encoding -/

theorem smallDigitAt_clearSig (p : ParsedSig) (i : Nat) : smallDigitAt (clearSig p) i = smallDigitAt p i := by
  unfold smallDigitAt
  split_ifs with h1 h2 h3 h4
  · rfl
  · rfl
  · rfl
  · by_cases h40 : i - 142 = GC_SLOT
    · have e : (⟨i - 142, by unfold MERKLE_SLOTS; omega⟩ : Fin MERKLE_SLOTS) = ⟨GC_SLOT, by decide⟩ := Fin.ext h40
      rw [e, clearSig_merkle_gc, clear7_toNat, h40, merkleLoBits_gc, clear_div]
    · rw [clearSig_merkle_ne p (k := ⟨i - 142, by unfold MERKLE_SLOTS; omega⟩) h40]
  · rfl

theorem smallOf_clearSig (p : ParsedSig) : smallOf (clearSig p) = smallOf p := by
  simp only [smallOf, smallDigits, smallDigitAt_clearSig]

theorem sigBit_clearSig_lt (p : ParsedSig) {i : Nat} (hi : i < 18109) : sigBit (clearSig p) i = sigBit p i := by
  unfold sigBit
  rw [smallOf_clearSig]
  split_ifs <;> rfl

theorem sigBit_merkle (q : ParsedSig) {i : Nat} (h1 : 18109 ≤ i) (h2 : i < 22991) :
    sigBit q i = (q.merkle ⟨(i - 18109) / 121, by unfold MERKLE_SLOTS; omega⟩).getLsbD ((i - 18109) % 121) := by
  unfold sigBit
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]
  dsimp only
  rw [dif_pos (by unfold MERKLE_SLOTS; omega)]

theorem sigBit_ge (q : ParsedSig) {i : Nat} (h : 22991 ≤ i) : sigBit q i = false := by
  unfold sigBit
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem sigBit_clearSig_merkle (p : ParsedSig) {i : Nat} (h1 : 18109 ≤ i) (h2 : i < 22991) :
    sigBit (clearSig p) i = (!(decide (22984 ≤ i)) && sigBit p i) := by
  rw [sigBit_merkle _ h1 h2, sigBit_merkle _ h1 h2, getLsbD_clearSig_merkle]
  have e : ((i - 18109) / 121 = GC_SLOT ∧ 35 ≤ (i - 18109) % 121 ∧ (i - 18109) % 121 < 42) ↔ 22984 ≤ i := by
    unfold GC_SLOT; omega
  simp only [e]

/-- **The dropped byte.** Dropping the last byte of an encoding and padding a zero byte back is the encoding of the
    signature with raw bits `35..41` of slot `40` cleared. -/
theorem padByte_dropByte_encodeSig (p : ParsedSig) :
    padByte (dropByte (encodeSig p)) = encodeSig (clearSig p) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_padByte, getLsbD_dropByte, getLsbD_encodeSig _ _ hi, getLsbD_encodeSig _ _ hi]
  by_cases h0 : i < 18109
  · rw [sigBit_clearSig_lt p h0]
    have h3 : i < 8 * S7_BYTES := by unfold S7_BYTES; omega
    simp [h3]
  · by_cases h2 : i < 22991
    · rw [sigBit_clearSig_merkle p (by omega) h2]
      by_cases h3 : i < 8 * S7_BYTES
      · have h4 : ¬ 22984 ≤ i := by unfold S7_BYTES at h3; omega
        simp [h3, h4]
      · have h4 : 22984 ≤ i := by unfold S7_BYTES at h3; omega
        simp [h3, h4]
    · rw [sigBit_ge p (by omega), sigBit_ge (clearSig p) (by omega)]
      simp

theorem encodable_clearSig {p : ParsedSig} (hp : Encodable p) : Encodable (clearSig p) := by
  obtain ⟨hc, hs, hch, hm⟩ := hp
  refine ⟨hc, hs, hch, fun k => ?_⟩
  by_cases hk : k.val = GC_SLOT
  · have e : k = ⟨GC_SLOT, by decide⟩ := Fin.ext hk
    subst e
    have h40 := hm ⟨GC_SLOT, by decide⟩
    rw [clearSig_merkle_gc]
    unfold InMerkleSlot at h40 ⊢
    rw [if_pos rfl] at h40 ⊢
    unfold InGC at h40 ⊢
    rw [clear7_toNat]
    exact lt_of_le_of_lt (clear_le _) h40
  · rw [clearSig_merkle_ne p hk]
    exact hm k

/-- The verifier's wire view of the padded signature: `p`'s, with the raw field taken modulo `2^35`. -/
theorem decodeSigW_padByte_dropByte {p : ParsedSig} (hp : Encodable p) :
    decodeSigW (padByte (dropByte (encodeSig p))) =
      some ⟨clearSig p, (wireOf p).raw % 2 ^ 35, (wireOf p).sq⟩ := by
  rw [padByte_dropByte_encodeSig, decodeSigW_of_decodeSig (decodeSig_encodeSig _ (encodable_clearSig hp))]
  unfold wireOf
  rw [clearSig_merkle_gc, clear7_toNat, clear_mod, clear_div]

/-! ### The recomposed node -/

private theorem testBit_recomp_clear {g r Q i : Nat} (hg : g < 2 ^ 16) (hr : r < 2 ^ 42)
    (hi : ¬ (51 ≤ i ∧ i < 58)) :
    Nat.testBit (g + 2 ^ 16 * (r % 2 ^ 35 + 2 ^ 42 * Q)) i = Nat.testBit (g + 2 ^ 16 * (r + 2 ^ 42 * Q)) i := by
  rw [show g + 2 ^ 16 * (r % 2 ^ 35 + 2 ^ 42 * Q) = 2 ^ 16 * (2 ^ 42 * Q + r % 2 ^ 35) + g by ring,
    show g + 2 ^ 16 * (r + 2 ^ 42 * Q) = 2 ^ 16 * (2 ^ 42 * Q + r) + g by ring,
    Nat.testBit_two_pow_mul_add _ hg, Nat.testBit_two_pow_mul_add _ hg]
  by_cases h16 : i < 16
  · rw [if_pos h16, if_pos h16]
  · rw [if_neg h16, if_neg h16,
      Nat.testBit_two_pow_mul_add _ (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num)),
      Nat.testBit_two_pow_mul_add _ hr]
    by_cases h42 : i - 16 < 42
    · rw [if_pos h42, if_pos h42, Nat.testBit_mod_two_pow]
      have h35 : i - 16 < 35 := by omega
      simp [h35]
    · rw [if_neg h42, if_neg h42]

/-- The node recomposed from the cleared raw field differs from the full one only in the agreed field. -/
theorem topRecomp_clear {g r sq : Nat} {ds : List Nat} {n : Node} (hg : g < 2 ^ 16) (hr : r < 2 ^ 42)
    (h : topRecomp ⟨g, r, ds, sq⟩ = some n) :
    ∃ n', topRecomp ⟨g, r % 2 ^ 35, ds, sq⟩ = some n' ∧ ∀ src, copy7 src n' = copy7 src n := by
  have hq : topPiecesQ ⟨g, r % 2 ^ 35, ds, sq⟩ = topPiecesQ ⟨g, r, ds, sq⟩ := rfl
  unfold topRecomp at h ⊢
  rw [hq]
  by_cases hlt : topPiecesQ ⟨g, r, ds, sq⟩ < TOP_Q_LIMIT
  · rw [if_pos hlt] at h ⊢
    obtain rfl := Option.some.inj h
    refine ⟨_, rfl, fun src => ?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_copy7, getLsbD_copy7]
    by_cases hm : 51 ≤ i ∧ i < 58
    · rw [if_pos hm, if_pos hm]
    · rw [if_neg hm, if_neg hm, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, testBit_recomp_clear hg hr hm]
  · rw [if_neg hlt] at h
    cases h

/-- With the agreed field of the source matching the full node, the copy into the cleared node is the full node. -/
theorem copy7_topRecomp_clear {g r sq : Nat} {ds : List Nat} {n : Node} (hg : g < 2 ^ 16) (hr : r < 2 ^ 42)
    (h : topRecomp ⟨g, r, ds, sq⟩ = some n) {src : Node} (hf : f7 n = f7 src) :
    ∃ n', topRecomp ⟨g, r % 2 ^ 35, ds, sq⟩ = some n' ∧ copy7 src n' = n := by
  obtain ⟨n', h', hc⟩ := topRecomp_clear hg hr h
  exact ⟨n', h', (hc src).trans (copy7_eq_self hf)⟩

#print axioms padByte_dropByte_encodeSig
#print axioms encodable_clearSig
#print axioms decodeSigW_padByte_dropByte
#print axioms topRecomp_clear
#print axioms copy7_topRecomp_clear

end ShrincsGolfCandidate.Tail7
