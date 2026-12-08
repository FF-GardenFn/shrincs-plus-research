import ShrincsGolfCandidate.Tail7.Scheme

/-!
# Tail7 on the carry scheme: evaluation lemmas, part 1 (bits, bytes, the spine, the search loop)

Part 1 of `SchemeLemmas.lean` (split so that each part builds on its own).

Derived from the earlier tail versions of this project (`tail8/…/Tail7/SchemeLemmas.lean`, Apache License 2.0),
re-based on the carry scheme's top table (`topTableM`) instead of a tree cache.

- Bits: `getLsbD_copy7`, `f7_copy7`, `copy7_eq_self`, `f7_merkleNodeOf`; byte maps: `dropByte_padByte`,
  `padByte_injective`, `padByte_dropByte_iff`, `bytes_padByte`, `bytes_dropByte`.
- The table: `spineOf_setSpine`, `canonSpine` and `spineOf_topTable` (the carry table's spine is the canonical one),
  `canonTop_succ`, `trialAt_zero_canon` (trial `0` recomputes the table's three entries).
- The search under a fixed answer function: `evalWithAnswerFn_matchLoop` through `firstMatch`, with
  `firstMatch_eq_some_iff` / `firstMatch_eq_none_iff`; `winner h s` (the counter at which the search on the carry
  table stops), `winner_eq_some_iff`, `winner_eq_none_iff`; `searchedTable h s k` (the carry table with the three
  values of trial `k` written in), `evalWithAnswerFn_matchSearch_topTable`.
- Programs in terms of the carry scheme: `evalWithAnswerFn_keygenIdeal7` (root hash of `xL` and trial `k`'s right
  root child), `evalWithAnswerFn_signIdeal` (the carry signer is `PRF; topTableM; signWithTable`),
  `evalWithAnswerFn_signIdeal7` (the carry signer's continuation on `searchedTable h s k`, last byte dropped). The
  comparison with the carry programs under the swapped oracle is in `SchemeStatic.lean`.
- The verifier's top layer: `authClimbM_append`, `evalWithAnswerFn_topTail7` / `queryTrace_topTail7` (the carry
  climb on `topSpliceAuth auth (copy7 mid node)`).
- Costs: `compBlocks_topTableM` (`394,506`), `compBlocks_matchLoop` (`3` per executed trial, trial `0` included),
  `compBlocks_keygenIdeal7` (`394,506 + 3 · trials + [success]`; on a win at `k`: `KEYGEN_PAD_BLOCKS + 3 (k + 1)`),
  `compBlocks_verifyIdeal7_le` (`≤ 2,352`), `verify_blocks_le7` (`5024 · 2352 ≤ 4121 · 2873`).
-/

namespace ShrincsGolfCandidate.Tail7

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Carry1 (TopCarry topRecomp)

/- Kernel discipline: a failed match of two tree builds or two frames must never unfold them (`rw`, `generalize`
and `exact` compare candidate subterms by definitional equality). -/
attribute [local irreducible] wireH canonTop topTableM topTblM treehashM

/-! ### Bits: `f7` and `copy7` -/

private theorem testBit_127 (j : Nat) : Nat.testBit 127 j = decide (j < 7) := by
  have h : (127 : Nat) = 2 ^ 7 - 1 := by norm_num
  rw [h, Nat.testBit_two_pow_sub_one]

theorem getLsbD_mask7 (i : Nat) : mask7.getLsbD i = decide (51 ≤ i ∧ i < 58) := by
  unfold mask7
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, testBit_127]
  by_cases h1 : i < 51
  · have h2 : ¬ (51 ≤ i ∧ i < 58) := by omega
    simp [h1, h2]
  · by_cases h3 : i < 58
    · have h4 : 51 ≤ i ∧ i < 58 := ⟨by omega, h3⟩
      have h5 : i < 129 := by omega
      have h6 : i - 51 < 129 := by omega
      have h7 : i - 51 < 7 := by omega
      simp [h1, h4, h5, h6, h7]
    · have h2 : ¬ (51 ≤ i ∧ i < 58) := by omega
      have h7 : ¬ (i - 51 < 7) := by omega
      simp [h2, h7]

/-- Bit `i` of `copy7 src dst`: `src`'s on `51..57`, `dst`'s elsewhere. -/
theorem getLsbD_copy7 (src dst : Node) (i : Nat) :
    (copy7 src dst).getLsbD i = if 51 ≤ i ∧ i < 58 then src.getLsbD i else dst.getLsbD i := by
  unfold copy7
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_mask7]
  by_cases h : 51 ≤ i ∧ i < 58
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    by_cases hi : i < 129
    · simp [h, hi]
    · rw [BitVec.getLsbD_of_ge dst i (by omega)]
      simp [h]

theorem f7_copy7 (src dst : Node) : f7 (copy7 src dst) = f7 src := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold f7
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', getLsbD_copy7, if_pos (by omega)]

theorem getLsbD_copy7_of_not_mem (src dst : Node) {i : Nat} (hi : ¬ (51 ≤ i ∧ i < 58)) :
    (copy7 src dst).getLsbD i = dst.getLsbD i := by
  rw [getLsbD_copy7, if_neg hi]

theorem copy7_eq_self {src dst : Node} (hf : f7 dst = f7 src) : copy7 src dst = dst := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_copy7]
  split_ifs with hr
  · have hb := congrArg (fun v => v.getLsbD (i - 51)) hf
    simp only [f7, BitVec.getLsbD_extractLsb'] at hb
    rw [show 51 + (i - 51) = i by omega] at hb
    have e2 : i - 51 < 7 := by omega
    simp only [e2, decide_true, Bool.true_and] at hb
    exact hb.symm
  · rfl

/-- `copy7` reads only the agreed field of its source. -/
theorem copy7_congr_src {src src' : Node} (hf : f7 src = f7 src') (dst : Node) :
    copy7 src dst = copy7 src' dst := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_copy7, getLsbD_copy7]
  split_ifs with hr
  · have hb := congrArg (fun v => v.getLsbD (i - 51)) hf
    simp only [f7, BitVec.getLsbD_extractLsb'] at hb
    rw [show 51 + (i - 51) = i by omega] at hb
    have e2 : i - 51 < 7 := by omega
    simp only [e2, decide_true, Bool.true_and] at hb
    exact hb
  · rfl

/-- A Merkle-type node keeps answer bits `0..119` verbatim. -/
theorem getLsbD_merkleNodeOf_lt (a : BitVec 256) {i : Nat} (hi : i < 120) :
    (merkleNodeOf a).getLsbD i = a.getLsbD i := by
  rw [← BitVec.testBit_toNat, merkleNodeOf_toNat,
    show (a.extractLsb' 0 120).toNat + ((a.extractLsb' 128 64).toNat % 138) * 2 ^ 120 =
      2 ^ 120 * ((a.extractLsb' 128 64).toNat % 138) + (a.extractLsb' 0 120).toNat by ring,
    Nat.testBit_two_pow_mul_add _ (a.extractLsb' 0 120).isLt, if_pos hi, BitVec.testBit_toNat,
    BitVec.getLsbD_extractLsb']
  simp [hi]

/-- The agreed field of a Merkle-type node is answer bits `51..57`: plain answer bits. -/
theorem f7_merkleNodeOf (a : BitVec 256) : f7 (merkleNodeOf a) = a.extractLsb' 51 7 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold f7
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', getLsbD_merkleNodeOf_lt a (by omega)]

/-! ### Byte maps -/

theorem getLsbD_padByte (s : Bytes S7_BYTES) (i : Nat) : (padByte s).getLsbD i = s.getLsbD i := by
  unfold padByte
  rw [BitVec.getLsbD_setWidth]
  by_cases h : i < 8 * S_BYTES
  · simp [h]
  · have h' : 8 * S7_BYTES ≤ i := by unfold S7_BYTES; unfold S_BYTES at h; omega
    rw [BitVec.getLsbD_of_ge s i h']
    simp

theorem getLsbD_dropByte (t : Bytes S_BYTES) (i : Nat) :
    (dropByte t).getLsbD i = (decide (i < 8 * S7_BYTES) && t.getLsbD i) := by
  unfold dropByte
  rw [BitVec.getLsbD_setWidth]

theorem dropByte_padByte (s : Bytes S7_BYTES) : dropByte (padByte s) = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_dropByte, getLsbD_padByte]
  simp [hi]

theorem padByte_injective : Function.Injective padByte := by
  intro a b hab
  rw [← dropByte_padByte a, ← dropByte_padByte b, hab]

/-- `padByte (dropByte t) = t` exactly when the top byte (bits `8 · 2873 .. 8 · 2874 - 1`) of `t` is zero. -/
theorem padByte_dropByte_iff (t : Bytes S_BYTES) :
    padByte (dropByte t) = t ↔ t.extractLsb' (8 * S7_BYTES) 8 = 0 := by
  constructor
  · intro ht
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hb := congrArg (fun v => v.getLsbD (8 * S7_BYTES + j)) ht
    have hn : ¬ (8 * S7_BYTES + j < 8 * S7_BYTES) := by omega
    simp only [getLsbD_padByte, getLsbD_dropByte, hn, decide_false, Bool.false_and] at hb
    rw [BitVec.getLsbD_extractLsb', ← hb]
    simp
  · intro hz
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_padByte, getLsbD_dropByte]
    by_cases h : i < 8 * S7_BYTES
    · simp [h]
    · have hj : i - 8 * S7_BYTES < 8 := by unfold S7_BYTES at h ⊢; unfold S_BYTES at hi; omega
      have hb := congrArg (fun v => v.getLsbD (i - 8 * S7_BYTES)) hz
      simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and] at hb
      rw [show 8 * S7_BYTES + (i - 8 * S7_BYTES) = i by omega] at hb
      simp [h, hb]

/-- Every byte of `padByte s` at any offset is the same byte of `s` (bits past `s`'s width read as zero). -/
theorem extractLsb'_padByte (s : Bytes S7_BYTES) (k : Nat) :
    (padByte s).extractLsb' k 8 = s.extractLsb' k 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', getLsbD_padByte]

/-- The contract's byte view: `padByte s` is `s` followed by one zero byte. -/
theorem bytes_padByte (s : Bytes S7_BYTES) :
    ShrincsGolf.bytes (padByte s) = ShrincsGolf.bytes s ++ [0] := by
  have hr : List.range S_BYTES = List.range S7_BYTES ++ [S7_BYTES] := List.range_succ (n := S7_BYTES)
  have hz : s.extractLsb' (8 * S7_BYTES) 8 = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_of_ge s _ (by omega)]
    simp
  simp only [ShrincsGolf.bytes, extractLsb'_padByte]
  rw [hr, List.map_append, List.map_singleton, hz]

/-- The contract's byte view: `dropByte t` is the first `2,873` bytes of `t`. -/
theorem bytes_dropByte (t : Bytes S_BYTES) :
    ShrincsGolf.bytes (dropByte t) = (ShrincsGolf.bytes t).take S7_BYTES := by
  apply List.ext_getElem
  · simp only [ShrincsGolf.bytes, List.length_map, List.length_range, List.length_take]
    unfold S7_BYTES S_BYTES
    omega
  · intro i h1 h2
    have hi : i < S7_BYTES := by
      simp only [ShrincsGolf.bytes, List.length_map, List.length_range] at h1
      exact h1
    simp only [ShrincsGolf.bytes, List.getElem_take, List.getElem_map, List.getElem_range]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', getLsbD_dropByte]
    have hlt : 8 * i + j < 8 * S7_BYTES := by omega
    simp [hlt]

/-! ### The spine of a top table -/

theorem spineOf_setSpine (a b y : BitVec 256) (tbl : TopTbl) : spineOf (setSpine a b y tbl) = spineOf tbl := by
  simp [spineOf, setSpine]

theorem setSpine_8_0 (a b y : BitVec 256) (tbl : TopTbl) : setSpine a b y tbl 8 0 = tbl 8 0 := by
  simp [setSpine]

theorem setSpine_8_1 (a b y : BitVec 256) (tbl : TopTbl) : setSpine a b y tbl 8 1 = y := by
  simp [setSpine]

theorem setSpine_7_3 (a b y : BitVec 256) (tbl : TopTbl) : setSpine a b y tbl 7 3 = b := by
  simp [setSpine]

theorem setSpine_6_7 (a b y : BitVec 256) (tbl : TopTbl) : setSpine a b y tbl 6 7 = a := by
  simp [setSpine]

/-- Off the three written entries `setSpine` is the table. -/
theorem setSpine_of_ne (a b y : BitVec 256) (tbl : TopTbl) {k j : Nat} (h67 : ¬ (k = 6 ∧ 7 ≤ j))
    (h73 : ¬ (k = 7 ∧ 3 ≤ j)) (h81 : ¬ (k = 8 ∧ 1 ≤ j)) : setSpine a b y tbl k j = tbl k j := by
  unfold setSpine
  rw [if_neg h67, if_neg h73, if_neg h81]

/-- The canonical node `(k, j)` of the top tree one level up from its two children. -/
theorem canonTop_succ (h : Hash) (s : BitVec 128) (H base : Nat) :
    canonTop h s (H + 1) base =
      h (wireH 3 0 base H (merkleNodeOf (canonTop h s H (2 * base)))
        (merkleNodeOf (canonTop h s H (2 * base + 1)))) := by
  unfold canonTop
  conv_lhs => unfold treehashM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]

/-- The spine of the canonical top tree. -/
def canonSpine (h : Hash) (s : BitVec 128) : Spine :=
  ⟨merkleNodeOf (canonTop h s 5 14), merkleNodeOf (canonTop h s 5 15), merkleNodeOf (canonTop h s 6 6),
    merkleNodeOf (canonTop h s 7 2), merkleNodeOf (canonTop h s 8 0)⟩

/-- The carry signer's table (`topTableM`) has the canonical spine. -/
theorem spineOf_topTable (h : Hash) (s : BitVec 128) :
    spineOf (evalWithAnswerFn h (topTableM s)) = canonSpine h s := by
  have hc := topTable_canon h s
  unfold spineOf canonSpine
  simp only [Spine.mk.injEq]
  exact ⟨congrArg merkleNodeOf (hc 5 14 (by decide) (by decide)), congrArg merkleNodeOf (hc 5 15 (by decide) (by decide)),
    congrArg merkleNodeOf (hc 6 6 (by decide) (by decide)), congrArg merkleNodeOf (hc 7 2 (by decide) (by decide)),
    congrArg merkleNodeOf (hc 8 0 (by decide) (by decide))⟩

/-! ### The search under a fixed answer function -/

/-- First answer of trial `c`: the handle frame with counter `c` in its tree word. -/
def trialA (h : Hash) (kl kr : Node) (c : Nat) : BitVec 256 := h (wireH 3 c 7 5 kl kr)

/-- Second answer of trial `c`: node `3` at height field `6`. -/
def trialB (h : Hash) (kl kr s6 : Node) (c : Nat) : BitVec 256 :=
  h (wireH 3 0 3 6 s6 (merkleNodeOf (trialA h kl kr c)))

/-- Third answer of trial `c`: the right root child, node `1` at height field `7`. -/
def trialY (h : Hash) (kl kr s6 s7 : Node) (c : Nat) : BitVec 256 :=
  h (wireH 3 0 1 7 s7 (merkleNodeOf (trialB h kl kr s6 c)))

def trialAt (h : Hash) (kl kr s6 s7 : Node) (c : Nat) : BitVec 256 × BitVec 256 × BitVec 256 :=
  (trialA h kl kr c, trialB h kl kr s6 c, trialY h kl kr s6 s7 c)

/-- Trial `c` succeeds. -/
abbrev trialHit (h : Hash) (kl kr s6 s7 xL : Node) (c : Nat) : Prop :=
  f7 (merkleNodeOf (trialY h kl kr s6 s7 c)) = f7 xL

/-- The winning counter: the first `c' ∈ [c, c + fuel)` whose trial succeeds. -/
def firstMatch (h : Hash) (kl kr s6 s7 xL : Node) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, c =>
      if f7 (merkleNodeOf (trialY h kl kr s6 s7 c)) = f7 xL then some c
      else firstMatch h kl kr s6 s7 xL fuel (c + 1)

/-- Trials executed by `matchLoop … fuel c` under `h`. -/
def trialCount (h : Hash) (kl kr s6 s7 xL : Node) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, c =>
      if f7 (merkleNodeOf (trialY h kl kr s6 s7 c)) = f7 xL then 1
      else trialCount h kl kr s6 s7 xL fuel (c + 1) + 1

theorem matchLoop_succ (kl kr s6 s7 xL : Node) (fuel c : Nat) :
    matchLoop kl kr s6 s7 xL (fuel + 1) c =
      (hQuery (wireH 3 c 7 5 kl kr) >>= fun a =>
        hQuery (wireH 3 0 3 6 s6 (merkleNodeOf a)) >>= fun b =>
          hQuery (wireH 3 0 1 7 s7 (merkleNodeOf b)) >>= fun y =>
            if f7 (merkleNodeOf y) = f7 xL then pure (some (a, b, y))
            else matchLoop kl kr s6 s7 xL fuel (c + 1)) := rfl

theorem firstMatch_succ (h : Hash) (kl kr s6 s7 xL : Node) (fuel c : Nat) :
    firstMatch h kl kr s6 s7 xL (fuel + 1) c =
      if f7 (merkleNodeOf (trialY h kl kr s6 s7 c)) = f7 xL then some c
      else firstMatch h kl kr s6 s7 xL fuel (c + 1) := rfl

theorem trialCount_succ (h : Hash) (kl kr s6 s7 xL : Node) (fuel c : Nat) :
    trialCount h kl kr s6 s7 xL (fuel + 1) c =
      if f7 (merkleNodeOf (trialY h kl kr s6 s7 c)) = f7 xL then 1
      else trialCount h kl kr s6 s7 xL fuel (c + 1) + 1 := rfl

private theorem trialY_fold (h : Hash) (kl kr s6 s7 : Node) (c : Nat) :
    h (wireH 3 0 1 7 s7 (merkleNodeOf (h (wireH 3 0 3 6 s6 (merkleNodeOf (h (wireH 3 c 7 5 kl kr))))))) =
      trialY h kl kr s6 s7 c := rfl

private theorem trialB_fold (h : Hash) (kl kr s6 : Node) (c : Nat) :
    h (wireH 3 0 3 6 s6 (merkleNodeOf (h (wireH 3 c 7 5 kl kr)))) = trialB h kl kr s6 c := rfl

private theorem trialA_fold (h : Hash) (kl kr : Node) (c : Nat) :
    h (wireH 3 c 7 5 kl kr) = trialA h kl kr c := rfl

/-- The loop returns the three answers of the winning trial, or `none` if no trial in range wins. -/
theorem evalWithAnswerFn_matchLoop (h : Hash) (kl kr s6 s7 xL : Node) :
    ∀ fuel c, evalWithAnswerFn h (matchLoop kl kr s6 s7 xL fuel c) =
      (firstMatch h kl kr s6 s7 xL fuel c).map (trialAt h kl kr s6 s7) := by
  intro fuel
  induction fuel with
  | zero => intro c; simp [matchLoop, firstMatch]
  | succ fuel ih =>
    intro c
    rw [matchLoop_succ, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind,
      evalWithAnswerFn_hQuery, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, trialY_fold h kl kr s6 s7 c,
      trialB_fold h kl kr s6 c, trialA_fold h kl kr c, firstMatch_succ]
    by_cases hit : f7 (merkleNodeOf (trialY h kl kr s6 s7 c)) = f7 xL
    · rw [if_pos hit, if_pos hit, evalWithAnswerFn_pure]
      rfl
    · rw [if_neg hit, if_neg hit]
      exact ih (c + 1)

theorem firstMatch_eq_some_iff (h : Hash) (kl kr s6 s7 xL : Node) :
    ∀ fuel c k, firstMatch h kl kr s6 s7 xL fuel c = some k ↔
      c ≤ k ∧ k < c + fuel ∧ trialHit h kl kr s6 s7 xL k ∧
        ∀ j, c ≤ j → j < k → ¬ trialHit h kl kr s6 s7 xL j := by
  intro fuel
  induction fuel with
  | zero =>
    intro c k
    simp only [firstMatch, reduceCtorEq, false_iff]
    rintro ⟨h1, h2, -⟩
    omega
  | succ fuel ih =>
    intro c k
    simp only [firstMatch]
    by_cases hc : f7 (merkleNodeOf (trialY h kl kr s6 s7 c)) = f7 xL
    · rw [if_pos hc]
      constructor
      · intro hk
        obtain rfl := Option.some.inj hk
        exact ⟨le_rfl, by omega, hc, fun j h1 h2 => absurd h2 (by omega)⟩
      · rintro ⟨h1, h2, hk, hmin⟩
        have hkc : k = c := by
          by_contra hne
          exact hmin c le_rfl (by omega) hc
        rw [hkc]
    · rw [if_neg hc, ih (c + 1) k]
      constructor
      · rintro ⟨h1, h2, hk, hmin⟩
        refine ⟨by omega, by omega, hk, fun j hj1 hj2 => ?_⟩
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
        · exact hc
        · exact hmin j hlt hj2
      · rintro ⟨h1, h2, hk, hmin⟩
        have hne : k ≠ c := fun e => hc (e ▸ hk)
        exact ⟨by omega, by omega, hk, fun j hj1 hj2 => hmin j (by omega) hj2⟩

theorem firstMatch_eq_none_iff (h : Hash) (kl kr s6 s7 xL : Node) :
    ∀ fuel c, firstMatch h kl kr s6 s7 xL fuel c = none ↔
      ∀ j, c ≤ j → j < c + fuel → ¬ trialHit h kl kr s6 s7 xL j := by
  intro fuel
  induction fuel with
  | zero =>
    intro c
    simp only [firstMatch, true_iff]
    intro j h1 h2
    exact absurd h2 (by omega)
  | succ fuel ih =>
    intro c
    simp only [firstMatch]
    by_cases hc : f7 (merkleNodeOf (trialY h kl kr s6 s7 c)) = f7 xL
    · rw [if_pos hc]
      constructor
      · intro hn; cases hn
      · intro hall; exact absurd hc (hall c le_rfl (by omega))
    · rw [if_neg hc, ih (c + 1)]
      constructor
      · intro hall j hj1 hj2
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
        · exact hc
        · exact hall j hlt (by omega)
      · intro hall j hj1 hj2
        exact hall j (by omega) (by omega)

theorem trialCount_le (h : Hash) (kl kr s6 s7 xL : Node) :
    ∀ fuel c, trialCount h kl kr s6 s7 xL fuel c ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro c; simp [trialCount]
  | succ fuel ih =>
    intro c
    simp only [trialCount]
    split_ifs
    · omega
    · have := ih (c + 1); omega

/-- On a win at `k`, `k + 1 - c` trials were executed. -/
theorem trialCount_of_some (h : Hash) (kl kr s6 s7 xL : Node) :
    ∀ fuel c k, firstMatch h kl kr s6 s7 xL fuel c = some k →
      trialCount h kl kr s6 s7 xL fuel c = k + 1 - c := by
  intro fuel
  induction fuel with
  | zero => intro c k hk; simp [firstMatch] at hk
  | succ fuel ih =>
    intro c k hk
    rw [firstMatch_succ] at hk
    rw [trialCount_succ]
    by_cases hc : f7 (merkleNodeOf (trialY h kl kr s6 s7 c)) = f7 xL
    · rw [if_pos hc] at hk
      rw [if_pos hc]
      obtain rfl := Option.some.inj hk
      omega
    · rw [if_neg hc] at hk
      rw [if_neg hc, ih (c + 1) k hk]
      have := ((firstMatch_eq_some_iff h kl kr s6 s7 xL fuel (c + 1) k).mp hk).1
      omega

/-- At the cap, all `fuel` trials were executed. -/
theorem trialCount_of_none (h : Hash) (kl kr s6 s7 xL : Node) :
    ∀ fuel c, firstMatch h kl kr s6 s7 xL fuel c = none →
      trialCount h kl kr s6 s7 xL fuel c = fuel := by
  intro fuel
  induction fuel with
  | zero => intro c _; rfl
  | succ fuel ih =>
    intro c hk
    rw [firstMatch_succ] at hk
    rw [trialCount_succ]
    by_cases hc : f7 (merkleNodeOf (trialY h kl kr s6 s7 c)) = f7 xL
    · rw [if_pos hc] at hk
      cases hk
    · rw [if_neg hc] at hk
      rw [if_neg hc, ih (c + 1) hk]

/-- Three compression blocks per executed trial (trial `0` included). -/
theorem compBlocks_matchLoop (h : Hash) (kl kr s6 s7 xL : Node) :
    ∀ fuel c, compBlocks h (matchLoop kl kr s6 s7 xL fuel c) = 3 * trialCount h kl kr s6 s7 xL fuel c := by
  intro fuel
  induction fuel with
  | zero => intro c; simp [matchLoop, trialCount]
  | succ fuel ih =>
    intro c
    rw [matchLoop_succ, compBlocks_bind, compBlocks_hQuery, evalWithAnswerFn_hQuery, compBlocks_bind,
      compBlocks_hQuery, evalWithAnswerFn_hQuery, compBlocks_bind, compBlocks_hQuery, evalWithAnswerFn_hQuery,
      trialY_fold h kl kr s6 s7 c, trialCount_succ, blocks_wireH, blocks_wireH, blocks_wireH]
    by_cases hit : f7 (merkleNodeOf (trialY h kl kr s6 s7 c)) = f7 xL
    · rw [if_pos hit, if_pos hit, compBlocks_pure]
    · rw [if_neg hit, if_neg hit, ih (c + 1)]
      omega

theorem compBlocks_matchLoop_le (h : Hash) (kl kr s6 s7 xL : Node) (fuel c : Nat) :
    compBlocks h (matchLoop kl kr s6 s7 xL fuel c) ≤ 3 * fuel := by
  rw [compBlocks_matchLoop]
  have := trialCount_le h kl kr s6 s7 xL fuel c
  omega


end ShrincsGolfCandidate.Tail7
