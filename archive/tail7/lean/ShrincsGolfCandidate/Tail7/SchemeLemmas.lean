import ShrincsGolfCandidate.Tail7.Scheme

/-!
# Tail7: first lemmas on the ideal programs (package P0)

- Bits: `getLsbD_copy7`, `f7_copy7`, `copy7_eq_self`, `f7_merkleNodeOf`; byte maps: `dropByte_padByte`,
  `padByte_injective`, `padByte_dropByte_iff`.
- (A) Shape: `spineOf_buildL3CacheM` (the built top tree always has the spine shape, with explicit inputs
  `canonSpine`), `trialAt_zero_canon` (trial `0` recomputes the parent's three spine values) and
  `setSpine_trial_zero` (a hit at counter `0` leaves the parent's tree unchanged).
- (B) Top layer: `authClimbM_append`, `topClimb7_eq`, and under a fixed answer function
  `evalWithAnswerFn_topClimb7` / `queryTrace_topClimb7`: the Tail7 climb is the parent's `authClimbM` on the
  auth list whose last element is replaced by `copy7 (merkleNodeOf cur) last` (`completeAuth7`).
- (C) Cost: `compBlocks_matchLoop` (`3` blocks per executed trial), `compBlocks_keygenIdeal7`
  (`392,639 + 3 * trials + [success]`), `compBlocks_verifyIdeal7_le` (verifier blocks unchanged, `2,367`).
- (D) Evaluation: `evalWithAnswerFn_matchLoop` through `firstMatch` (the winning counter), with
  `firstMatch_eq_some_iff` / `firstMatch_eq_none_iff`.
-/

namespace ShrincsGolfCandidate.Tail7

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme

/-! ### Bits: `f7` and `copy7` -/

private theorem testBit_127 (j : Nat) : Nat.testBit 127 j = decide (j < 7) := by
  have h : (127 : Nat) = 2 ^ 7 - 1 := by norm_num
  rw [h, Nat.testBit_two_pow_sub_one]

theorem getLsbD_mask7 (i : Nat) : mask7.getLsbD i = decide (99 ≤ i ∧ i < 106) := by
  unfold mask7
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, testBit_127]
  by_cases h1 : i < 99
  · have h2 : ¬ (99 ≤ i ∧ i < 106) := by omega
    simp [h1, h2]
  · by_cases h3 : i < 106
    · have h4 : 99 ≤ i ∧ i < 106 := ⟨by omega, h3⟩
      have h5 : i < 129 := by omega
      have h6 : i - 99 < 129 := by omega
      have h7 : i - 99 < 7 := by omega
      simp [h1, h4, h5, h6, h7]
    · have h2 : ¬ (99 ≤ i ∧ i < 106) := by omega
      have h7 : ¬ (i - 99 < 7) := by omega
      simp [h2, h7]

/-- Bit `i` of `copy7 src dst`: `src`'s on `99..105`, `dst`'s elsewhere. -/
theorem getLsbD_copy7 (src dst : Node) (i : Nat) :
    (copy7 src dst).getLsbD i = if 99 ≤ i ∧ i < 106 then src.getLsbD i else dst.getLsbD i := by
  unfold copy7
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_mask7]
  by_cases h : 99 ≤ i ∧ i < 106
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

theorem getLsbD_copy7_of_not_mem (src dst : Node) {i : Nat} (hi : ¬ (99 ≤ i ∧ i < 106)) :
    (copy7 src dst).getLsbD i = dst.getLsbD i := by
  rw [getLsbD_copy7, if_neg hi]

theorem copy7_eq_self {src dst : Node} (hf : f7 dst = f7 src) : copy7 src dst = dst := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_copy7]
  split_ifs with hr
  · have hb := congrArg (fun v => v.getLsbD (i - 99)) hf
    simp only [f7, BitVec.getLsbD_extractLsb'] at hb
    rw [show 99 + (i - 99) = i by omega] at hb
    have e2 : i - 99 < 7 := by omega
    simp only [e2, decide_true, Bool.true_and] at hb
    exact hb.symm
  · rfl

/-- A Merkle-type node keeps answer bits `0..119` verbatim. -/
theorem getLsbD_merkleNodeOf_lt (a : BitVec 256) {i : Nat} (hi : i < 120) :
    (merkleNodeOf a).getLsbD i = a.getLsbD i := by
  rw [← BitVec.testBit_toNat, merkleNodeOf_toNat,
    show (a.extractLsb' 0 120).toNat + ((a.extractLsb' 128 64).toNat % 132) * 2 ^ 120 =
      2 ^ 120 * ((a.extractLsb' 128 64).toNat % 132) + (a.extractLsb' 0 120).toNat by ring,
    Nat.testBit_two_pow_mul_add _ (a.extractLsb' 0 120).isLt, if_pos hi, BitVec.testBit_toNat,
    BitVec.getLsbD_extractLsb']
  simp [hi]

/-- The agreed field of a Merkle-type node is answer bits `99..105`. -/
theorem f7_merkleNodeOf (a : BitVec 256) : f7 (merkleNodeOf a) = a.extractLsb' 99 7 := by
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

/-- `padByte (dropByte t) = t` exactly when the top byte (bits `8 * 2887 .. 8 * 2888 - 1`) of `t` is zero. -/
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

/-- The contract's byte view: `dropByte t` is the first `2,887` bytes of `t`. -/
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

/-! ### The spine of a tree -/

theorem spineOf_eq_some {t : MerkleTree} {sp : Spine} (hs : spineOf t = some sp) :
    ∃ v L yv R0 bv R10 av K0 K1,
      t = .node v L (.node yv R0 (.node bv R10 (.node av K0 K1))) ∧
      sp = ⟨merkleNodeOf K0.root, merkleNodeOf K1.root, merkleNodeOf R10.root,
        merkleNodeOf R0.root, merkleNodeOf L.root⟩ := by
  rcases t with v | ⟨v, L, R⟩
  · simp [spineOf] at hs
  rcases R with yv | ⟨yv, R0, R1⟩
  · simp [spineOf] at hs
  rcases R1 with bv | ⟨bv, R10, R11⟩
  · simp [spineOf] at hs
  rcases R11 with av | ⟨av, K0, K1⟩
  · simp [spineOf] at hs
  simp only [spineOf, Option.some.injEq] at hs
  exact ⟨v, L, yv, R0, bv, R10, av, K0, K1, rfl, hs.symm⟩

/-- After the search writes the spine, the root's children are `xL` and `merkleNodeOf y`. -/
theorem setSpine_children {t : MerkleTree} {sp : Spine} (hs : spineOf t = some sp) (a b y : BitVec 256) :
    (setSpine a b y t).leftChild = sp.xL ∧ (setSpine a b y t).rightChild = merkleNodeOf y := by
  obtain ⟨v, L, yv, R0, bv, R10, av, K0, K1, rfl, rfl⟩ := spineOf_eq_some hs
  exact ⟨rfl, rfl⟩

/-- Writing the spine does not change the search's inputs. -/
theorem spineOf_setSpine {t : MerkleTree} {sp : Spine} (hs : spineOf t = some sp) (a b y : BitVec 256) :
    spineOf (setSpine a b y t) = some sp := by
  obtain ⟨v, L, yv, R0, bv, R10, av, K0, K1, rfl, rfl⟩ := spineOf_eq_some hs
  rfl

/-- Writing back the stored spine values is the identity. -/
theorem setSpine_shape (v : BitVec 256) (L : MerkleTree) {R R1 R11 : MerkleTree} {yv bv av : BitVec 256}
    {R0 R10 K0 K1 : MerkleTree} (hR : R = .node yv R0 R1) (hR1 : R1 = .node bv R10 R11)
    (hR11 : R11 = .node av K0 K1) :
    setSpine R11.root R1.root R.root (.node v L R) = .node v L R := by
  subst hR11; subst hR1; subst hR; rfl

/-! ### (A) The built top tree has the spine shape -/

theorem evalWithAnswerFn_buildTreeCacheM_node (h : Hash) (s : BitVec 128) (layer tree n m base bl br : Nat)
    (hm : m = n + 1) (hl : bl = 2 * base) (hr : br = 2 * base + 1) :
    evalWithAnswerFn h (buildTreeCacheM s layer tree m base) =
      .node (h (wireH layer tree base n
          (merkleNodeOf (evalWithAnswerFn h (buildTreeCacheM s layer tree n bl)).root)
          (merkleNodeOf (evalWithAnswerFn h (buildTreeCacheM s layer tree n br)).root)))
        (evalWithAnswerFn h (buildTreeCacheM s layer tree n bl))
        (evalWithAnswerFn h (buildTreeCacheM s layer tree n br)) := by
  subst hm hl hr
  conv_lhs => unfold buildTreeCacheM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]

/-- The subtree of the parent's top tree at recursion height `n` and index `b`, under `h`. -/
def l3Sub (h : Hash) (s : BitVec 128) (n b : Nat) : MerkleTree :=
  evalWithAnswerFn h (buildTreeCacheM s 3 0 n b)

theorem evalWithAnswerFn_buildL3CacheM_eq (h : Hash) (s : BitVec 128) :
    evalWithAnswerFn h (buildL3CacheM s) =
      .node (h (wireH 3 0 0 8 (merkleNodeOf (l3Sub h s 8 0).root) (merkleNodeOf (l3Sub h s 8 1).root)))
        (l3Sub h s 8 0) (l3Sub h s 8 1) :=
  evalWithAnswerFn_buildTreeCacheM_node h s 3 0 8 9 0 0 1 rfl rfl rfl

/-- `R`: the right root child, node `1` at height field `7`. -/
theorem l3Sub_8_1 (h : Hash) (s : BitVec 128) :
    l3Sub h s 8 1 =
      .node (h (wireH 3 0 1 7 (merkleNodeOf (l3Sub h s 7 2).root) (merkleNodeOf (l3Sub h s 7 3).root)))
        (l3Sub h s 7 2) (l3Sub h s 7 3) :=
  evalWithAnswerFn_buildTreeCacheM_node h s 3 0 7 8 1 2 3 rfl rfl rfl

/-- `R1`: node `3` at height field `6`. -/
theorem l3Sub_7_3 (h : Hash) (s : BitVec 128) :
    l3Sub h s 7 3 =
      .node (h (wireH 3 0 3 6 (merkleNodeOf (l3Sub h s 6 6).root) (merkleNodeOf (l3Sub h s 6 7).root)))
        (l3Sub h s 6 6) (l3Sub h s 6 7) :=
  evalWithAnswerFn_buildTreeCacheM_node h s 3 0 6 7 3 6 7 rfl rfl rfl

/-- `R11`, the handle: node `7` at height field `5` (leaves `448..511`). -/
theorem l3Sub_6_7 (h : Hash) (s : BitVec 128) :
    l3Sub h s 6 7 =
      .node (h (wireH 3 0 7 5 (merkleNodeOf (l3Sub h s 5 14).root) (merkleNodeOf (l3Sub h s 5 15).root)))
        (l3Sub h s 5 14) (l3Sub h s 5 15) :=
  evalWithAnswerFn_buildTreeCacheM_node h s 3 0 5 6 7 14 15 rfl rfl rfl

/-- The search inputs read from the parent's top tree under `h`. -/
def canonSpine (h : Hash) (s : BitVec 128) : Spine :=
  ⟨merkleNodeOf (l3Sub h s 5 14).root, merkleNodeOf (l3Sub h s 5 15).root,
    merkleNodeOf (l3Sub h s 6 6).root, merkleNodeOf (l3Sub h s 7 2).root,
    merkleNodeOf (l3Sub h s 8 0).root⟩

/-- (A) For every answer function the built top tree has the spine shape. -/
theorem spineOf_buildL3CacheM (h : Hash) (s : BitVec 128) :
    spineOf (evalWithAnswerFn h (buildL3CacheM s)) = some (canonSpine h s) := by
  rw [evalWithAnswerFn_buildL3CacheM_eq, l3Sub_8_1, l3Sub_7_3, l3Sub_6_7]
  rfl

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

/-- (D) The winning counter: the first `c' ∈ [c, c + fuel)` whose trial succeeds. -/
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

/-- (D) The loop returns the three answers of the winning trial, or `none` if no trial in range wins. -/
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

/-- (C) Three compression blocks per executed trial. -/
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

/-- (C) Through the winning counter: `3 * (k + 1 - c)` blocks on a win at `k`. -/
theorem compBlocks_matchLoop_of_some (h : Hash) (kl kr s6 s7 xL : Node) {fuel c k : Nat}
    (hk : firstMatch h kl kr s6 s7 xL fuel c = some k) :
    compBlocks h (matchLoop kl kr s6 s7 xL fuel c) = 3 * (k + 1 - c) := by
  rw [compBlocks_matchLoop, trialCount_of_some h kl kr s6 s7 xL fuel c k hk]

/-- (C) At the cap: `3 * fuel` blocks. -/
theorem compBlocks_matchLoop_of_none (h : Hash) (kl kr s6 s7 xL : Node) {fuel c : Nat}
    (hk : firstMatch h kl kr s6 s7 xL fuel c = none) :
    compBlocks h (matchLoop kl kr s6 s7 xL fuel c) = 3 * fuel := by
  rw [compBlocks_matchLoop, trialCount_of_none h kl kr s6 s7 xL fuel c hk]

theorem compBlocks_matchLoop_le (h : Hash) (kl kr s6 s7 xL : Node) (fuel c : Nat) :
    compBlocks h (matchLoop kl kr s6 s7 xL fuel c) ≤ 3 * fuel := by
  rw [compBlocks_matchLoop]
  have := trialCount_le h kl kr s6 s7 xL fuel c
  omega

theorem evalWithAnswerFn_matchSearch (h : Hash) (t : MerkleTree) :
    evalWithAnswerFn h (matchSearch t) =
      match spineOf t with
      | none => none
      | some sp => (firstMatch h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0).map
          (fun k => setSpine (trialA h sp.kl sp.kr k) (trialB h sp.kl sp.kr sp.s6 k)
            (trialY h sp.kl sp.kr sp.s6 sp.s7 k) t) := by
  unfold matchSearch
  cases hs : spineOf t with
  | none => rfl
  | some sp =>
    dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_matchLoop]
    cases firstMatch h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0 <;> rfl

theorem evalWithAnswerFn_matchSearch_of_some (h : Hash) {t : MerkleTree} {sp : Spine}
    (hs : spineOf t = some sp) :
    evalWithAnswerFn h (matchSearch t) =
      (firstMatch h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0).map
        (fun k => setSpine (trialA h sp.kl sp.kr k) (trialB h sp.kl sp.kr sp.s6 k)
          (trialY h sp.kl sp.kr sp.s6 sp.s7 k) t) := by
  simp only [evalWithAnswerFn_matchSearch, hs]

theorem compBlocks_matchSearch_of_some (h : Hash) {t : MerkleTree} {sp : Spine} (hs : spineOf t = some sp) :
    compBlocks h (matchSearch t) = 3 * trialCount h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0 := by
  unfold matchSearch
  rw [hs]
  dsimp only
  rw [compBlocks_bind, compBlocks_matchLoop]
  split <;> simp only [compBlocks_pure, Nat.add_zero]

theorem matchSearch_of_none {t : MerkleTree} (hs : spineOf t = none) : matchSearch t = pure none := by
  unfold matchSearch
  rw [hs]

/-- (A) Trial `0` recomputes the parent's handle, `R1` and `R` values. -/
theorem trialAt_zero_canon (h : Hash) (s : BitVec 128) :
    trialA h (canonSpine h s).kl (canonSpine h s).kr 0 = (l3Sub h s 6 7).root ∧
    trialB h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 0 = (l3Sub h s 7 3).root ∧
    trialY h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7 0 =
      (l3Sub h s 8 1).root := by
  have hA : trialA h (canonSpine h s).kl (canonSpine h s).kr 0 = (l3Sub h s 6 7).root := by
    rw [l3Sub_6_7]; rfl
  have hB : trialB h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 0 =
      (l3Sub h s 7 3).root := by
    unfold trialB; rw [hA, l3Sub_7_3]; rfl
  have hY : trialY h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7 0 =
      (l3Sub h s 8 1).root := by
    unfold trialY; rw [hB, l3Sub_8_1]; rfl
  exact ⟨hA, hB, hY⟩

/-- (A) A hit at counter `0` writes back the parent's own values: the searched tree is the parent's. -/
theorem setSpine_trial_zero (h : Hash) (s : BitVec 128) :
    setSpine (trialA h (canonSpine h s).kl (canonSpine h s).kr 0)
        (trialB h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 0)
        (trialY h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7 0)
        (evalWithAnswerFn h (buildL3CacheM s)) =
      evalWithAnswerFn h (buildL3CacheM s) := by
  obtain ⟨hA, hB, hY⟩ := trialAt_zero_canon h s
  rw [hA, hB, hY, evalWithAnswerFn_buildL3CacheM_eq]
  exact setSpine_shape _ _ (l3Sub_8_1 h s) (l3Sub_7_3 h s) (l3Sub_6_7 h s)

/-! ### Key generation under a fixed answer function -/

theorem evalWithAnswerFn_keygenIdeal7 (h : Hash) (sk : SecretKey) {sp : Spine}
    (hsp : spineOf (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))) = some sp) :
    evalWithAnswerFn h (keygenIdeal7 sk) =
      (firstMatch h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0).map
        (fun k => pkRootOf (h (wireH 3 0 0 8 sp.xL (merkleNodeOf (trialY h sp.kl sp.kr sp.s6 sp.s7 k))))) := by
  unfold keygenIdeal7
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_matchSearch, hsp]
  cases hf : firstMatch h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0 with
  | none => rfl
  | some k =>
    obtain ⟨hl, hr⟩ := setSpine_children hsp (trialA h sp.kl sp.kr k) (trialB h sp.kl sp.kr sp.s6 k)
      (trialY h sp.kl sp.kr sp.s6 sp.s7 k)
    simp only [Option.map_some, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure,
      hl, hr]

/-- (C) A win at counter `k`: `392,639 + 3 * (k + 1) + 1` blocks. -/
theorem compBlocks_keygenIdeal7_of_some (h : Hash) (sk : SecretKey) {sp : Spine}
    (hsp : spineOf (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))) = some sp) {k : Nat}
    (hk : firstMatch h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0 = some k) :
    compBlocks h (keygenIdeal7 sk) = KEYGEN_PAD_BLOCKS + 3 * (k + 1) + 1 := by
  have hT : trialCount h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0 = k + 1 := by
    rw [trialCount_of_some h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0 k hk]; omega
  unfold keygenIdeal7
  rw [compBlocks_bind, compBlocks_buildL3CacheM, compBlocks_bind, compBlocks_matchSearch_of_some h hsp,
    evalWithAnswerFn_matchSearch_of_some h hsp, hk, hT]
  simp only [Option.map_some, compBlocks_bind, compBlocks_hQuery, blocks_wireH, compBlocks_pure]
  omega

/-- (C) At the cap: `392,639 + 3 * 12,288` blocks. -/
theorem compBlocks_keygenIdeal7_of_none (h : Hash) (sk : SecretKey) {sp : Spine}
    (hsp : spineOf (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))) = some sp)
    (hk : firstMatch h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0 = none) :
    compBlocks h (keygenIdeal7 sk) = KEYGEN_PAD_BLOCKS + 3 * SEARCH_CAP := by
  have hT : trialCount h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0 = SEARCH_CAP :=
    trialCount_of_none h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0 hk
  unfold keygenIdeal7
  rw [compBlocks_bind, compBlocks_buildL3CacheM, compBlocks_bind, compBlocks_matchSearch_of_some h hsp,
    evalWithAnswerFn_matchSearch_of_some h hsp, hk, hT]
  simp only [Option.map_none, compBlocks_pure]
  omega

/-- (C) Key generation costs the parent's `392,639` blocks, `3` per executed trial, and `1` for the root
    hash on success. -/
theorem compBlocks_keygenIdeal7 (h : Hash) (sk : SecretKey) {sp : Spine}
    (hsp : spineOf (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))) = some sp) :
    compBlocks h (keygenIdeal7 sk) =
      KEYGEN_PAD_BLOCKS + 3 * trialCount h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0 +
        (if (firstMatch h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0).isSome then 1 else 0) := by
  cases hf : firstMatch h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0 with
  | none =>
    rw [compBlocks_keygenIdeal7_of_none h sk hsp hf,
      trialCount_of_none h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0 hf]
    simp
  | some k =>
    rw [compBlocks_keygenIdeal7_of_some h sk hsp hf,
      trialCount_of_some h sp.kl sp.kr sp.s6 sp.s7 sp.xL SEARCH_CAP 0 k hf]
    simp

/-- (C) Worst case `392,639 + 3 * 12,288 + 1 = 429,504` blocks (a win at the last counter). -/
theorem compBlocks_keygenIdeal7_le (h : Hash) (sk : SecretKey) :
    compBlocks h (keygenIdeal7 sk) ≤ KEYGEN_PAD_BLOCKS + 3 * SEARCH_CAP + 1 := by
  have hsp := spineOf_buildL3CacheM h (skSeedOf sk)
  cases hf : firstMatch h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr
      (canonSpine h (skSeedOf sk)).s6 (canonSpine h (skSeedOf sk)).s7 (canonSpine h (skSeedOf sk)).xL
      SEARCH_CAP 0 with
  | none => rw [compBlocks_keygenIdeal7_of_none h sk hsp hf]; omega
  | some k =>
    rw [compBlocks_keygenIdeal7_of_some h sk hsp hf]
    have := ((firstMatch_eq_some_iff h _ _ _ _ _ SEARCH_CAP 0 k).mp hf).2.1
    omega

/-! ### (B) The top layer of the verifier -/

theorem authClimbM_append (layer tree : Nat) :
    ∀ (xs ys : List Node) (lvl idx : Nat) (cur : BitVec 256),
      authClimbM layer tree lvl idx (xs ++ ys) cur =
        (authClimbM layer tree lvl idx xs cur >>= fun c =>
          authClimbM layer tree (lvl + xs.length) (idx / 2 ^ xs.length) ys c) := by
  intro xs
  induction xs with
  | nil => intro ys lvl idx cur; simp [authClimbM]
  | cons sib rest ih =>
    intro ys lvl idx cur
    simp only [List.cons_append, authClimbM, bind_assoc, List.length_cons]
    congr 1
    funext ans
    rw [ih ys (lvl + 1) (idx / 2) ans, Nat.div_div_eq_div_mul,
      show lvl + 1 + rest.length = lvl + (rest.length + 1) by omega,
      show 2 * 2 ^ rest.length = 2 ^ (rest.length + 1) by rw [pow_succ]; ring]

theorem authClimbM_singleton (layer tree lvl idx : Nat) (x : Node) (cur : BitVec 256) :
    authClimbM layer tree lvl idx [x] cur =
      hQuery (wireH layer tree (idx / 2) lvl (if idx % 2 = 0 then merkleNodeOf cur else x)
        (if idx % 2 = 0 then x else merkleNodeOf cur)) := by
  simp [authClimbM]

/-- `topClimb7` is the parent's climb over the first `hl - 1` siblings followed by one more parent climb
    step whose sibling is the last one completed by `copy7`. -/
theorem topClimb7_eq (l tree leaf : Nat) (auth : List Node) (leafAns : BitVec 256) :
    topClimb7 l tree leaf auth leafAns =
      (authClimbM l tree 0 leaf (auth.take (htHeight l - 1)) leafAns >>= fun cur =>
        authClimbM l tree (htHeight l - 1) (leaf / 2 ^ (htHeight l - 1))
          [copy7 (merkleNodeOf cur) (auth.getD (htHeight l - 1) 0)] cur) := by
  unfold topClimb7
  simp only [authClimbM_singleton]

/-- Under `h`, the auth list the parent's climb would need: the first `hl - 1` siblings, then the last
    sibling with bits `99..105` copied from the computed on-path child. -/
def completeAuth7 (h : Hash) (l tree leaf : Nat) (auth : List Node) (leafAns : BitVec 256) : List Node :=
  auth.take (htHeight l - 1) ++
    [copy7 (merkleNodeOf (evalWithAnswerFn h (authClimbM l tree 0 leaf (auth.take (htHeight l - 1)) leafAns)))
      (auth.getD (htHeight l - 1) 0)]

theorem length_completeAuth7 (h : Hash) (l tree leaf : Nat) (auth : List Node) (leafAns : BitVec 256)
    (hlen : auth.length = htHeight l) :
    (completeAuth7 h l tree leaf auth leafAns).length = htHeight l := by
  have hpos : 1 ≤ htHeight l := by unfold htHeight; split <;> omega
  simp only [completeAuth7, List.length_append, List.length_take, List.length_singleton, hlen]
  omega

/-- (B) Under `h`, the Tail7 top climb returns what the parent's climb returns on the completed list. -/
theorem evalWithAnswerFn_topClimb7 (h : Hash) (l tree leaf : Nat) (auth : List Node) (leafAns : BitVec 256)
    (hlen : htHeight l - 1 ≤ auth.length) :
    evalWithAnswerFn h (topClimb7 l tree leaf auth leafAns) =
      evalWithAnswerFn h (authClimbM l tree 0 leaf (completeAuth7 h l tree leaf auth leafAns) leafAns) := by
  have htake : (auth.take (htHeight l - 1)).length = htHeight l - 1 := by
    rw [List.length_take]; exact Nat.min_eq_left hlen
  rw [topClimb7_eq, completeAuth7, authClimbM_append, evalWithAnswerFn_bind, evalWithAnswerFn_bind, htake,
    Nat.zero_add]

/-- (B) Under `h`, the Tail7 top climb issues exactly the queries of the parent's climb on the completed
    list, in the same order. -/
theorem queryTrace_topClimb7 (h : Hash) (l tree leaf : Nat) (auth : List Node) (leafAns : BitVec 256)
    (hlen : htHeight l - 1 ≤ auth.length) :
    queryTrace h (topClimb7 l tree leaf auth leafAns) =
      queryTrace h (authClimbM l tree 0 leaf (completeAuth7 h l tree leaf auth leafAns) leafAns) := by
  have htake : (auth.take (htHeight l - 1)).length = htHeight l - 1 := by
    rw [List.length_take]; exact Nat.min_eq_left hlen
  rw [topClimb7_eq, completeAuth7, authClimbM_append, queryTrace_bind, queryTrace_bind, htake, Nat.zero_add]

theorem compBlocks_topClimb7 (h : Hash) (l tree leaf : Nat) (auth : List Node) (leafAns : BitVec 256) :
    compBlocks h (topClimb7 l tree leaf auth leafAns) = min (htHeight l - 1) auth.length + 1 := by
  rw [topClimb7_eq, compBlocks_bind, compBlocks_authClimbM, compBlocks_authClimbM, List.length_take,
    List.length_singleton]

/-- (B) The top-layer branch of `verifyHtLoop7` against the parent's branch on the completed list. -/
theorem evalWithAnswerFn_topBranch7 (h : Hash) (l tree leaf : Nat) (auth : List Node) (leafAns : BitVec 256)
    (hlen : htHeight l - 1 ≤ auth.length) :
    evalWithAnswerFn h (topClimb7 l tree leaf auth leafAns >>= fun top => pure (some top)) =
      evalWithAnswerFn h (authClimbM l tree 0 leaf (completeAuth7 h l tree leaf auth leafAns) leafAns >>=
        fun top => pure (some top)) := by
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_topClimb7 h l tree leaf auth leafAns hlen]

theorem queryTrace_topBranch7 (h : Hash) (l tree leaf : Nat) (auth : List Node) (leafAns : BitVec 256)
    (hlen : htHeight l - 1 ≤ auth.length) :
    queryTrace h (topClimb7 l tree leaf auth leafAns >>= fun top => pure (some top)) =
      queryTrace h (authClimbM l tree 0 leaf (completeAuth7 h l tree leaf auth leafAns) leafAns >>=
        fun top => pure (some top)) := by
  rw [queryTrace_bind, queryTrace_bind, evalWithAnswerFn_topClimb7 h l tree leaf auth leafAns hlen,
    queryTrace_topClimb7 h l tree leaf auth leafAns hlen]

/-! ### (C) Verifier blocks: unchanged -/

theorem compBlocks_verifyHtLoop7_le (h : Hash) (p : ParsedSig) :
    ∀ rem remPos cur, rem ≤ D_LAYERS →
      compBlocks h (verifyHtLoop7 p rem remPos cur) ≤ htVerBound rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [verifyHtLoop7, htVerBound]
  | succ rem ih =>
    intro remPos cur hrem
    have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by unfold D_LAYERS at hrem; omega
    simp only [verifyHtLoop7]
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHWots, evalWithAnswerFn_hQuery]
    split
    · simp only [compBlocks_pure]; rcases hcases with rfl | rfl | rfl | rfl <;> decide
    · rename_i vHt carry hw
      split
      · simp only [compBlocks_pure]; rcases hcases with rfl | rfl | rfl | rfl <;> decide
      · rename_i auth0 ha0
        have hlenA : (auth0 :: (htAuthOf p (D_LAYERS - (rem + 1))).tail).length =
            htHeight (D_LAYERS - (rem + 1)) := by
          simp only [List.length_cons, List.length_tail, length_htAuthOf]
          rcases hcases with rfl | rfl | rfl | rfl <;> decide
        rw [compBlocks_bind, compBlocks_verifyLeafM,
          length_reconstructWotsChains _ _ _ (length_htOthersOf p _),
          htVf_sum (decodeHWotsCarry_valid hw)]
        split
        · rename_i hm
          rw [compBlocks_bind, compBlocks_authClimbM, List.length_take, hlenA]
          have key : ∀ x, x ≤ htVerBound rem →
              1 + (htV (D_LAYERS - (rem + 1)) + htWotsLeafBlocks (D_LAYERS - (rem + 1)) +
                (min (htHeight (D_LAYERS - (rem + 1)) - 1) (htHeight (D_LAYERS - (rem + 1))) + x)) ≤
                htVerBound (rem + 1) := by
            intro x hx
            rcases hcases with rfl | rfl | rfl | rfl <;>
              simp_all [htMerged, D_LAYERS, htV, htWotsLeafBlocks, htHeight, htVerBound] <;> omega
          exact key _ (ih _ _ (by omega))
        · rename_i hm
          rw [compBlocks_bind, compBlocks_topClimb7, hlenA, compBlocks_pure]
          rcases hcases with rfl | rfl | rfl | rfl <;> simp_all [htMerged, D_LAYERS]
          decide

/-- (C) Verification stays within the parent's `2,367` blocks. -/
theorem compBlocks_verifyIdeal7_le (h : Hash) (input : Message × PublicKey × Bytes S7_BYTES) :
    compBlocks h (verifyIdeal7 input) ≤ VERIFY_MAX_BLOCKS := by
  rcases input with ⟨msg, pk, sig⟩
  unfold verifyIdeal7
  dsimp only
  cases hdec : decodeSig (padByte sig) with
  | none => dsimp only; simp
  | some p =>
    dsimp only
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHMsg, evalWithAnswerFn_hQuery]
    cases hd : decodeHMsgCarry (h (wireHMsg p.r msg)) with
    | none => simp [VERIFY_MAX_BLOCKS]
    | some pair =>
      rcases pair with ⟨gd, carryMsg⟩
      dsimp only
      cases ha38 : auth38Reconstruct (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) carryMsg with
      | none => simp [VERIFY_MAX_BLOCKS]
      | some a38 =>
        dsimp only
        rw [compBlocks_bind, compBlocks_bgsVerifyFtsM, compBlocks_bind]
        have hht4 := compBlocks_verifyHtLoop7_le h (withAuth38 p a38) D_LAYERS gd.pos.toNat
          (evalWithAnswerFn h (bgsVerifyFtsM gd (bgsNodesOf (withAuth38 p a38)))) le_rfl
        simp only [D_LAYERS, BGS_VERIFY_BLOCKS, VERIFY_MAX_BLOCKS, htVerBound] at hht4 ⊢
        split
        · simp only [compBlocks_pure]; omega
        · split <;> simp only [compBlocks_pure] <;> omega

/-- The verifier's block ceiling at `S = 2,887`: `5024 * 2367 ≤ 4121 * 2887`. -/
theorem verify_blocks_le7 :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_BLOCKS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * S7_BYTES := by decide

/-! ### Axioms -/

#print axioms f7_copy7
#print axioms copy7_eq_self
#print axioms f7_merkleNodeOf
#print axioms padByte_dropByte_iff
#print axioms padByte_injective
#print axioms bytes_padByte
#print axioms bytes_dropByte
#print axioms spineOf_buildL3CacheM
#print axioms setSpine_trial_zero
#print axioms evalWithAnswerFn_matchLoop
#print axioms firstMatch_eq_some_iff
#print axioms firstMatch_eq_none_iff
#print axioms compBlocks_matchLoop
#print axioms compBlocks_keygenIdeal7
#print axioms compBlocks_keygenIdeal7_le
#print axioms compBlocks_matchLoop_of_some
#print axioms compBlocks_matchLoop_of_none
#print axioms trialCount_of_some
#print axioms trialAt_zero_canon
#print axioms compBlocks_keygenIdeal7_of_some
#print axioms compBlocks_keygenIdeal7_of_none
#print axioms evalWithAnswerFn_keygenIdeal7
#print axioms evalWithAnswerFn_topClimb7
#print axioms queryTrace_topClimb7
#print axioms evalWithAnswerFn_topBranch7
#print axioms queryTrace_topBranch7
#print axioms compBlocks_verifyIdeal7_le

end ShrincsGolfCandidate.Tail7
