import ShrincsGolfCandidate.Tail7.Security.Weight
import ShrincsGolfCandidate.Bgs4.BudgetsQueries
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable

/-!
# Tail7 security, package `Static` (part 1): the query swap and the `NoHandle` device

`tail7/SECURITY-ROUTE.md`, section 2. Everything here is for a fixed oracle.

* Header arithmetic: `handleHdr_wireCircuit`, `handleHdr_wireH`, and `¬ HandleHdr` for every other frame
  constructor of the parent (`not_handleHdr_*`).
* Word surgery on `setWord1`, the involution `swapQ_swapQ` (no hypothesis on `c` is needed), and the action of
  `swapQ c` on the handle frames (`swapQ_wireH_zero`, `swapQ_wireH_self`, `swapQ_wireH_other`).
* `NoHandle oa`: the parent's `OnlyQueries` (`BudgetsInfra.lean`) with the predicate `¬ HandleHdr`, and the
  transfer of a `NoHandle` computation's value, call count, block count and trace across `swapHash`.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind
  onlyQueries_mono evalWithAnswerFn_congr_of_onlyQueries)
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (calls calls_bind calls_hQuery calls_pure)
open ShrincsGolfCandidate.Tail7

/-! ## 1 · Header arithmetic -/

theorem packHdr0_toNat (t k l i j s m : Nat) :
    (packHdr0 t k l i j s m).toNat =
      t % 256 + 256 * (k % 16 + 16 * (l % 16 + 16 * (i % 4096 + 4096 * (j % 32 + 32 *
        (s % 128 + 128 * (m % 16777216)))))) := by
  simp only [packHdr0, BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-- The five header fields of `packHdr0`, read back. -/
theorem packHdr0_fields (t k l i j s m : Nat) :
    (packHdr0 t k l i j s m).toNat % 256 = t % 256 ∧
    (packHdr0 t k l i j s m).toNat / 256 % 16 = k % 16 ∧
    (packHdr0 t k l i j s m).toNat / 4096 % 16 = l % 16 ∧
    (packHdr0 t k l i j s m).toNat / 65536 % 4096 = i % 4096 ∧
    (packHdr0 t k l i j s m).toNat / 268435456 % 32 = j % 32 := by
  rw [packHdr0_toNat]
  have hA := Nat.mod_lt t (show 0 < 256 by norm_num)
  have hB := Nat.mod_lt k (show 0 < 16 by norm_num)
  have hC := Nat.mod_lt l (show 0 < 16 by norm_num)
  have hD := Nat.mod_lt i (show 0 < 4096 by norm_num)
  have hE := Nat.mod_lt j (show 0 < 32 by norm_num)
  generalize s % 128 + 128 * (m % 16777216) = X
  generalize t % 256 = A at hA ⊢
  generalize k % 16 = B at hB ⊢
  generalize l % 16 = C at hC ⊢
  generalize i % 4096 = D at hD ⊢
  generalize j % 32 = E at hE ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem unpackWord_wireCircuit_zero (b : Nat) (hb : 1 ≤ b) (kind layer w1 i1 i2 st : Nat) (ns : List Node) :
    unpackWord (wireCircuit b hb kind layer w1 i1 i2 st ns).2 0 =
      packHdr0 TAG_CIRCUIT kind layer i1 i2 st (hiMaskOf ns) := by
  unfold wireCircuit
  rw [query_word b hb _ (by omega)]
  simp

/-- `HandleHdr` read off a header word built by `packHdr0`. -/
theorem handleHdr_iff_of_word0 {q : Query} {t k l i j s m : Nat} (hq : unpackWord q.2 0 = packHdr0 t k l i j s m) :
    HandleHdr q ↔ t % 256 = TAG_CIRCUIT ∧ k % 16 = KIND_H_HT ∧ l % 16 = 3 ∧ i % 4096 = 7 ∧ j % 32 = 5 := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := packHdr0_fields t k l i j s m
  simp only [HandleHdr, hq, Nat.reducePow, f1, f2, f3, f4, f5]

/-- A circuit frame has the handle's header iff its kind, layer, node index and height field are the handle's. -/
theorem handleHdr_wireCircuit (b : Nat) (hb : 1 ≤ b) (kind layer w1 i1 i2 st : Nat) (ns : List Node) :
    HandleHdr (wireCircuit b hb kind layer w1 i1 i2 st ns) ↔
      kind % 16 = KIND_H_HT ∧ layer % 16 = 3 ∧ i1 % 4096 = 7 ∧ i2 % 32 = 5 := by
  rw [handleHdr_iff_of_word0 (unpackWord_wireCircuit_zero b hb kind layer w1 i1 i2 st ns)]
  simp [TAG_CIRCUIT]

/-- Item 1: a node frame has the handle's header iff it sits at layer `3`, node index `7`, height field `5`
    (fields read modulo their widths); the tree word and the payload are free. -/
theorem handleHdr_wireH (l t i ht : Nat) (a b : Node) :
    HandleHdr (wireH l t i ht a b) ↔ l % 16 = 3 ∧ i % 4096 = 7 ∧ ht % 32 = 5 := by
  unfold wireH
  rw [handleHdr_wireCircuit]
  simp [KIND_H_HT]

theorem queryTag_eq_word0 (q : Query) : queryTag q = (unpackWord q.2 0).toNat % 256 := by
  simp only [queryTag, unpackWord, BitVec.extractLsb'_toNat, Nat.mul_zero, Nat.shiftRight_zero,
    Nat.reducePow]
  omega

/-- Every non-circuit frame (tags `1..4`) lacks the handle's header. -/
theorem not_handleHdr_of_queryTag {q : Query} (hq : queryTag q ≠ TAG_CIRCUIT) : ¬ HandleHdr q := by
  intro hH
  apply hq
  rw [queryTag_eq_word0]
  simp only [HandleHdr] at hH
  exact hH.1

theorem not_handleHdr_wirePrf (isBgs : Bool) (l w1 i1 i2 : Nat) (sk : BitVec 128) :
    ¬ HandleHdr (wirePrf isBgs l w1 i1 i2 sk) :=
  not_handleHdr_of_queryTag (by rw [queryTag_wirePrf]; decide)

theorem not_handleHdr_wirePrfHt (l t lf p : Nat) (sk : BitVec 128) : ¬ HandleHdr (wirePrfHt l t lf p sk) :=
  not_handleHdr_of_queryTag (by rw [queryTag_wirePrfHt]; decide)

theorem not_handleHdr_wireBgsPrf (pos bkt l own p : Nat) (sk : BitVec 128) :
    ¬ HandleHdr (wireBgsPrf pos bkt l own p sk) :=
  not_handleHdr_of_queryTag (by rw [queryTag_wireBgsPrf]; decide)

theorem not_handleHdr_wirePrfMsg (sk : BitVec 128) (m : Message) : ¬ HandleHdr (wirePrfMsg sk m) :=
  not_handleHdr_of_queryTag (by rw [queryTag_wirePrfMsg]; decide)

theorem not_handleHdr_wireHMsg (r : RVal) (m : Message) : ¬ HandleHdr (wireHMsg r m) :=
  not_handleHdr_of_queryTag (by rw [queryTag_wireHMsg]; decide)

theorem not_handleHdr_wireHWots (l t lf c : Nat) (a b : Node) : ¬ HandleHdr (wireHWots l t lf c a b) :=
  not_handleHdr_of_queryTag (by rw [queryTag_wireHWots]; decide)

theorem not_handleHdr_wireF (l t lf ch st : Nat) (nd : Node) : ¬ HandleHdr (wireF l t lf ch st nd) := by
  unfold wireF; rw [handleHdr_wireCircuit]; simp [KIND_F_HT, KIND_H_HT]

theorem not_handleHdr_wireWotsLeaf (l t lf : Nat) (es : List Node) : ¬ HandleHdr (wireWotsLeaf l t lf es) := by
  unfold wireWotsLeaf; rw [handleHdr_wireCircuit]; simp [KIND_WOTS_LEAF, KIND_H_HT]

theorem not_handleHdr_wireBgsGuard (pos bkt l own d idx st : Nat) (nd : Node) :
    ¬ HandleHdr (wireBgsGuard pos bkt l own d idx st nd) := by
  unfold wireBgsGuard; rw [handleHdr_wireCircuit]; simp [KIND_BGS_GUARD, KIND_H_HT]

theorem not_handleHdr_wireBgsLeaf (pos bkt l own lf : Nat) (g : Node) (nr : Option Node) :
    ¬ HandleHdr (wireBgsLeaf pos bkt l own lf g nr) := by
  unfold wireBgsLeaf; rw [handleHdr_wireCircuit]; simp [KIND_BGS_LEAF, KIND_H_HT]

theorem not_handleHdr_wireBgsNode (pos bkt l own d idx : Nat) (a b : Node) :
    ¬ HandleHdr (wireBgsNode pos bkt l own d idx a b) := by
  unfold wireBgsNode; rw [handleHdr_wireCircuit]; simp [KIND_BGS_NODE, KIND_H_HT]

theorem not_handleHdr_wireBgsMerkle (pos bkt ht idx : Nat) (a b : Node) :
    ¬ HandleHdr (wireBgsMerkle pos bkt ht idx a b) := by
  unfold wireBgsMerkle; rw [handleHdr_wireCircuit]; simp [KIND_BGS_MERKLE, KIND_H_HT]

/-- A node frame off the handle position (layer, node index or height field differ). -/
theorem not_handleHdr_wireH {l t i ht : Nat} {a b : Node} (hne : ¬ (l % 16 = 3 ∧ i % 4096 = 7 ∧ ht % 32 = 5)) :
    ¬ HandleHdr (wireH l t i ht a b) := fun hh => hne ((handleHdr_wireH l t i ht a b).1 hh)

/-! ## 2 · Word surgery on `setWord1` -/

theorem setWord1_fst (q : Query) (w : BitVec 64) : (setWord1 q w).1 = q.1 := rfl

theorem getLsbD_setWord1 (q : Query) (w : BitVec 64) (i : Nat) :
    (setWord1 q w).2.getLsbD i = if 64 ≤ i ∧ i < 128 then w.getLsbD (i - 64) else q.2.getLsbD i := by
  rcases q with ⟨n, v⟩
  by_cases hiW : i < 8 * (64 * (n + 1))
  · simp only [setWord1, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, BitVec.getLsbD_setWidth, Nat.testBit_two_pow_sub_one]
    by_cases h64 : i < 64
    · have hn : ¬ (64 ≤ i ∧ i < 128) := by omega
      simp [h64, hn, hiW]
    · by_cases h128 : i < 128
      · have hin : 64 ≤ i ∧ i < 128 := ⟨by omega, h128⟩
        have h1 : i - 64 < 64 := by omega
        have h2 : i - 64 < 8 * (64 * (n + 1)) := by omega
        simp [h64, hin, hiW, h1, h2]
      · have hout : ¬ (64 ≤ i ∧ i < 128) := by omega
        have h1 : ¬ (i - 64 < 64) := by omega
        rw [BitVec.getLsbD_of_ge w (i - 64) (by omega)]
        simp [h64, hout, h1, hiW]
  · have hout : ¬ (64 ≤ i ∧ i < 128) := by omega
    rw [if_neg hout, BitVec.getLsbD_of_ge v i (by omega)]
    exact BitVec.getLsbD_of_ge _ i (by change 8 * (64 * (n + 1)) ≤ i; omega)

theorem unpackWord_setWord1 (q : Query) (w : BitVec 64) (j : Nat) :
    unpackWord (setWord1 q w).2 j = if j = 1 then w else unpackWord q.2 j := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  by_cases hj : j = 1
  · subst hj
    rw [if_pos rfl]
    simp only [unpackWord, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
    rw [getLsbD_setWord1, if_pos (by omega)]
    congr 1
    omega
  · rw [if_neg hj]
    simp only [unpackWord, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
    rw [getLsbD_setWord1, if_neg (by omega)]

/-- Two queries with the same block count and the same 64-bit words are equal. -/
theorem query_ext_words {q r : Query} (h1 : q.1 = r.1)
    (hw : ∀ j, j < 8 * (q.1 + 1) → unpackWord q.2 j = unpackWord r.2 j) : q = r := by
  rcases q with ⟨n, v⟩
  rcases r with ⟨m, u⟩
  dsimp only at h1
  subst h1
  have hvu : v = u := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hj : i / 64 < 8 * (n + 1) := by omega
    have := congrArg (fun x : BitVec 64 => x.getLsbD (i % 64)) (hw (i / 64) hj)
    simp only [unpackWord, BitVec.getLsbD_extractLsb', Nat.mod_lt i (by norm_num : 64 > 0), decide_true,
      Bool.true_and] at this
    rwa [Nat.div_add_mod] at this
  subst hvu
  rfl

theorem setWord1_setWord1 (q : Query) (w w' : BitVec 64) : setWord1 (setWord1 q w) w' = setWord1 q w' := by
  apply query_ext_words
  · rw [setWord1_fst, setWord1_fst, setWord1_fst]
  intro j _
  rw [unpackWord_setWord1, unpackWord_setWord1, unpackWord_setWord1]
  split_ifs <;> rfl

theorem setWord1_word1 (q : Query) : setWord1 q (word1 q) = q := by
  apply query_ext_words
  · rw [setWord1_fst]
  intro j _
  rw [unpackWord_setWord1]
  split_ifs with hj
  · subst hj; rfl
  · rfl

theorem word1_setWord1 (q : Query) (w : BitVec 64) : word1 (setWord1 q w) = w := by
  unfold word1
  rw [unpackWord_setWord1, if_pos rfl]

theorem handleHdr_setWord1 (q : Query) (w : BitVec 64) : HandleHdr (setWord1 q w) ↔ HandleHdr q := by
  have h0 : unpackWord (setWord1 q w).2 0 = unpackWord q.2 0 := by
    rw [unpackWord_setWord1, if_neg (by decide)]
  simp only [HandleHdr, h0]

theorem unpackWord_wireH (l t i ht : Nat) (a b : Node) {j : Nat} (hj : j < 8) :
    unpackWord (wireH l t i ht a b).2 j =
      if j = 0 then packHdr0 TAG_CIRCUIT KIND_H_HT l i ht 0 (hiMaskOf [a, b])
      else if j = 1 then BitVec.ofNat 64 t else nodesPayloadWord [a, b] (j - 2) := by
  unfold wireH wireCircuit
  rw [query_word 1 _ _ (by omega)]

theorem wireH_fst (l t i ht : Nat) (a b : Node) : (wireH l t i ht a b).1 = 0 := rfl

theorem word1_wireH (l t i ht : Nat) (a b : Node) : word1 (wireH l t i ht a b) = BitVec.ofNat 64 t := by
  unfold word1
  rw [unpackWord_wireH l t i ht a b (by decide)]
  simp

/-- Writing a tree word into a node frame is the node frame with that tree word. -/
theorem setWord1_wireH (l t t' i ht : Nat) (a b : Node) :
    setWord1 (wireH l t i ht a b) (BitVec.ofNat 64 t') = wireH l t' i ht a b := by
  apply query_ext_words
  · rw [setWord1_fst, wireH_fst, wireH_fst]
  intro j hj
  rw [setWord1_fst, wireH_fst] at hj
  have hj8 : j < 8 := by omega
  rw [unpackWord_setWord1, unpackWord_wireH _ _ _ _ _ _ hj8, unpackWord_wireH _ _ _ _ _ _ hj8]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Node frames whose tree words agree modulo `2 ^ 64` are the same query. -/
theorem wireH_tree_congr {l t t' i ht : Nat} {a b : Node} (h : BitVec.ofNat 64 t = BitVec.ofNat 64 t') :
    wireH l t i ht a b = wireH l t' i ht a b := by
  rw [← setWord1_wireH l t t' i ht a b, ← h, setWord1_wireH l t t i ht a b]

/-! ## 3 · The swap -/

theorem swapQ_of_not {c : Nat} {q : Query} (hq : ¬ HandleHdr q) : swapQ c q = q := by
  unfold swapQ
  rw [if_neg hq]

/-- Item 1: `swapQ c` is an involution, for every `c` (the hypothesis `c < 2 ^ 64` is not needed). -/
theorem swapQ_swapQ (c : Nat) (q : Query) : swapQ c (swapQ c q) = q := by
  by_cases hH : HandleHdr q
  · by_cases h0 : word1 q = 0
    · have e1 : swapQ c q = setWord1 q (BitVec.ofNat 64 c) := by
        unfold swapQ; rw [if_pos hH, if_pos h0]
      have hH' : HandleHdr (setWord1 q (BitVec.ofNat 64 c)) := (handleHdr_setWord1 _ _).2 hH
      rw [e1]
      unfold swapQ
      rw [if_pos hH', word1_setWord1]
      by_cases hc : BitVec.ofNat 64 c = 0
      · rw [if_pos hc, setWord1_setWord1, hc, ← h0, setWord1_word1]
      · rw [if_neg hc, if_pos rfl, setWord1_setWord1, ← h0, setWord1_word1]
    · by_cases hc : word1 q = BitVec.ofNat 64 c
      · have e1 : swapQ c q = setWord1 q 0 := by
          unfold swapQ; rw [if_pos hH, if_neg h0, if_pos hc]
        have hH' : HandleHdr (setWord1 q 0) := (handleHdr_setWord1 _ _).2 hH
        rw [e1]
        unfold swapQ
        rw [if_pos hH', word1_setWord1, if_pos rfl, setWord1_setWord1, ← hc, setWord1_word1]
      · have e1 : swapQ c q = q := by
          unfold swapQ; rw [if_pos hH, if_neg h0, if_neg hc]
        rw [e1, e1]
  · rw [swapQ_of_not hH, swapQ_of_not hH]

theorem swapQ_involutive' (c : Nat) : Function.Involutive (swapQ c) := swapQ_swapQ c

/-- Item 1, in the form the route states it. -/
theorem swapQ_involutive {c : Nat} (_hc : c < 2 ^ 64) : Function.Involutive (swapQ c) := swapQ_swapQ c

theorem swapQ_injective (c : Nat) : Function.Injective (swapQ c) := (swapQ_involutive' c).injective

theorem swapQ_bijective (c : Nat) : Function.Bijective (swapQ c) := (swapQ_involutive' c).bijective

/-- Item 1: the parent's handle query (tree word `0`) goes to tree word `c`. -/
theorem swapQ_wireH_zero (c : Nat) (a b : Node) : swapQ c (wireH 3 0 7 5 a b) = wireH 3 c 7 5 a b := by
  have hH : HandleHdr (wireH 3 0 7 5 a b) := (handleHdr_wireH _ _ _ _ _ _).2 (by decide)
  unfold swapQ
  rw [if_pos hH, word1_wireH, if_pos (by decide), setWord1_wireH]

/-- Item 1: tree word `c` goes to the parent's handle query (tree word `0`). -/
theorem swapQ_wireH_self (c : Nat) (a b : Node) : swapQ c (wireH 3 c 7 5 a b) = wireH 3 0 7 5 a b := by
  have hH : HandleHdr (wireH 3 c 7 5 a b) := (handleHdr_wireH _ _ _ _ _ _).2 (by decide)
  unfold swapQ
  rw [if_pos hH, word1_wireH]
  by_cases hc : BitVec.ofNat 64 c = 0
  · rw [if_pos hc, setWord1_wireH]
    exact wireH_tree_congr (by rw [hc]; decide)
  · rw [if_neg hc, if_pos rfl]
    exact setWord1_wireH 3 c 0 7 5 a b

/-- Item 1: every other tree word is fixed. -/
theorem swapQ_wireH_other {c j : Nat} (hc : c < 2 ^ 64) (hj : j < 2 ^ 64) (hj0 : j ≠ 0) (hjc : j ≠ c)
    (a b : Node) : swapQ c (wireH 3 j 7 5 a b) = wireH 3 j 7 5 a b := by
  have hH : HandleHdr (wireH 3 j 7 5 a b) := (handleHdr_wireH _ _ _ _ _ _).2 (by decide)
  have hj' : j < 18446744073709551616 := lt_of_lt_of_eq hj (by norm_num)
  have hc' : c < 18446744073709551616 := lt_of_lt_of_eq hc (by norm_num)
  have h1 : BitVec.ofNat 64 j ≠ 0 := by
    intro h
    have := congrArg BitVec.toNat h
    simp at this
    omega
  have h2 : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 c := by
    intro h
    have := congrArg BitVec.toNat h
    simp at this
    omega
  unfold swapQ
  rw [if_pos hH, word1_wireH, if_neg h1, if_neg h2]

/-! ### The swapped oracle -/

theorem swapHash_apply (c : Nat) (h : Hash) (q : Query) :
    @Eq (BitVec 256) (swapHash c h q) (h (swapQ c q)) := rfl

theorem swapHash_of_not {c : Nat} {h : Hash} {q : Query} (hq : ¬ HandleHdr q) :
    @Eq (BitVec 256) (swapHash c h q) (h q) := by
  rw [swapHash_apply, swapQ_of_not hq]

theorem swapHash_wireH_of_not {c : Nat} {h : Hash} {l t i ht : Nat} {a b : Node}
    (hne : ¬ (l % 16 = 3 ∧ i % 4096 = 7 ∧ ht % 32 = 5)) :
    @Eq (BitVec 256) (swapHash c h (wireH l t i ht a b)) (h (wireH l t i ht a b)) :=
  swapHash_of_not (not_handleHdr_wireH hne)

theorem swapHash_wireH_zero (c : Nat) (h : Hash) (a b : Node) :
    @Eq (BitVec 256) (swapHash c h (wireH 3 0 7 5 a b)) (h (wireH 3 c 7 5 a b)) := by
  rw [swapHash_apply, swapQ_wireH_zero]

theorem swapHash_wireH_self (c : Nat) (h : Hash) (a b : Node) :
    @Eq (BitVec 256) (swapHash c h (wireH 3 c 7 5 a b)) (h (wireH 3 0 7 5 a b)) := by
  rw [swapHash_apply, swapQ_wireH_self]

theorem swapHash_wireH_other {c j : Nat} (h : Hash) (hc : c < 2 ^ 64) (hj : j < 2 ^ 64) (hj0 : j ≠ 0)
    (hjc : j ≠ c) (a b : Node) :
    @Eq (BitVec 256) (swapHash c h (wireH 3 j 7 5 a b)) (h (wireH 3 j 7 5 a b)) := by
  rw [swapHash_apply, swapQ_wireH_other hc hj hj0 hjc]

theorem swapHash_swapHash (c : Nat) (h : Hash) : swapHash c (swapHash c h) = h := by
  funext q
  change h (swapQ c (swapQ c q)) = h q
  rw [swapQ_swapQ]

/-! ## 4 · The device: computations that never ask a handle-header query -/

/-- Every query on every answer path of `oa` lacks the handle's header, so `swapQ c` fixes it for every `c`.
    The parent's `OnlyQueries` (`BudgetsInfra.lean`) with the predicate `¬ HandleHdr`: its rules
    `onlyQueries_pure`, `onlyQueries_bind`, `onlyQueries_hQuery`, `onlyQueries_mono` apply unchanged. -/
abbrev NoHandle {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  OnlyQueries (fun q => ¬ HandleHdr q) oa

theorem noHandle_pure {α : Type} (a : α) : NoHandle (pure a : OracleComp HashSpec α) :=
  onlyQueries_pure _ a

theorem noHandle_hQuery {q : Query} : NoHandle (hQuery q) ↔ ¬ HandleHdr q :=
  onlyQueries_hQuery _ q

theorem noHandle_bind {α β : Type} {oa : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (hoa : NoHandle oa) (hf : ∀ a, NoHandle (f a)) : NoHandle (oa >>= f) :=
  onlyQueries_bind hoa hf

/-- Item 2: a computation that never asks a handle-header query has the same value under `swapHash c h`. -/
theorem evalWithAnswerFn_swapHash_of_noHandle {α : Type} {oa : OracleComp HashSpec α} (hoa : NoHandle oa)
    (c : Nat) (h : Hash) : evalWithAnswerFn (swapHash c h) oa = evalWithAnswerFn h oa :=
  evalWithAnswerFn_congr_of_onlyQueries hoa (fun _ hq => swapHash_of_not hq)

theorem calls_congr_of_onlyQueries {P : Query → Prop} {α : Type} {oa : OracleComp HashSpec α}
    (hoa : OnlyQueries P oa) {h1 h2 : Hash} (heq : ∀ q, P q → h1 q = h2 q) : calls h1 oa = calls h2 oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1 + calls h1 (k (h1 q)) = 1 + calls h2 (k (h2 q))
    rw [heq q hoa.1, ih (h2 q) (hoa.2 (h2 q))]

theorem compBlocks_congr_of_onlyQueries {P : Query → Prop} {α : Type} {oa : OracleComp HashSpec α}
    (hoa : OnlyQueries P oa) {h1 h2 : Hash} (heq : ∀ q, P q → h1 q = h2 q) :
    compBlocks h1 oa = compBlocks h2 oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q.blocks + compBlocks h1 (k (h1 q)) = q.blocks + compBlocks h2 (k (h2 q))
    rw [heq q hoa.1, ih (h2 q) (hoa.2 (h2 q))]

theorem queryTrace_congr_of_onlyQueries {P : Query → Prop} {α : Type} {oa : OracleComp HashSpec α}
    (hoa : OnlyQueries P oa) {h1 h2 : Hash} (heq : ∀ q, P q → h1 q = h2 q) :
    queryTrace h1 oa = queryTrace h2 oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q :: queryTrace h1 (k (h1 q)) = q :: queryTrace h2 (k (h2 q))
    rw [heq q hoa.1, ih (h2 q) (hoa.2 (h2 q))]

/-- Item 2: the call count of a `NoHandle` computation is the same under `swapHash c h`. -/
theorem calls_swapHash_of_noHandle {α : Type} {oa : OracleComp HashSpec α} (hoa : NoHandle oa)
    (c : Nat) (h : Hash) : calls (swapHash c h) oa = calls h oa :=
  calls_congr_of_onlyQueries hoa (fun _ hq => swapHash_of_not hq)

/-- Item 2: the block count of a `NoHandle` computation is the same under `swapHash c h`. -/
theorem compBlocks_swapHash_of_noHandle {α : Type} {oa : OracleComp HashSpec α} (hoa : NoHandle oa)
    (c : Nat) (h : Hash) : compBlocks (swapHash c h) oa = compBlocks h oa :=
  compBlocks_congr_of_onlyQueries hoa (fun _ hq => swapHash_of_not hq)

/-- Item 2: the ordered query trace of a `NoHandle` computation is the same under `swapHash c h`. -/
theorem queryTrace_swapHash_of_noHandle {α : Type} {oa : OracleComp HashSpec α} (hoa : NoHandle oa)
    (c : Nat) (h : Hash) : queryTrace (swapHash c h) oa = queryTrace h oa :=
  queryTrace_congr_of_onlyQueries hoa (fun _ hq => swapHash_of_not hq)

/-- `calls` is the length of the ordered trace. -/
theorem calls_eq_length_queryTrace (h : Hash) {α : Type} (p : OracleComp HashSpec α) :
    calls h p = (queryTrace h p).length := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) = (q :: queryTrace h (k (h q))).length
    rw [ih (h q), List.length_cons]
    omega

/-- On computations whose queries are all single-block, calls and blocks agree. -/
theorem calls_eq_compBlocks_of_blocks_one {α : Type} {p : OracleComp HashSpec α}
    (hp : OnlyQueries (fun q => q.blocks = 1) p) (h : Hash) : calls h p = compBlocks h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) = q.blocks + compBlocks h (k (h q))
    have hb : q.blocks = 1 := hp.1
    rw [hb, ih (h q) (hp.2 (h q))]

end ShrincsGolfCandidate.Tail7.Security
