-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SchemeTopSearch

/-!
# `M167_2832` pilot: keygen, signing-preamble and verifier oracle charges (`SchemeCounts.lean`)

Both ledgers (compression blocks and raw oracle calls) use the same oracle answers and count
repeated inputs on every visit. `T` below is `l3NonzeroTrials (l3SearchResult h seed)` (the
winning tweak, or 32,767 on exhaustion) and `C` is `l3CommitCharge` (one final hash iff the
search succeeded).

- `compBlocks_ordinaryL3`: the ordinary heap build costs `392,638` blocks.
- `compBlocks_buildL3HeapM_false/true`, `compBlocks_keygenIdeal`: `392,638 + 2*T (+ C)`.
- `cost_signingPreamble`: both signers pay the stopped build once; salt and loop only on success.
- `compBlocks_verifyIdeal_le`: `∀ h pk msg sig, compBlocks h (verifyIdeal pk msg sig) ≤ 2,322`.

No proof here evaluates the heap build or the search (see `SchemeTopSearch`).
-/

namespace ShrincsGolfCandidate.M167_2832.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open scoped BigOperators

attribute [local irreducible] buildL3LeavesM buildL3LevelsM htMerklePairL3M searchL3NonzeroM
  searchL3SpineM buildL3HeapM decodeCompactSig authTopRestore

/-! ### Two ledgers -/

/-- In block mode a query costs its length; in call mode it always costs one. -/
def queryPrice (blocks : Bool) (n : Nat) : Nat := if blocks then n else 1

private theorem price_one (m : Bool) : queryPrice m 1 = 1 := by cases m <;> rfl

def oracleCost (m : Bool) (h : Hash) {α : Type} (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => queryPrice m q.blocks + next (h q)) p

abbrev oracleCalls (h : Hash) {α : Type} (p : OracleComp HashSpec α) : Nat := oracleCost false h p

theorem oracleCost_blocks (h : Hash) {α : Type} (p : OracleComp HashSpec α) :
    oracleCost true h p = compBlocks h p := rfl

private theorem cost_pure (m : Bool) (h : Hash) {α : Type} (a : α) :
    oracleCost m h (pure a : OracleComp HashSpec α) = 0 := rfl

private theorem cost_hQuery (m : Bool) (h : Hash) (q : Query) :
    oracleCost m h (hQuery q) = queryPrice m q.blocks := by
  change queryPrice m q.blocks + 0 = queryPrice m q.blocks; omega

private theorem cost_bind (m : Bool) (h : Hash) {α β : Type} (p : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    oracleCost m h (p >>= f) = oracleCost m h p + oracleCost m h (f (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [oracleCost]
  | query_bind q k ih =>
    change queryPrice m q.blocks + oracleCost m h (k (h q) >>= f) =
      (queryPrice m q.blocks + oracleCost m h (k (h q))) + oracleCost m h (f (evalWithAnswerFn h (k (h q))))
    rw [ih (h q)]; omega

private theorem cost_map (m : Bool) (h : Hash) {α β : Type} (f : α → β) (p : OracleComp HashSpec α) :
    oracleCost m h (f <$> p) = oracleCost m h p := by
  rw [map_eq_bind_pure_comp, cost_bind, Function.comp_apply, cost_pure, Nat.add_zero]

/-! ### Leaves and levels of the ordinary heap -/

private theorem cost_htChainM (m : Bool) (h : Hash) (layer tree lf ch : Nat) :
    ∀ steps start nd, oracleCost m h (htChainM layer tree lf ch start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; rfl
  | succ steps ih =>
    intro start nd
    rw [htChainM, cost_bind, cost_hQuery, blocks_wireF, price_one, ih]; omega

private theorem cost_bgsGuardChainM (m : Bool) (h : Hash) (pos ri owner depth idx : Nat) :
    ∀ steps start nd, oracleCost m h (bgsGuardChainM pos ri owner depth idx start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; rfl
  | succ steps ih =>
    intro start nd
    rw [bgsGuardChainM, cost_bind, cost_hQuery, blocks_wireBgsGuard, price_one, ih]; omega

private theorem cost_htLeafOneChainM_none (m : Bool) (h : Hash) (layer tree lf ch : Nat) (sd : Node) :
    oracleCost m h (htLeafOneChainM layer tree lf ch none sd) = htW layer - 1 := by
  unfold htLeafOneChainM
  rw [cost_bind, cost_htChainM, cost_pure, Nat.add_zero]

private theorem cost_htLeafPairsM_none (m : Bool) (h : Hash) (skSeed : BitVec 128) (layer tree lf nPairs : Nat) :
    ∀ rem endsAcc midsAcc,
      oracleCost m h (htLeafPairsM skSeed layer tree lf nPairs none rem endsAcc midsAcc) =
        ∑ j ∈ Finset.range rem,
          let pair := nPairs - (rem - j)
          1 + (if 2 * pair < htL layer then htW layer - 1 else 0) +
              (if 2 * pair + 1 < htL layer then htW layer - 1 else 0) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [htLeafPairsM, cost_pure]
  | succ rem ih =>
    intro endsAcc midsAcc
    rw [htLeafPairsM, cost_bind, cost_hQuery, blocks_wirePrfHt, price_one]
    dsimp only
    by_cases hc0 : 2 * (nPairs - (rem + 1)) < htL layer <;>
    by_cases hc1 : 2 * (nPairs - (rem + 1)) + 1 < htL layer
    · simp only [hc0, hc1, ↓reduceIte, cost_bind, cost_htLeafOneChainM_none, ih,
        Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, cost_bind, cost_htLeafOneChainM_none,
        cost_pure, ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, cost_bind, cost_htLeafOneChainM_none,
        cost_pure, ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, cost_bind, cost_pure, ih,
        Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega

private theorem cost_htLeafM_none_3 (m : Bool) (h : Hash) (skSeed : BitVec 128) (tree lf : Nat) :
    oracleCost m h (htLeafM skSeed 3 tree lf none) = 935 + queryPrice m WOTS_LEAF_BLOCKS := by
  unfold htLeafM
  rw [cost_bind, cost_htLeafPairsM_none]
  rcases evalWithAnswerFn h (htLeafPairsM skSeed 3 tree lf ((htL 3 + 1) / 2) none ((htL 3 + 1) / 2) [] []) with ⟨ends, mids⟩
  dsimp only
  rw [cost_bind, cost_hQuery, blocks_wireWotsLeaf, cost_pure, Nat.add_zero]
  have hsum : (∑ j ∈ Finset.range ((htL 3 + 1) / 2),
      (1 + (if 2 * ((htL 3 + 1) / 2 - ((htL 3 + 1) / 2 - j)) < htL 3 then htW 3 - 1 else 0) +
           (if 2 * ((htL 3 + 1) / 2 - ((htL 3 + 1) / 2 - j)) + 1 < htL 3 then htW 3 - 1 else 0))) = 935 := by
    decide
  rw [hsum]
  omega

private theorem cost_htPadLeafM (m : Bool) (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) :
    oracleCost m h (htPadLeafM skSeed layer tree lf) = 1 + queryPrice m WOTS_LEAF_BLOCKS := by
  unfold htPadLeafM
  rw [cost_bind, cost_hQuery, blocks_wirePrfHt, price_one, cost_hQuery, blocks_wireWotsLeaf]

private theorem buildL3LeavesM_cost_len (m : Bool) (h : Hash) (skSeed : BitVec 128) :
    ∀ rem acc,
      oracleCost m h (buildL3LeavesM skSeed rem acc) =
        (∑ j ∈ Finset.range rem, if 512 - (rem - j) < htN 3 then 935 + queryPrice m WOTS_LEAF_BLOCKS
          else 1 + queryPrice m WOTS_LEAF_BLOCKS) ∧
      (evalWithAnswerFn h (buildL3LeavesM skSeed rem acc)).length = acc.length + rem := by
  intro rem
  induction rem with
  | zero => intro acc; simp [buildL3LeavesM, cost_pure]
  | succ rem ih =>
    intro acc
    by_cases hi : 512 - (rem + 1) < htN 3
    · constructor
      · rw [buildL3LeavesM]; dsimp only
        rw [if_pos hi, cost_bind, cost_htLeafM_none_3, cost_bind, cost_pure,
          (ih _).1, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; split_ifs <;> omega
      · rw [buildL3LeavesM]; dsimp only
        rw [if_pos hi, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
          (ih _).2, List.length_cons]; omega
    · constructor
      · rw [buildL3LeavesM]; dsimp only
        rw [if_neg hi, cost_bind, cost_htPadLeafM, (ih _).1, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; split_ifs <;> omega
      · rw [buildL3LeavesM]; dsimp only
        rw [if_neg hi, evalWithAnswerFn_bind, (ih _).2, List.length_cons]; omega

private theorem htMerklePairL3M_cost_len (m : Bool) (h : Hash) (ht : Nat) :
    ∀ (cur : List Node) (idx : Nat) (acc : List Node),
      oracleCost m h (htMerklePairL3M ht idx cur acc) = cur.length / 2 ∧
      (evalWithAnswerFn h (htMerklePairL3M ht idx cur acc)).length = acc.length + cur.length / 2 := by
  intro cur
  induction cur using List.twoStepInduction with
  | nil => intro idx acc; simp [htMerklePairL3M, cost_pure]
  | singleton x => intro idx acc; simp [htMerklePairL3M, cost_pure]
  | cons_cons l r rest ih =>
    intro idx acc
    have hrec := ih (idx + 1) (merkleNodeOf (h (wireH 3 0 idx ht l r)) :: acc)
    constructor
    · rw [htMerklePairL3M, cost_bind, cost_hQuery, blocks_wireH, price_one,
        evalWithAnswerFn_hQuery, hrec.1, List.length_cons, List.length_cons]; omega
    · rw [htMerklePairL3M, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
        hrec.2, List.length_cons, List.length_cons, List.length_cons]; omega

private theorem buildL3LevelsM_cost (m : Bool) (h : Hash) :
    ∀ rem ht cur acc, cur.length = 2 ^ (rem + 1) →
      oracleCost m h (buildL3LevelsM rem ht cur acc) = 2 ^ (rem + 1) - 2 := by
  intro rem
  induction rem with
  | zero => intro ht cur acc _; simp [buildL3LevelsM, cost_pure]
  | succ rem ih =>
    intro ht cur acc hlen
    rw [buildL3LevelsM, cost_bind]
    have hp := htMerklePairL3M_cost_len m h ht cur 0 []
    have hlenNxt : (evalWithAnswerFn h (htMerklePairL3M ht 0 cur [])).length = 2 ^ (rem + 1) := by
      rw [hp.2, List.length_nil, Nat.zero_add, hlen, pow_succ]; omega
    rw [hp.1, hlen, ih (ht + 1) _ _ hlenNxt, pow_succ]
    have hge : 2 ≤ 2 ^ (rem + 1) := by
      have : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]; omega
    omega

/-- Count a live prefix and a padding suffix without listing either range. -/
private theorem sum_leaf_prefix (live pad a b : Nat) :
    (∑ j ∈ Finset.range (live + pad), if j < live then a else b) = live * a + pad * b := by
  induction pad with
  | zero =>
    have hc : ∀ j ∈ Finset.range (live + 0), (if j < live then a else b) = a :=
      fun j hj => if_pos (by simpa using hj)
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  | succ pad ih =>
    rw [show live + (pad + 1) = (live + pad) + 1 by omega, Finset.sum_range_succ, ih,
      if_neg (by omega : ¬ (live + pad < live))]
    ring

private theorem sum_l3_leaves_cost (m : Bool) :
    (∑ j ∈ Finset.range 512, if 512 - (512 - j) < htN 3 then 935 + queryPrice m WOTS_LEAF_BLOCKS
      else 1 + queryPrice m WOTS_LEAF_BLOCKS) = 389056 + 512 * queryPrice m WOTS_LEAF_BLOCKS := by
  have hrew : (∑ j ∈ Finset.range 512, if 512 - (512 - j) < htN 3 then 935 + queryPrice m WOTS_LEAF_BLOCKS
      else 1 + queryPrice m WOTS_LEAF_BLOCKS) =
      ∑ j ∈ Finset.range 512, if j < 416 then 935 + queryPrice m WOTS_LEAF_BLOCKS
        else 1 + queryPrice m WOTS_LEAF_BLOCKS := by
    apply Finset.sum_congr rfl; intro j hj
    have hjlt : j < 512 := Finset.mem_range.mp hj
    rw [show 512 - (512 - j) = j by omega]; rfl
  rw [hrew]
  refine (sum_leaf_prefix 416 96 _ _).trans ?_
  omega

/-! ### Accepted leaf statements, unchanged -/

theorem compBlocks_htLeafOneChainM_none (h : Hash) (layer tree lf ch : Nat) (sd : Node) :
    compBlocks h (htLeafOneChainM layer tree lf ch none sd) = htW layer - 1 := by
  rw [← oracleCost_blocks]; exact cost_htLeafOneChainM_none true h layer tree lf ch sd

theorem compBlocks_htLeafPairsM_none (h : Hash) (skSeed : BitVec 128) (layer tree lf nPairs : Nat) :
    ∀ rem endsAcc midsAcc,
      compBlocks h (htLeafPairsM skSeed layer tree lf nPairs none rem endsAcc midsAcc) =
        ∑ j ∈ Finset.range rem,
          let pair := nPairs - (rem - j)
          1 + (if 2 * pair < htL layer then htW layer - 1 else 0) +
              (if 2 * pair + 1 < htL layer then htW layer - 1 else 0) := by
  intro rem endsAcc midsAcc
  rw [← oracleCost_blocks]; exact cost_htLeafPairsM_none true h skSeed layer tree lf nPairs rem endsAcc midsAcc

theorem compBlocks_htLeafM_none_3 (h : Hash) (skSeed : BitVec 128) (tree lf : Nat) :
    compBlocks h (htLeafM skSeed 3 tree lf none) = 941 := by
  rw [← oracleCost_blocks, cost_htLeafM_none_3]; rfl

theorem compBlocks_htPadLeafM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) :
    compBlocks h (htPadLeafM skSeed layer tree lf) = 7 := by
  rw [← oracleCost_blocks, cost_htPadLeafM]; rfl

/-! ### The ordinary heap, the stopped search, and the build -/

/-- Blocks or calls of the ordinary heap build (`392,638` blocks, `390,078` calls). -/
def l3HeapBase (blocks : Bool) : Nat := if blocks then 392638 else 390078

theorem l3HeapBase_true : l3HeapBase true = 392638 := rfl
theorem l3HeapBase_false : l3HeapBase false = 390078 := rfl

theorem cost_ordinaryL3BuildM (m : Bool) (h : Hash) (seed : BitVec 128) :
    oracleCost m h (ordinaryL3BuildM seed) = l3HeapBase m := by
  have hl := buildL3LeavesM_cost_len m h seed 512 []
  have hn : (evalWithAnswerFn h (buildL3LeavesM seed 512 [])).length = 2 ^ (8 + 1) :=
    hl.2.trans (by decide)
  unfold ordinaryL3BuildM
  rw [cost_bind, hl.1, sum_l3_leaves_cost, cost_bind, buildL3LevelsM_cost m h 8 0 _ _ hn, cost_pure]
  cases m <;> decide

/-- For the budget files: the ordinary part of the old false-root count, before testing trial zero. -/
theorem compBlocks_ordinaryL3 (h : Hash) (seed : BitVec 128) :
    compBlocks h (ordinaryL3BuildM seed) = 392638 := by
  rw [← oracleCost_blocks, cost_ordinaryL3BuildM]; rfl

/-- Number of charged nonzero candidates in a suffix of the search. -/
private def suffixTrials (fuel t : Nat) : PadResult L3Spine → Nat
  | .exhausted => fuel
  | .found w => w.tweak + 1 - t

private theorem cost_searchL3NonzeroM_succ (m : Bool) (h : Hash) (d left6 left7 : Node)
    (wanted fuel t : Nat) :
    oracleCost m h (searchL3NonzeroM d left6 left7 wanted (fuel + 1) t) =
      2 + (if (l3Candidate h d left6 left7 t).right.toNat % 256 = wanted then 0
        else oracleCost m h (searchL3NonzeroM d left6 left7 wanted fuel (t + 1))) := by
  rw [searchL3NonzeroM_succ_eq, cost_bind, cost_hQuery, blocks_wireH, price_one,
    evalWithAnswerFn_hQuery, cost_bind, cost_hQuery, blocks_wireH, price_one, evalWithAnswerFn_hQuery]
  by_cases hit : (l3Candidate h d left6 left7 t).right.toNat % 256 = wanted
  · have hit1 : (merkleNodeOf (h (wireH 3 0 1 7 left7 (merkleNodeOf (h (wireH 3 0 3 6 left6
        (d ^^^ BitVec.ofNat 129 t))))))).toNat % 256 = wanted := hit
    rw [if_pos hit1, if_pos hit, cost_pure]
  · have hit1 : ¬ (merkleNodeOf (h (wireH 3 0 1 7 left7 (merkleNodeOf (h (wireH 3 0 3 6 left6
        (d ^^^ BitVec.ofNat 129 t))))))).toNat % 256 = wanted := hit
    rw [if_neg hit1, if_neg hit]
    omega

private theorem cost_searchL3NonzeroM (m : Bool) (h : Hash) (d left6 left7 : Node) (wanted : Nat) :
    ∀ fuel t, oracleCost m h (searchL3NonzeroM d left6 left7 wanted fuel t) =
      2 * suffixTrials fuel t (evalWithAnswerFn h (searchL3NonzeroM d left6 left7 wanted fuel t)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t
    simp only [searchL3NonzeroM_zero_eq, cost_pure, evalWithAnswerFn_pure, suffixTrials, Nat.mul_zero]
  | succ fuel ih =>
    intro t
    rw [cost_searchL3NonzeroM_succ, eval_searchL3NonzeroM_succ]
    by_cases hit : (l3Candidate h d left6 left7 t).right.toNat % 256 = wanted
    · rw [if_pos hit, if_pos hit]
      show 2 + 0 = 2 * ((l3Candidate h d left6 left7 t).tweak + 1 - t)
      rw [show (l3Candidate h d left6 left7 t).tweak = t from rfl]
      omega
    · rw [if_neg hit, if_neg hit, ih]
      have hs := eval_searchL3NonzeroM_spec h d left6 left7 wanted fuel (t + 1)
      revert hs
      cases evalWithAnswerFn h (searchL3NonzeroM d left6 left7 wanted fuel (t + 1)) with
      | exhausted =>
        intro _
        show 2 + 2 * fuel = 2 * (fuel + 1)
        omega
      | found w =>
        intro hs
        obtain ⟨hs1, -⟩ := hs
        show 2 + 2 * (w.tweak + 1 - (t + 1)) = 2 * (w.tweak + 1 - t)
        omega

private theorem suffixTrials_one (r : PadResult L3Spine) :
    suffixTrials (TOP_TRIALS - 1) 1 r = l3NonzeroTrials r := by
  cases r with
  | exhausted => rfl
  | found w => show w.tweak + 1 - 1 = w.tweak; omega

/-- The search costs two joins per nonzero trial actually tried, misses and exhaustion included. -/
theorem cost_searchL3SpineM (m : Bool) (h : Hash) (hp : L3Heap) :
    oracleCost m h (searchL3SpineM hp) =
      2 * l3NonzeroTrials (evalWithAnswerFn h (searchL3SpineM hp)) := by
  rw [searchL3SpineM_eq]
  by_cases hit : hp.topRight.toNat % 256 = hp.topLeft.toNat % 256
  · rw [if_pos hit, cost_pure, evalWithAnswerFn_pure]
    rfl
  · rw [if_neg hit, cost_searchL3NonzeroM, suffixTrials_one]

theorem cost_finishL3 (m : Bool) (h : Hash) (ordinary : L3Heap) (root : Bool) (r : PadResult L3Spine) :
    oracleCost m h (finishL3 ordinary root r) = if root then l3CommitCharge r else 0 := by
  cases r with
  | exhausted => cases root <;> rfl
  | found w =>
    cases root
    · rfl
    · show oracleCost m h (hQuery (wireH 3 0 0 8 (ordinary.freeze w).topLeft (ordinary.freeze w).topRight)
          >>= fun r => pure (PadResult.found (ordinary.freeze w, r))) = 1
      rw [cost_bind, cost_hQuery, blocks_wireH, price_one, cost_pure]

theorem cost_buildL3HeapM (m : Bool) (h : Hash) (seed : BitVec 128) (root : Bool) :
    oracleCost m h (buildL3HeapM seed root) =
      l3HeapBase m + 2 * l3NonzeroTrials (l3SearchResult h seed) +
        (if root then l3CommitCharge (l3SearchResult h seed) else 0) := by
  rw [buildL3HeapM_eq, cost_bind, cost_ordinaryL3BuildM, eval_ordinaryL3BuildM, cost_bind,
    cost_searchL3SpineM, cost_finishL3, eval_searchL3SpineM_ordinary, Nat.add_assoc]

theorem compBlocks_buildL3HeapM_false (h : Hash) (skSeed : BitVec 128) :
    compBlocks h (buildL3HeapM skSeed false) =
      392638 + 2 * l3NonzeroTrials (l3SearchResult h skSeed) := by
  rw [← oracleCost_blocks, cost_buildL3HeapM, if_neg (by decide : ¬ (false = true)), Nat.add_zero,
    l3HeapBase_true]

theorem compBlocks_buildL3HeapM_true (h : Hash) (skSeed : BitVec 128) :
    compBlocks h (buildL3HeapM skSeed true) =
      392638 + 2 * l3NonzeroTrials (l3SearchResult h skSeed) + l3CommitCharge (l3SearchResult h skSeed) := by
  rw [← oracleCost_blocks, cost_buildL3HeapM, if_pos (rfl : true = true), l3HeapBase_true]

/-- For the security files: a floor for both root flags, including exhaustion. -/
theorem compBlocks_buildL3HeapM_floor (h : Hash) (seed : BitVec 128) (root : Bool) :
    392638 ≤ compBlocks h (buildL3HeapM seed root) := by
  rw [← oracleCost_blocks, cost_buildL3HeapM, l3HeapBase_true]
  exact le_trans (Nat.le_add_right 392638 _) (Nat.le_add_right _ _)

private theorem cost_keyOutput (m : Bool) (h : Hash) (r : PadResult (L3Heap × L3RootOutput true)) :
    oracleCost m h (keyOutput r) = 0 := by
  rcases r with _ | ⟨hp, raw⟩ <;> rfl

theorem cost_keygenIdeal (m : Bool) (h : Hash) (sk : SecretKey) :
    oracleCost m h (keygenIdeal sk) = l3HeapBase m +
      2 * l3NonzeroTrials (l3SearchResult h (skSeedOf sk)) + l3CommitCharge (l3SearchResult h (skSeedOf sk)) := by
  rw [keygenIdeal_eq, cost_bind, cost_buildL3HeapM, cost_keyOutput, if_pos (rfl : true = true),
    Nat.add_zero]

theorem compBlocks_keygenIdeal (h : Hash) (sk : SecretKey) :
    compBlocks h (keygenIdeal sk) = 392638 + 2 * l3NonzeroTrials (l3SearchResult h (skSeedOf sk)) +
      l3CommitCharge (l3SearchResult h (skSeedOf sk)) := by
  rw [← oracleCost_blocks, cost_keygenIdeal, l3HeapBase_true]

theorem oracleCalls_keygenIdeal (h : Hash) (sk : SecretKey) :
    oracleCalls h (keygenIdeal sk) = 390078 + 2 * l3NonzeroTrials (l3SearchResult h (skSeedOf sk)) +
      l3CommitCharge (l3SearchResult h (skSeedOf sk)) := by
  show oracleCost false h (keygenIdeal sk) = _
  rw [cost_keygenIdeal, l3HeapBase_false]

/-- Exhaustion: every nonzero trial is paid and no final hash is issued. -/
theorem keygenIdeal_exhausted_cost (h : Hash) (sk : SecretKey)
    (he : l3SearchResult h (skSeedOf sk) = .exhausted) :
    compBlocks h (keygenIdeal sk) = 458172 ∧ oracleCalls h (keygenIdeal sk) = 455612 := by
  constructor
  · rw [compBlocks_keygenIdeal, he]; rfl
  · rw [oracleCalls_keygenIdeal, he]; rfl

/-! ### The signing preamble: one stopped build, then the salt and the loop only on success -/

/-- Charge after the build: nothing on exhaustion; the salt query and the reached run on success. -/
def afterBuild (tail : L3Spine → Nat) : PadResult L3Spine → Nat
  | .exhausted => 0
  | .found w => 1 + tail w

theorem afterBuild_exhausted (tail : L3Spine → Nat) : afterBuild tail .exhausted = 0 := rfl
theorem afterBuild_found (tail : L3Spine → Nat) (w : L3Spine) : afterBuild tail (.found w) = 1 + tail w := rfl

private theorem cost_signingFinish_exhausted (m : Bool) (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    oracleCost m h (signingFinish sk msg run .exhausted) = 0 := rfl

private theorem cost_signingFinish_found (m : Bool) (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) (hp : L3Heap) (u : L3RootOutput false) :
    oracleCost m h (signingFinish sk msg run (.found (hp, u))) =
      1 + oracleCost m h (run hp (rOfAns (h (wirePrfMsg (skPrfOf sk) msg)))) := by
  show oracleCost m h (hQuery (wirePrfMsg (skPrfOf sk) msg) >>= fun prfR =>
      run hp (rOfAns prfR) >>= fun result => pure (PadResult.found result)) = _
  rw [cost_bind, cost_hQuery, blocks_wirePrfMsg, price_one, evalWithAnswerFn_hQuery, cost_bind,
    cost_pure, Nat.add_zero]

theorem cost_signingPreamble (m : Bool) (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    oracleCost m h (signingOutput <$> withSigningHeap sk msg run) =
      l3HeapBase m + 2 * l3NonzeroTrials (l3SearchResult h (skSeedOf sk)) +
        afterBuild (fun w => oracleCost m h (run ((ordinaryHeapEval h (skSeedOf sk)).freeze w)
          (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))))) (l3SearchResult h (skSeedOf sk)) := by
  rw [cost_map, withSigningHeap_eq, cost_bind, cost_buildL3HeapM, eval_buildL3HeapM,
    if_neg (by decide : ¬ (false = true)), Nat.add_zero]
  cases l3SearchResult h (skSeedOf sk) with
  | exhausted => rw [eval_finishL3_exhausted, cost_signingFinish_exhausted, afterBuild_exhausted]
  | found w => rw [eval_finishL3_found, cost_signingFinish_found, afterBuild_found]

theorem cost_signIdealWithFuel (m : Bool) (h : Hash) (fuel : Nat) (sk : SecretKey) (msg : Message) :
    oracleCost m h (signIdealWithFuel fuel sk msg) =
      l3HeapBase m + 2 * l3NonzeroTrials (l3SearchResult h (skSeedOf sk)) +
        afterBuild (fun w => oracleCost m h (signTryLoopMemo (skSeedOf sk) msg
          ((ordinaryHeapEval h (skSeedOf sk)).freeze w)
          (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0 0 [] [])) (l3SearchResult h (skSeedOf sk)) :=
  cost_signingPreamble m h sk msg (fun hp r0 => signTryLoopMemo (skSeedOf sk) msg hp r0 fuel 0 0 [] [])

theorem cost_signIdealPlainWithFuel (m : Bool) (h : Hash) (fuel : Nat) (sk : SecretKey) (msg : Message) :
    oracleCost m h (signIdealPlainWithFuel fuel sk msg) =
      l3HeapBase m + 2 * l3NonzeroTrials (l3SearchResult h (skSeedOf sk)) +
        afterBuild (fun w => oracleCost m h (signTryLoopPlain (skSeedOf sk) msg
          ((ordinaryHeapEval h (skSeedOf sk)).freeze w)
          (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0)) (l3SearchResult h (skSeedOf sk)) :=
  cost_signingPreamble m h sk msg (fun hp r0 => signTryLoopPlain (skSeedOf sk) msg hp r0 fuel 0)

theorem compBlocks_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    compBlocks h (signIdeal sk msg) = 392638 + 2 * l3NonzeroTrials (l3SearchResult h (skSeedOf sk)) +
      afterBuild (fun w => compBlocks h (signTryLoopMemo (skSeedOf sk) msg
        ((ordinaryHeapEval h (skSeedOf sk)).freeze w)
        (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) M_FTS 0 0 [] [])) (l3SearchResult h (skSeedOf sk)) := by
  rw [← oracleCost_blocks]
  exact cost_signIdealWithFuel true h M_FTS sk msg

theorem oracleCalls_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    oracleCalls h (signIdeal sk msg) = 390078 + 2 * l3NonzeroTrials (l3SearchResult h (skSeedOf sk)) +
      afterBuild (fun w => oracleCalls h (signTryLoopMemo (skSeedOf sk) msg
        ((ordinaryHeapEval h (skSeedOf sk)).freeze w)
        (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) M_FTS 0 0 [] [])) (l3SearchResult h (skSeedOf sk)) :=
  cost_signIdealWithFuel false h M_FTS sk msg

/-- Exhaustion of the search stops both signers before the salt, for any loop fuel. -/
theorem signIdealWithFuel_exhausted_cost (h : Hash) (sk : SecretKey) (msg : Message) (fuel : Nat)
    (he : l3SearchResult h (skSeedOf sk) = .exhausted) :
    compBlocks h (signIdealWithFuel fuel sk msg) = 458172 ∧
      oracleCalls h (signIdealWithFuel fuel sk msg) = 455612 := by
  constructor
  · rw [← oracleCost_blocks, cost_signIdealWithFuel, he, afterBuild_exhausted]; rfl
  · show oracleCost false h _ = _
    rw [cost_signIdealWithFuel, he, afterBuild_exhausted]; rfl

/-! ### Verifier: at most 2,322 blocks and 2,302 calls on every path -/

private theorem unrankL_sum3 (rk : Fin BGS_NL) :
    (unrankL rk.val).getD 0 0 + (unrankL rk.val).getD 1 0 + (unrankL rk.val).getD 2 0 = BGS_EL := by
  have h := BgsCode.rLDigit_sum rk
  rw [Fin.sum_univ_three] at h
  exact h

private theorem unrankM_sum4 (rk : Fin BGS_NM) :
    (unrankM rk.val).getD 0 0 + (unrankM rk.val).getD 1 0 +
      (unrankM rk.val).getD 2 0 + (unrankM rk.val).getD 3 0 = BGS_EM := by
  have h := BgsCode.rMDigit_sum rk
  rw [Fin.sum_univ_four] at h
  exact h

private theorem unrank0_sum4 (rk : Fin BGS_N0) :
    (unrank0 rk.val).getD 0 0 + (unrank0 rk.val).getD 1 0 +
      (unrank0 rk.val).getD 2 0 + (unrank0 rk.val).getD 3 0 = BGS_E0 := by
  have h := BgsCode.r0Digit_sum rk
  rw [Fin.sum_univ_four] at h
  exact h

private theorem cost_bgsVerifyOwnerClimbM (m : Bool) (h : Hash) (pos ri owner L : Nat) (eds : List Node) (ds : List Nat) :
    ∀ rem k idx cur,
      oracleCost m h (bgsVerifyOwnerClimbM pos ri owner L eds ds rem k idx cur) =
        ∑ j ∈ Finset.range rem, (bgsRoundCap ri (L - 1 - (k + j)) + ds.getD (L - 1 - (k + j)) 0 + 1) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [bgsVerifyOwnerClimbM, cost_pure]
  | succ rem ih =>
    intro k idx cur
    rw [bgsVerifyOwnerClimbM, cost_bind, cost_bgsGuardChainM,
      cost_bind, cost_bgsGuardChainM,
      cost_bind, cost_hQuery, blocks_wireBgsNode, price_one, ih, Finset.sum_range_succ']
    have hsumEq : (∑ x ∈ Finset.range rem, (bgsRoundCap ri (L - 1 - (k + 1 + x)) + ds.getD (L - 1 - (k + 1 + x)) 0 + 1)) =
        ∑ x ∈ Finset.range rem, (bgsRoundCap ri (L - 1 - (k + (x + 1))) + ds.getD (L - 1 - (k + (x + 1))) 0 + 1) := by
      apply Finset.sum_congr rfl; intro x _
      rw [show k + 1 + x = k + (x + 1) by omega]
    rw [hsumEq]; simp only [Nat.add_zero]; omega

<<<<<<< ours
private theorem cost_bgsVerifyRoundM_11 (m : Bool) (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    oracleCost m h (bgsVerifyRoundM gd p 11 childRoot) = 46 := by
||||||| base
theorem compBlocks_bgsVerifyRoundM_11 (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p 11 childRoot) = 46 := by
=======
theorem compBlocks_bgsVerifyRoundM_11 (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p 11 childRoot) = 49 := by
>>>>>>> theirs
  unfold bgsVerifyRoundM
  have hsum := unrankL_sum3 gd.rk11
  have hds : gd.roundDigits 11 = BgsCode.unrankL gd.rk11.val := rfl
  simp only [↓reduceIte, cost_bind, cost_bgsGuardChainM, cost_bgsVerifyOwnerClimbM,
    bgsRoundL, hds]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.reduceSub,
    bgsRoundCap, show (11 : Nat) ≠ 0 by decide, ↓reduceIte, capL, BGS_EL] at hsum ⊢
  omega

private theorem cost_bgsVerifyRoundM_mid (m : Bool) (h : Hash) (gd : GoodDigest) (p : ParsedSig)
    {ri : Nat} (h1 : 1 ≤ ri) (h10 : ri ≤ 10) (childRoot : Node) :
<<<<<<< ours
    oracleCost m h (bgsVerifyRoundM gd p ri childRoot) = 45 := by
||||||| base
    compBlocks h (bgsVerifyRoundM gd p ri childRoot) = 45 := by
=======
    compBlocks h (bgsVerifyRoundM gd p ri childRoot) = 42 := by
>>>>>>> theirs
  unfold bgsVerifyRoundM
  have hr11 : ri ≠ 11 := by omega
  have hr0 : ri ≠ 0 := by omega
  have hsub : ri - 1 < 10 := by omega
  have hsum := unrankM_sum4 (gd.rkM ⟨ri - 1, hsub⟩)
  have hds : gd.roundDigits ri = BgsCode.unrankM (gd.rkM ⟨ri - 1, hsub⟩).val := by
    unfold GoodDigest.roundDigits; simp [hr0, hr11, hsub]
  simp only [hr11, ↓reduceIte, cost_bind, cost_hQuery, blocks_wireBgsLeafGL, price_one,
    cost_pure, cost_bgsVerifyOwnerClimbM, bgsRoundL, hds]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.reduceSub,
    bgsRoundCap, hr0, hr11, ↓reduceIte, capM, BGS_EM] at hsum ⊢
  omega

<<<<<<< ours
private theorem cost_bgsVerifyRoundM_0 (m : Bool) (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    oracleCost m h (bgsVerifyRoundM gd p 0 childRoot) = 42 := by
||||||| base
theorem compBlocks_bgsVerifyRoundM_0 (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p 0 childRoot) = 42 := by
=======
theorem compBlocks_bgsVerifyRoundM_0 (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p 0 childRoot) = 53 := by
>>>>>>> theirs
  unfold bgsVerifyRoundM
  have hsum := unrank0_sum4 gd.rk0
  have hds : gd.roundDigits 0 = BgsCode.unrank0 gd.rk0.val := rfl
  simp only [show (0 : Nat) ≠ 11 by decide, ↓reduceIte, cost_bind, cost_hQuery,
    blocks_wireBgsLeafGL, price_one, cost_pure, cost_bgsVerifyOwnerClimbM, bgsRoundL, hds]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.reduceSub,
    bgsRoundCap, ↓reduceIte, cap0, BGS_E0] at hsum ⊢
  omega

private theorem cost_bgsVerifyMerkleM (m : Bool) (h : Hash) (pos : Nat) :
    ∀ auth k idx cur, oracleCost m h (bgsVerifyMerkleM pos k idx auth cur) = auth.length := by
  intro auth
  induction auth with
  | nil => intro _ _ _; rfl
  | cons sib rest ih =>
    intro k idx cur
    rw [bgsVerifyMerkleM, cost_bind, cost_hQuery, blocks_wireBgsMerkle, price_one, ih, List.length_cons]
    omega

<<<<<<< ours
private theorem cost_bgsVerifyFtsM (m : Bool) (h : Hash) (gd : GoodDigest) (p : ParsedSig) :
    oracleCost m h (bgsVerifyFtsM gd p) = 541 := by
||||||| base
theorem compBlocks_bgsVerifyFtsM (h : Hash) (gd : GoodDigest) (p : ParsedSig) :
    compBlocks h (bgsVerifyFtsM gd p) = 541 := by
=======
theorem compBlocks_bgsVerifyFtsM (h : Hash) (gd : GoodDigest) (p : ParsedSig) :
    compBlocks h (bgsVerifyFtsM gd p) = 525 := by
>>>>>>> theirs
  unfold bgsVerifyFtsM
<<<<<<< ours
  have hrounds : oracleCost m h (bgsVerifyRoundsM gd p BGS_ROUNDS 0) = 538 := by
    change oracleCost m h (bgsVerifyRoundsM gd p 12 0) = 538
||||||| base
  have hrounds : compBlocks h (bgsVerifyRoundsM gd p BGS_ROUNDS 0) = 538 := by
    change compBlocks h (bgsVerifyRoundsM gd p 12 0) = 538
=======
  have hrounds : compBlocks h (bgsVerifyRoundsM gd p BGS_ROUNDS 0) = 522 := by
    change compBlocks h (bgsVerifyRoundsM gd p 12 0) = 522
>>>>>>> theirs
    have hmid : ∀ rem cur, rem ≤ 10 →
<<<<<<< ours
        oracleCost m h (bgsVerifyRoundsM gd p (rem + 1) cur) = 42 + 45 * rem := by
||||||| base
        compBlocks h (bgsVerifyRoundsM gd p (rem + 1) cur) = 42 + 45 * rem := by
=======
        compBlocks h (bgsVerifyRoundsM gd p (rem + 1) cur) = 53 + 42 * rem := by
>>>>>>> theirs
      intro rem
      induction rem with
      | zero =>
        intro cur _
        rw [bgsVerifyRoundsM, cost_bind, cost_bgsVerifyRoundM_0, bgsVerifyRoundsM, cost_pure]
      | succ rem ih =>
        intro cur hle
        rw [bgsVerifyRoundsM, cost_bind, cost_bgsVerifyRoundM_mid m _ _ _ (by omega) (by omega),
          ih _ (by omega)]
        omega
    rw [show (12 : Nat) = 11 + 1 from rfl, bgsVerifyRoundsM, cost_bind,
      cost_bgsVerifyRoundM_11, hmid 10 _ le_rfl]
  rw [cost_bind, hrounds, cost_bind, cost_bgsVerifyMerkleM, cost_pure]
  simp [sliceMerkle, BGS_U_LOG]

private theorem cost_htVerifyChainsM (m : Bool) (h : Hash) (ly tree lf s1i chainOff : Nat)
    (wdigs : WotsDigits) (p : ParsedSig) :
    ∀ rem c off acc,
      oracleCost m h (htVerifyChainsM ly tree lf s1i chainOff wdigs p rem c off acc) =
        ∑ j ∈ Finset.range rem, wotsNat wdigs (c + j) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [htVerifyChainsM, cost_pure]
  | succ rem ih =>
    intro c off acc
    rw [htVerifyChainsM, cost_bind, cost_htChainM, ih, Finset.sum_range_succ']
    have hsumEq : (∑ x ∈ Finset.range rem, wotsNat wdigs (c + 1 + x)) =
        ∑ x ∈ Finset.range rem, wotsNat wdigs (c + (x + 1)) := by
      apply Finset.sum_congr rfl; intro x _; congr 1; omega
    rw [hsumEq, Nat.add_zero]; omega

private theorem sum_wotsNat_eq_htV {ly : Nat} {v : WotsDigits} (hv : wotsValidX ly v) :
    (∑ j ∈ Finset.range (htL ly), wotsNat v (0 + j)) = htV ly := by
  have hL22 := htL_le_22 ly
  obtain ⟨⟨_, hzero, hsum⟩, _⟩ := hv
  rw [← hsum]; unfold wotsSum
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin 22 => i.val < htL ly) (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun j hj => ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hL22⟩)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩)
      (fun _ _ _ _ h => Fin.mk.inj_iff.mp h)
      (fun i hi => ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
      (fun j hj => by
        have hlt : j < 22 := lt_of_lt_of_le (Finset.mem_range.mp hj) hL22
        simp [wotsNat, hlt])
  · intro i _ hi; exact hzero i (by simp at hi; omega)

private theorem cost_htVerifyClimbM (m : Bool) (h : Hash) (ly tree : Nat) (authList : List Node) :
    ∀ rem k idx cur lastRaw,
      oracleCost m h (htVerifyClimbM ly tree authList rem k idx cur lastRaw) = rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; rfl
  | succ rem ih =>
    intro k idx cur lastRaw
    rw [htVerifyClimbM, cost_bind, cost_hQuery, blocks_wireH, price_one, ih]; omega

theorem compBlocks_bgsVerifyOwnerClimbM (h : Hash) (pos ri owner L : Nat) (eds : List Node) (ds : List Nat) :
    ∀ rem k idx cur,
      compBlocks h (bgsVerifyOwnerClimbM pos ri owner L eds ds rem k idx cur) =
        ∑ j ∈ Finset.range rem, (bgsRoundCap ri (L - 1 - (k + j)) + ds.getD (L - 1 - (k + j)) 0 + 1) := by
  intro rem k idx cur
  rw [← oracleCost_blocks]; exact cost_bgsVerifyOwnerClimbM true h pos ri owner L eds ds rem k idx cur

theorem compBlocks_bgsVerifyRoundM_11 (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p 11 childRoot) = 46 := by
  rw [← oracleCost_blocks]; exact cost_bgsVerifyRoundM_11 true h gd p childRoot

theorem compBlocks_bgsVerifyRoundM_mid (h : Hash) (gd : GoodDigest) (p : ParsedSig)
    {ri : Nat} (h1 : 1 ≤ ri) (h10 : ri ≤ 10) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p ri childRoot) = 45 := by
  rw [← oracleCost_blocks]; exact cost_bgsVerifyRoundM_mid true h gd p h1 h10 childRoot

theorem compBlocks_bgsVerifyRoundM_0 (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p 0 childRoot) = 42 := by
  rw [← oracleCost_blocks]; exact cost_bgsVerifyRoundM_0 true h gd p childRoot

theorem compBlocks_bgsVerifyMerkleM (h : Hash) (pos : Nat) :
    ∀ auth k idx cur, compBlocks h (bgsVerifyMerkleM pos k idx auth cur) = auth.length := by
  intro auth k idx cur
  rw [← oracleCost_blocks]; exact cost_bgsVerifyMerkleM true h pos auth k idx cur

theorem compBlocks_bgsVerifyFtsM (h : Hash) (gd : GoodDigest) (p : ParsedSig) :
    compBlocks h (bgsVerifyFtsM gd p) = 541 := by
  rw [← oracleCost_blocks]; exact cost_bgsVerifyFtsM true h gd p

theorem compBlocks_htVerifyChainsM (h : Hash) (ly tree lf s1i chainOff : Nat)
    (wdigs : WotsDigits) (p : ParsedSig) :
    ∀ rem c off acc,
      compBlocks h (htVerifyChainsM ly tree lf s1i chainOff wdigs p rem c off acc) =
        ∑ j ∈ Finset.range rem, wotsNat wdigs (c + j) := by
  intro rem c off acc
  rw [← oracleCost_blocks]; exact cost_htVerifyChainsM true h ly tree lf s1i chainOff wdigs p rem c off acc

theorem compBlocks_htVerifyClimbM (h : Hash) (ly tree : Nat) (authList : List Node) :
    ∀ rem k idx cur lastRaw,
      compBlocks h (htVerifyClimbM ly tree authList rem k idx cur lastRaw) = rem := by
  intro rem k idx cur lastRaw
  rw [← oracleCost_blocks]; exact cost_htVerifyClimbM true h ly tree authList rem k idx cur lastRaw

/-- One verifier layer, in either ledger. The top layer climbs eight joins and issues the
final hash only after a successful restoration of the opposite half. -/
theorem cost_verifyHtLayerM_le (m : Bool) (h : Hash) (gd : GoodDigest) (p : ParsedSig) (topCarry : Nat)
    (ly : Nat) (hly : ly < 4) (curLeft curRight : Node) :
    oracleCost m h (verifyHtLayerM gd p topCarry ly hly curLeft curRight) ≤
      1 + htV ly + queryPrice m WOTS_LEAF_BLOCKS + (if ly < 3 then htHeight ly - 1 else htHeight 3) := by
  unfold verifyHtLayerM
  rw [cost_bind, cost_hQuery, blocks_wireHWots, price_one, evalWithAnswerFn_hQuery]
  cases hdec : decodeHWotsCarry ly (h (wireHWots ly (htTree ly gd.posNat) (gd.htLeafAt ly) (p.rHt ⟨ly, hly⟩) curLeft curRight)) with
  | none => dsimp only; rw [cost_pure]; omega
  | some pr =>
    rcases pr with ⟨wdigs, tDec⟩
    have hval : wotsValidX ly wdigs := ((decodeHWotsCarry_some_iff ly _ wdigs tDec).mp hdec).1
    dsimp only
    cases ha0 : auth0Reconstruct ly (p.auth0Rem ⟨ly, hly⟩) tDec with
    | none => dsimp only; rw [cost_pure]; omega
    | some auth0 =>
      dsimp only
      rw [cost_bind, cost_htVerifyChainsM, sum_wotsNat_eq_htV hval,
        cost_bind, cost_hQuery, blocks_wireWotsLeaf]
      by_cases hlt3 : ly < 3
      · rw [if_pos hlt3, if_pos hlt3, cost_bind, cost_htVerifyClimbM]
        rcases evalWithAnswerFn h (htVerifyClimbM ly _ _ _ _ _ _ _) with ⟨curH, _⟩
        dsimp only; rw [cost_pure]; omega
      · rw [if_neg hlt3, if_neg hlt3, cost_bind, cost_htVerifyClimbM]
        rcases evalWithAnswerFn h (htVerifyClimbM 3 _ _ _ _ _ _ _) with ⟨x, _⟩
        dsimp only
        cases authTopRestore p.authTopRem topCarry x with
        | none =>
          dsimp only; rw [cost_pure]
          have h9 : htHeight 3 = 9 := rfl
          omega
        | some y =>
          dsimp only
          have h9 : htHeight 3 = 9 := rfl
          by_cases hside : gd.htLeafAt ly / 256 = 0
          · simp only [hside, ↓reduceIte, cost_bind, cost_hQuery, blocks_wireH, price_one, cost_pure]
            omega
          · simp only [hside, ↓reduceIte, cost_bind, cost_hQuery, blocks_wireH, price_one, cost_pure]
            omega

theorem compBlocks_verifyHtLayerM_le (h : Hash) (gd : GoodDigest) (p : ParsedSig) (topCarry : Nat)
    (ly : Nat) (hly : ly < 4) (curLeft curRight : Node) :
    compBlocks h (verifyHtLayerM gd p topCarry ly hly curLeft curRight) ≤
      1 + htV ly + WOTS_LEAF_BLOCKS + (if ly < 3 then htHeight ly - 1 else htHeight 3) := by
  rw [← oracleCost_blocks]
  exact cost_verifyHtLayerM_le true h gd p topCarry ly hly curLeft curRight

/-- Every verification path, in either ledger: `2,298 + 4·(price of a WOTS leaf query)`. -/
theorem cost_verifyIdeal_le (m : Bool) (h : Hash) (pk : PublicKey) (msg : Message) (sig : CompactSig) :
    oracleCost m h (verifyIdeal pk msg sig) ≤ 2298 + 4 * queryPrice m WOTS_LEAF_BLOCKS := by
  unfold verifyIdeal
  cases hsig : decodeCompactSig sig with
  | none => dsimp only; rw [cost_pure]; omega
  | some p =>
    dsimp only
    rw [cost_bind, cost_hQuery, blocks_wireHMsg, price_one, evalWithAnswerFn_hQuery]
    cases hmsg : decodeHMsgCarry (h (wireHMsg p.r msg)) with
    | none => dsimp only; rw [cost_pure]; omega
    | some pr =>
      rcases pr with ⟨gd, carryMsg⟩
      dsimp only
      rw [cost_bind, cost_bgsVerifyFtsM]
      rcases evalWithAnswerFn h (bgsVerifyFtsM gd p) with ⟨bgsL, bgsR⟩
      dsimp only
      rw [cost_bind]
      have h0 := cost_verifyHtLayerM_le m h gd p carryMsg 0 (by decide) bgsL bgsR
      simp only [htV, htHeight, Nat.reduceLT, ↓reduceIte] at h0
      cases evalWithAnswerFn h (verifyHtLayerM gd p carryMsg 0 (by decide) bgsL bgsR) with
      | none => dsimp only; rw [cost_pure]; omega
      | some r0 =>
        rcases r0 with ⟨⟨l0, r0n⟩, _⟩
        dsimp only; rw [cost_bind]
        have h1 := cost_verifyHtLayerM_le m h gd p carryMsg 1 (by decide) l0 r0n
        simp only [htV, htHeight, Nat.reduceLT, ↓reduceIte] at h1
        cases evalWithAnswerFn h (verifyHtLayerM gd p carryMsg 1 (by decide) l0 r0n) with
        | none => dsimp only; rw [cost_pure]; omega
        | some r1 =>
          rcases r1 with ⟨⟨l1, r1n⟩, _⟩
          dsimp only; rw [cost_bind]
          have h2 := cost_verifyHtLayerM_le m h gd p carryMsg 2 (by decide) l1 r1n
          simp only [htV, htHeight, Nat.reduceLT, ↓reduceIte] at h2
          cases evalWithAnswerFn h (verifyHtLayerM gd p carryMsg 2 (by decide) l1 r1n) with
          | none => dsimp only; rw [cost_pure]; omega
          | some r2 =>
            rcases r2 with ⟨⟨l2, r2n⟩, _⟩
            dsimp only; rw [cost_bind]
            have h3 := cost_verifyHtLayerM_le m h gd p carryMsg 3 (by decide) l2 r2n
            simp only [htV, htHeight, Nat.reduceLT, ↓reduceIte] at h3
            cases evalWithAnswerFn h (verifyHtLayerM gd p carryMsg 3 (by decide) l2 r2n) with
            | none => dsimp only; rw [cost_pure]; omega
            | some r3 =>
              rcases r3 with ⟨_, finalRaw⟩
              dsimp only; rw [cost_pure]
              omega

theorem compBlocks_verifyIdeal_le (h : Hash) (pk : PublicKey) (msg : Message) (sig : CompactSig) :
    compBlocks h (verifyIdeal pk msg sig) ≤ VERIFY_COMPS := by
  rw [← oracleCost_blocks]
  exact (cost_verifyIdeal_le true h pk msg sig).trans (by decide)

theorem oracleCalls_verifyIdeal_le (h : Hash) (pk : PublicKey) (msg : Message) (sig : CompactSig) :
    oracleCalls h (verifyIdeal pk msg sig) ≤ 2302 :=
  (cost_verifyIdeal_le false h pk msg sig).trans (by decide)

end ShrincsGolfCandidate.M167_2832.Scheme
