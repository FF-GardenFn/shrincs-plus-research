import ShrincsGolfCandidate.M167_2832.SchemeCorrect

/-! Compression and call ledgers. All counts include repeated frames. -/

namespace ShrincsGolfCandidate.M167_2832.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode

attribute [local irreducible] buildL3LeavesM buildL3LevelsM htMerklePairL3M padNonzeroM
  searchPadM buildL3HeapM decodeCompactSig restoreTop

open ShrincsGolfCandidate.M167_2832.WotsCode
open scoped BigOperators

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

theorem cost_ordinaryL3HeapM (m : Bool) (h : Hash) (seed : BitVec 128) :
    oracleCost m h (ordinaryL3HeapM seed) = l3HeapBase m := by
  have hl := buildL3LeavesM_cost_len m h seed 512 []
  have hn : (evalWithAnswerFn h (buildL3LeavesM seed 512 [])).length = 2 ^ (8 + 1) :=
    hl.2.trans (by decide)
  unfold ordinaryL3HeapM
  rw [cost_bind, hl.1, sum_l3_leaves_cost, cost_bind, buildL3LevelsM_cost m h 8 0 _ _ hn, cost_pure]
  cases m <;> decide

/-- For the budget files: the ordinary part of the old false-root count, before testing trial zero. -/
theorem compBlocks_ordinaryL3 (h : Hash) (seed : BitVec 128) :
    compBlocks h (ordinaryL3HeapM seed) = 392638 := by
  rw [← oracleCost_blocks, cost_ordinaryL3HeapM]; rfl


theorem cost_trace (m : Bool) (h : Hash) {α : Type} (p : OracleComp HashSpec α) :
    oracleCost m h p = ((fixedQueries h p).map (fun q => queryPrice m q.blocks)).sum := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change queryPrice m q.blocks + oracleCost m h (k (h q)) =
      queryPrice m q.blocks + ((fixedQueries h (k (h q))).map _).sum
    rw [ih (h q)]

theorem oracleCalls_eq_length_fixedQueries (h : Hash) {α : Type} (p : OracleComp HashSpec α) :
    oracleCalls h p = (fixedQueries h p).length := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1 + oracleCalls h (k (h q)) = (fixedQueries h (k (h q))).length + 1
    rw [ih (h q),Nat.add_comm]

private theorem prefix_price (m : Bool) (h : Hash) (l u : Nat) (i : PadInputs l) (t n : Nat) (hn : n ≤ padJoins l) :
    ((padPrefixQueries h l u i t n hn).map (fun q => queryPrice m q.blocks)).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [padPrefixQueries,List.map_append,List.sum_append,ih (by omega)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,padTrialQuery,blocks_wireH,price_one]

private theorem rows_price (m : Bool) (h : Hash) (l u : Nat) (i : PadInputs l) (n s : Nat) :
    ((padRows h l u i n s).map (fun q => queryPrice m q.blocks)).sum = padJoins l*n := by
  induction n generalizing s with
  | zero => rw [padRows,List.map_nil,List.sum_nil,Nat.mul_zero]
  | succ n ih =>
    rw [padRows,List.map_append,List.sum_append,prefix_price,ih,Nat.mul_succ,Nat.add_comm]

theorem cost_searchPadM (m : Bool) (h : Hash) (l u : Nat) (i : PadInputs l) :
    oracleCost m h (searchPadM l u i) = padJoins l * padPaid (evalWithAnswerFn h (searchPadM l u i)) := by
  rw [cost_trace,fixedQueries_searchPadM,rows_price]

theorem compBlocks_searchPadM (h : Hash) (l u : Nat) (i : PadInputs l) :
    compBlocks h (searchPadM l u i) = padJoins l * padPaid (evalWithAnswerFn h (searchPadM l u i)) := by
  rw [← oracleCost_blocks,cost_searchPadM]

theorem oracleCalls_searchPadM (h : Hash) (l u : Nat) (i : PadInputs l) :
    oracleCalls h (searchPadM l u i) = padJoins l * padPaid (evalWithAnswerFn h (searchPadM l u i)) :=
  cost_searchPadM false h l u i

theorem cost_finishL3 (m : Bool) (h : Hash) (ordinary : L3Heap) (root : Bool) (r : PadResult (PadSpine 3)) :
    oracleCost m h (finishL3 ordinary root r) = if root then padCommit r else 0 := by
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
      l3HeapBase m + 2 * padPaid (padOutcome h seed 3 0) +
        (if root then padCommit (padOutcome h seed 3 0) else 0) := by
  rw [buildL3HeapM_eq,cost_bind,cost_ordinaryL3HeapM,eval_ordinaryL3HeapM_heap,cost_bind,
    heapInputs_ordinary,cost_searchPadM,cost_finishL3,eval_searchPadM_ordinary h seed 3 0 (by decide),
    show padJoins 3 = 2 by decide,Nat.add_assoc]

theorem compBlocks_buildL3HeapM_false (h : Hash) (skSeed : BitVec 128) :
    compBlocks h (buildL3HeapM skSeed false) =
      392638 + 2 * padPaid (padOutcome h skSeed 3 0) := by
  rw [← oracleCost_blocks, cost_buildL3HeapM, if_neg (by decide : ¬ (false = true)), Nat.add_zero,
    l3HeapBase_true]

theorem compBlocks_buildL3HeapM_true (h : Hash) (skSeed : BitVec 128) :
    compBlocks h (buildL3HeapM skSeed true) =
      392638 + 2 * padPaid (padOutcome h skSeed 3 0) + padCommit (padOutcome h skSeed 3 0) := by
  rw [← oracleCost_blocks, cost_buildL3HeapM, if_pos (rfl : true = true), l3HeapBase_true]

/-- For the security files: a floor for both root flags, including exhaustion. -/
theorem compBlocks_buildL3HeapM_floor (h : Hash) (s : BitVec 128) (root : Bool) :
    392638 ≤ compBlocks h (buildL3HeapM s root) := by
  rw [← oracleCost_blocks, cost_buildL3HeapM, l3HeapBase_true]
  exact le_trans (Nat.le_add_right 392638 _) (Nat.le_add_right _ _)

private theorem cost_keyOutput (m : Bool) (h : Hash) (r : PadResult (L3Heap × L3RootOutput true)) :
    oracleCost m h (keyOutput r) = 0 := by
  rcases r with _ | ⟨hp, raw⟩ <;> rfl

theorem cost_keygenIdeal (m : Bool) (h : Hash) (sk : SecretKey) :
    oracleCost m h (keygenIdeal sk) = l3HeapBase m +
      2 * padPaid (padOutcome h (skSeedOf sk) 3 0) + padCommit (padOutcome h (skSeedOf sk) 3 0) := by
  rw [keygenIdeal_eq, cost_bind, cost_buildL3HeapM, cost_keyOutput, if_pos (rfl : true = true),
    Nat.add_zero]

theorem compBlocks_keygenIdeal (h : Hash) (sk : SecretKey) :
    compBlocks h (keygenIdeal sk) = 392638 + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
      padCommit (padOutcome h (skSeedOf sk) 3 0) := by
  rw [← oracleCost_blocks, cost_keygenIdeal, l3HeapBase_true]

theorem oracleCalls_keygenIdeal (h : Hash) (sk : SecretKey) :
    oracleCalls h (keygenIdeal sk) = 390078 + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
      padCommit (padOutcome h (skSeedOf sk) 3 0) := by
  show oracleCost false h (keygenIdeal sk) = _
  rw [cost_keygenIdeal, l3HeapBase_false]

/-- Exhaustion: every nonzero trial is paid and no final hash is issued. -/
theorem keygenIdeal_exhausted_cost (h : Hash) (sk : SecretKey)
    (he : padOutcome h (skSeedOf sk) 3 0 = .exhausted) :
    compBlocks h (keygenIdeal sk) = 458172 ∧ oracleCalls h (keygenIdeal sk) = 455612 := by
  constructor
  · rw [compBlocks_keygenIdeal, he]; rfl
  · rw [oracleCalls_keygenIdeal, he]; rfl

/-! ### The signing preamble: one stopped build, then the salt and the loop only on success -/

/-- Charge after the build: nothing on exhaustion; the salt query and the reached run on success. -/
def afterBuild (tail : (PadSpine 3) → Nat) : PadResult (PadSpine 3) → Nat
  | .exhausted => 0
  | .found w => 1 + tail w

theorem afterBuild_exhausted (tail : (PadSpine 3) → Nat) : afterBuild tail .exhausted = 0 := rfl
theorem afterBuild_found (tail : (PadSpine 3) → Nat) (w : (PadSpine 3)) : afterBuild tail (.found w) = 1 + tail w := rfl

private theorem cost_signingFinish_exhausted (m : Bool) (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    oracleCost m h (signingFinish sk msg run .exhausted) = 0 := rfl


private theorem cost_signingFinish_found (m : Bool) (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) (hp : L3Heap) (u : L3RootOutput false) :
    oracleCost m h (signingFinish sk msg run (.found (hp,u))) =
      1 + oracleCost m h (run hp (rOfAns (h (wirePrfMsg (skPrfOf sk) msg)))) := by
  rw [signingFinish,cost_bind,cost_hQuery,blocks_wirePrfMsg,price_one,evalWithAnswerFn_hQuery]

theorem cost_signingPreamble (m : Bool) (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    oracleCost m h (withSigningHeap sk msg run) =
      l3HeapBase m + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
        afterBuild (fun w => oracleCost m h (run ((ordinaryL3Heap h (skSeedOf sk)).freeze w)
          (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))))) (padOutcome h (skSeedOf sk) 3 0) := by
  rw [withSigningHeap_eq,cost_bind,cost_buildL3HeapM,if_neg (by decide : ¬false = true),Nat.add_zero]
  cases hw : padOutcome h (skSeedOf sk) 3 0 with
  | exhausted => rw [eval_buildL3HeapM_exhausted hw,cost_signingFinish_exhausted,afterBuild_exhausted]
  | found w =>
    rw [eval_buildL3HeapM_found hw,cost_signingFinish_found,afterBuild_found,canonL3Heap_of_found hw,frozenL3Heap]

theorem cost_signIdealWithFuel (m : Bool) (h : Hash) (fuel : Nat) (sk : SecretKey) (msg : Message) :
    oracleCost m h (signIdealWithFuel fuel sk msg) =
      l3HeapBase m + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
        afterBuild (fun w => oracleCost m h (signTryLoopMemo (skSeedOf sk) msg
          ((ordinaryL3Heap h (skSeedOf sk)).freeze w)
          (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0 0 [] [])) (padOutcome h (skSeedOf sk) 3 0) :=
  cost_signingPreamble m h sk msg (fun hp r0 => signTryLoopMemo (skSeedOf sk) msg hp r0 fuel 0 0 [] [])

theorem cost_signIdealPlainWithFuel (m : Bool) (h : Hash) (fuel : Nat) (sk : SecretKey) (msg : Message) :
    oracleCost m h (signIdealPlainWithFuel fuel sk msg) =
      l3HeapBase m + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
        afterBuild (fun w => oracleCost m h (signTryLoopPlain (skSeedOf sk) msg
          ((ordinaryL3Heap h (skSeedOf sk)).freeze w)
          (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0)) (padOutcome h (skSeedOf sk) 3 0) :=
  cost_signingPreamble m h sk msg (fun hp r0 => signTryLoopPlain (skSeedOf sk) msg hp r0 fuel 0)

theorem compBlocks_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    compBlocks h (signIdeal sk msg) = 392638 + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
      afterBuild (fun w => compBlocks h (signTryLoopMemo (skSeedOf sk) msg
        ((ordinaryL3Heap h (skSeedOf sk)).freeze w)
        (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) M_FTS 0 0 [] [])) (padOutcome h (skSeedOf sk) 3 0) := by
  rw [← oracleCost_blocks]
  exact cost_signIdealWithFuel true h M_FTS sk msg

theorem oracleCalls_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    oracleCalls h (signIdeal sk msg) = 390078 + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
      afterBuild (fun w => oracleCalls h (signTryLoopMemo (skSeedOf sk) msg
        ((ordinaryL3Heap h (skSeedOf sk)).freeze w)
        (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) M_FTS 0 0 [] [])) (padOutcome h (skSeedOf sk) 3 0) :=
  cost_signIdealWithFuel false h M_FTS sk msg

/-- Exhaustion of the search stops both signers before the salt, for any loop fuel. -/
theorem signIdealWithFuel_exhausted_cost (h : Hash) (sk : SecretKey) (msg : Message) (fuel : Nat)
    (he : padOutcome h (skSeedOf sk) 3 0 = .exhausted) :
    compBlocks h (signIdealWithFuel fuel sk msg) = 458172 ∧
      oracleCalls h (signIdealWithFuel fuel sk msg) = 455612 := by
  constructor
  · rw [← oracleCost_blocks, cost_signIdealWithFuel, he, afterBuild_exhausted]; rfl
  · show oracleCost false h _ = _
    rw [cost_signIdealWithFuel, he, afterBuild_exhausted]; rfl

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

private theorem cost_bgsVerifyRoundM_11 (m : Bool) (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    oracleCost m h (bgsVerifyRoundM gd p 11 childRoot) = 49 := by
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
    oracleCost m h (bgsVerifyRoundM gd p ri childRoot) = 42 := by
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

private theorem cost_bgsVerifyRoundM_0 (m : Bool) (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    oracleCost m h (bgsVerifyRoundM gd p 0 childRoot) = 53 := by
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

private theorem cost_bgsVerifyFtsM (m : Bool) (h : Hash) (gd : GoodDigest) (p : ParsedSig) :
    oracleCost m h (bgsVerifyFtsM gd p) = 525 := by
  unfold bgsVerifyFtsM
  have hrounds : oracleCost m h (bgsVerifyRoundsM gd p BGS_ROUNDS 0) = 522 := by
    change oracleCost m h (bgsVerifyRoundsM gd p 12 0) = 522
    have hmid : ∀ rem cur, rem ≤ 10 →
        oracleCost m h (bgsVerifyRoundsM gd p (rem + 1) cur) = 53 + 42 * rem := by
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
    compBlocks h (bgsVerifyRoundM gd p 11 childRoot) = 49 := by
  rw [← oracleCost_blocks]; exact cost_bgsVerifyRoundM_11 true h gd p childRoot

theorem compBlocks_bgsVerifyRoundM_mid (h : Hash) (gd : GoodDigest) (p : ParsedSig)
    {ri : Nat} (h1 : 1 ≤ ri) (h10 : ri ≤ 10) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p ri childRoot) = 42 := by
  rw [← oracleCost_blocks]; exact cost_bgsVerifyRoundM_mid true h gd p h1 h10 childRoot

theorem compBlocks_bgsVerifyRoundM_0 (h : Hash) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    compBlocks h (bgsVerifyRoundM gd p 0 childRoot) = 53 := by
  rw [← oracleCost_blocks]; exact cost_bgsVerifyRoundM_0 true h gd p childRoot

theorem compBlocks_bgsVerifyMerkleM (h : Hash) (pos : Nat) :
    ∀ auth k idx cur, compBlocks h (bgsVerifyMerkleM pos k idx auth cur) = auth.length := by
  intro auth k idx cur
  rw [← oracleCost_blocks]; exact cost_bgsVerifyMerkleM true h pos auth k idx cur

theorem compBlocks_bgsVerifyFtsM (h : Hash) (gd : GoodDigest) (p : ParsedSig) :
    compBlocks h (bgsVerifyFtsM gd p) = 525 := by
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
        cases restoreTop p.authTopRem x topCarry with
        | none =>
          dsimp only; rw [cost_pure]
          have h9 : htHeight 3 = 9 := rfl
          omega
        | some y =>
          dsimp only
          have h9 : htHeight 3 = 9 := rfl
          by_cases hside : (gd.htLeafAt ly / 256) % 2 = 0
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

/-- Every verification path, in either ledger: `2,290 + 4·(price of a WOTS leaf query)`. -/
theorem cost_verifyIdeal_le (m : Bool) (h : Hash) (pk : PublicKey) (msg : Message) (sig : CompactSig) :
    oracleCost m h (verifyIdeal pk msg sig) ≤ 2290 + 4 * queryPrice m WOTS_LEAF_BLOCKS := by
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

theorem compBlocks_verifyIdeal_le (h : Hash) (pk : PublicKey) (msg : Message) (raw : CompactSig) :
    compBlocks h (verifyIdeal pk msg raw) ≤ VERIFY_COMPS := by
  rw [← oracleCost_blocks]
  exact (cost_verifyIdeal_le true h pk msg raw).trans (by decide)

theorem oracleCalls_verifyIdeal_le (h : Hash) (pk : PublicKey) (msg : Message) (sig : CompactSig) :
    oracleCalls h (verifyIdeal pk msg sig) ≤ 2294 :=
  (cost_verifyIdeal_le false h pk msg sig).trans (by decide)


namespace SignLedger

abbrev BGS_SIGN_BLOCKS : Nat := 573214

def htLeafBlocks : Nat → Nat
  | 2 => 1109
  | _ => 941

def htSibCost : Nat → Nat
  | 0 => 941
  | 1 => 941
  | 2 => 1109
  | _ => 0

def htTreeCost : Nat → Nat
  | 0 => 933777
  | 1 => 933777
  | 2 => 567209
  | _ => 517

private theorem compBlocks_bgsGuardWithSave (h : Hash) (pos ri owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hs : ∀ v, saveE = some v → v ≤ cap) :
    compBlocks h (bgsGuardWithSave pos ri owner depth nodeIdx cap saveE nd) = cap := by
  unfold bgsGuardWithSave
  cases saveE with
  | none => rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_pure, Nat.add_zero]
  | some v =>
    have hv : v ≤ cap := hs v rfl
    rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_bind, compBlocks_bgsGuardChainM,
      compBlocks_pure, Nat.add_zero]; omega

private theorem compBlocks_bgsRound11LeavesM (h : Hash) (skSeed : BitVec 128) (pos owner : Nat)
    (activeLeaf : Option Nat) {d2 : Nat} (hd2 : d2 ≤ capL 2) :
    ∀ rem acc sv,
      compBlocks h (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv) = 41 * rem ∧
      (evalWithAnswerFn h (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv)).1.length =
        acc.length + 2 * rem := by
  intro rem
  induction rem with
  | zero => intro acc sv; simp [bgsRound11LeavesM]
  | succ rem ih =>
    intro acc sv
    have hs0 : ∀ v, (if activeLeaf = some (2 * (2 - (rem + 1))) then some d2 else none) = some v → v ≤ capL 2 := by
      intro v hv
      split at hv
      · exact Option.some.inj hv ▸ hd2
      · cases hv
    have hs1 : ∀ v, (if activeLeaf = some (2 * (2 - (rem + 1)) + 1) then some d2 else none) = some v → v ≤ capL 2 := by
      intro v hv
      split at hv
      · exact Option.some.inj hv ▸ hd2
      · cases hv
    constructor
    · rw [bgsRound11LeavesM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsPrf,
        compBlocks_bind, compBlocks_bgsGuardWithSave _ _ _ _ _ _ _ _ _ hs0,
        compBlocks_bind, compBlocks_bgsGuardWithSave _ _ _ _ _ _ _ _ _ hs1, (ih _ _).1]
      change 1 + (20 + (20 + 41 * rem)) = 41 * (rem + 1); omega
    · rw [bgsRound11LeavesM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
        (ih _ _).2, List.length_cons, List.length_cons]; omega

private theorem compBlocks_bgsRoundGLLeavesM (h : Hash) (pos ri owner : Nat) (nextRoots : List Node) :
    ∀ rem acc,
      compBlocks h (bgsRoundGLLeavesM pos ri owner nextRoots rem acc) = rem ∧
      (evalWithAnswerFn h (bgsRoundGLLeavesM pos ri owner nextRoots rem acc)).length = acc.length + rem := by
  intro rem
  induction rem with
  | zero => intro acc; simp [bgsRoundGLLeavesM]
  | succ rem ih =>
    intro acc
    constructor
    · rw [bgsRoundGLLeavesM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsLeafGL, (ih _).1]; omega
    · rw [bgsRoundGLLeavesM, evalWithAnswerFn_bind, (ih _).2, List.length_cons]; omega

private theorem compBlocks_bgsEdgeGuardListM (h : Hash) (pos ri owner d cap : Nat)
    (sibPos : Option Nat) {ed : Nat} (hed : ed ≤ cap) :
    ∀ j cur acc sv,
      compBlocks h (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv) = cur.length * cap ∧
      (evalWithAnswerFn h (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv)).1.length =
        acc.length + cur.length := by
  intro j cur
  induction cur generalizing j with
  | nil => intro acc sv; simp [bgsEdgeGuardListM]
  | cons nd rest ih =>
    intro acc sv
    have hs : ∀ v, (if sibPos = some j then some ed else none) = some v → v ≤ cap := by
      intro v hv; by_cases hc : sibPos = some j <;> simp [hc] at hv; exact hv ▸ hed
    constructor
    · rw [bgsEdgeGuardListM, compBlocks_bind, compBlocks_bgsGuardWithSave _ _ _ _ _ _ _ _ _ hs,
        (ih (j + 1) _ _).1, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · rw [bgsEdgeGuardListM, evalWithAnswerFn_bind, (ih (j + 1) _ _).2, List.length_cons,
        List.length_cons]; omega

private theorem compBlocks_bgsNodeMergeListM (h : Hash) (pos ri owner d : Nat) :
    ∀ p cur acc,
      compBlocks h (bgsNodeMergeListM pos ri owner d p cur acc) = cur.length / 2 ∧
      (evalWithAnswerFn h (bgsNodeMergeListM pos ri owner d p cur acc)).length = acc.length + cur.length / 2 := by
  intro p cur
  induction cur using List.twoStepInduction generalizing p with
  | nil => intro acc; simp [bgsNodeMergeListM]
  | singleton x => intro acc; simp [bgsNodeMergeListM]
  | cons_cons l r rest ih =>
    intro acc
    constructor
    · rw [bgsNodeMergeListM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsNode, (ih (p + 1) _).1,
        List.length_cons, List.length_cons]; omega
    · rw [bgsNodeMergeListM, evalWithAnswerFn_bind, (ih (p + 1) _).2,
        List.length_cons, List.length_cons, List.length_cons]; omega

private theorem compBlocks_bgsClimbOwnerM (h : Hash) (pos ri owner L : Nat)
    (activeLeaf : Option Nat) (digs : List Nat)
    (hdigs : ∀ d < L, digs.getD d 0 ≤ bgsRoundCap ri d) :
    ∀ rem k cur edges, k + rem = L → cur.length = 2 ^ rem →
      compBlocks h (bgsClimbOwnerM pos ri owner L activeLeaf digs rem k cur edges) =
        ∑ j ∈ Finset.range rem, (2 ^ (rem - j) * bgsRoundCap ri (rem - 1 - j) + 2 ^ (rem - 1 - j)) := by
  intro rem
  induction rem with
  | zero => intro k cur edges _ _; simp [bgsClimbOwnerM]
  | succ rem ih =>
    intro k cur edges hk hlen
    have hd : L - 1 - k = rem := by omega
    have hed : digs.getD (L - 1 - k) 0 ≤ bgsRoundCap ri (L - 1 - k) := hdigs _ (by omega)
    let edgeOut := (evalWithAnswerFn h (bgsEdgeGuardListM pos ri owner (L - 1 - k) (bgsRoundCap ri (L - 1 - k))
        (activeLeaf.map fun al => (al / 2 ^ k) ^^^ 1) (digs.getD (L - 1 - k) 0) 0 cur [] none)).1
    have hE := compBlocks_bgsEdgeGuardListM h pos ri owner (L - 1 - k) (bgsRoundCap ri (L - 1 - k))
      (activeLeaf.map fun al => (al / 2 ^ k) ^^^ 1) hed 0 cur [] none
    have hELen : edgeOut.length = 2 ^ (rem + 1) := by
      rw [hE.2, List.length_nil, Nat.zero_add, hlen]
    have hM := compBlocks_bgsNodeMergeListM h pos ri owner (L - 1 - k) 0 edgeOut []
    have hMLen : (evalWithAnswerFn h (bgsNodeMergeListM pos ri owner (L - 1 - k) 0 edgeOut [])).length = 2 ^ rem := by
      rw [hM.2, List.length_nil, Nat.zero_add, hELen, pow_succ]; omega
    rw [bgsClimbOwnerM, compBlocks_bind, hE.1, hlen, compBlocks_bind, hM.1, hELen,
      ih (k + 1) _ _ (by omega) hMLen, hd, Finset.sum_range_succ']
    have hdiv : 2 ^ (rem + 1) / 2 = 2 ^ rem := by rw [pow_succ]; omega
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, hdiv]
    have hsumEq : (∑ x ∈ Finset.range rem, (2 ^ (rem - x) * bgsRoundCap ri (rem - (x + 1)) + 2 ^ (rem - (x + 1)))) =
        ∑ j ∈ Finset.range rem, (2 ^ (rem - j) * bgsRoundCap ri (rem - 1 - j) + 2 ^ (rem - 1 - j)) := by
      apply Finset.sum_congr rfl; intro x _; simp only [Nat.sub_sub, Nat.add_comm]
    rw [hsumEq]
    omega

private def bgsOwnerBlocks (ri : Nat) : Nat :=
  if ri = 11 then 169 else if ri = 0 then 321 else 205

private theorem gd_roundDigits_le' (gd : GoodDigest) (ri : Nat) :
    ∀ d < bgsRoundL ri, (gd.roundDigits ri).getD d 0 ≤ bgsRoundCap ri d := by
  intro d hd
  by_cases h0 : ri = 0
  · subst h0; exact BgsCode.r0Digit_le gd.rk0 ⟨d, hd⟩
  · by_cases h11 : ri = 11
    · subst h11; exact BgsCode.rLDigit_le gd.rk11 ⟨d, by unfold bgsRoundL at hd; simp at hd; omega⟩
    · have hd4 : d < 4 := by unfold bgsRoundL at hd; simp [h11] at hd; exact hd
      unfold GoodDigest.roundDigits bgsRoundCap
      simp only [h0, h11, ↓reduceIte]
      by_cases hr : ri - 1 < 10
      · rw [dif_pos hr]; exact BgsCode.rMDigit_le (gd.rkM ⟨ri - 1, hr⟩) ⟨d, hd4⟩
      · rw [dif_neg hr]; simp

private theorem gd_round11_d2_le' (gd : GoodDigest) :
    (gd.roundDigits 11).getD 2 0 ≤ capL 2 :=
  BgsCode.rLDigit_le gd.rk11 ⟨2, by decide⟩

private theorem compBlocks_bgsBuildOwnerM (h : Hash) (skSeed : BitVec 128) (pos ri owner : Nat)
    (nextRoots : List Node) (activeLeaf : Option Nat) (gd : GoodDigest) (_hri : ri < 12) :
    compBlocks h (bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf (gd.roundDigits ri)) =
      bgsOwnerBlocks ri := by
  have hdigs : ∀ d < bgsRoundL ri, (gd.roundDigits ri).getD d 0 ≤ bgsRoundCap ri d :=
    gd_roundDigits_le' gd ri
  unfold bgsBuildOwnerM; dsimp only
  by_cases h11 : ri = 11
  · subst h11
    have hd2 : (gd.roundDigits 11).getD 2 0 ≤ capL 2 := gd_round11_d2_le' gd
    have hl := compBlocks_bgsRound11LeavesM h skSeed pos owner activeLeaf hd2 2 [] none
    have hlen : (evalWithAnswerFn h (bgsRound11LeavesM skSeed pos owner activeLeaf ((gd.roundDigits 11).getD 2 0) 2 [] none)).1.length = 2 ^ 2 := by
      rw [hl.2]; decide
    simp only [↓reduceIte, bgsRoundL]
    rw [compBlocks_bind, hl.1, compBlocks_bind,
      compBlocks_bgsClimbOwnerM h pos 11 owner 2 activeLeaf _ hdigs 2 0 _ [] (by decide) hlen,
      compBlocks_pure, Nat.add_zero]
    decide
  · have hl := compBlocks_bgsRoundGLLeavesM h pos ri owner nextRoots 16 []
    have hlen : (evalWithAnswerFn h (bgsRoundGLLeavesM pos ri owner nextRoots 16 [])).length = 2 ^ 4 := by
      rw [hl.2]; decide
    have hL4 : bgsRoundL ri = 4 := by simp [bgsRoundL, h11]
    have hdigs4 : ∀ d < 4, (gd.roundDigits ri).getD d 0 ≤ bgsRoundCap ri d := by simpa [hL4] using hdigs
    simp only [h11, ↓reduceIte, bgsRoundL]
    rw [compBlocks_bind, hl.1, compBlocks_bind, compBlocks_pure, Nat.zero_add,
      evalWithAnswerFn_pure, compBlocks_bind,
      compBlocks_bgsClimbOwnerM h pos ri owner 4 activeLeaf _ hdigs4 4 0 _ [] (by decide) hlen,
      compBlocks_pure, Nat.add_zero]
    by_cases h0 : ri = 0
    · subst h0; decide
    · have hcap : ∀ d, bgsRoundCap ri d = capM d := fun d => by simp [bgsRoundCap, h0, h11]
      simp only [hcap, bgsOwnerBlocks, h11, h0, ↓reduceIte]
      decide

private theorem compBlocks_bgsBuildRoundOwnersM (h : Hash) (skSeed : BitVec 128)
    (pos ri nOwners openOwner targetLeaf : Nat) (nextRoots : List Node) (gd : GoodDigest) (hri : ri < 12) :
    ∀ rem roots g eds,
      compBlocks h (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots
          (gd.roundDigits ri) rem roots g eds) = rem * bgsOwnerBlocks ri ∧
      (evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots
          (gd.roundDigits ri) rem roots g eds)).1.length = roots.length + rem := by
  intro rem
  induction rem with
  | zero => intro roots g eds; simp [bgsBuildRoundOwnersM]
  | succ rem ih =>
    intro roots g eds
    constructor
    · rw [bgsBuildRoundOwnersM, compBlocks_bind,
        compBlocks_bgsBuildOwnerM h skSeed pos ri _ nextRoots _ gd hri, (ih _ _ _).1,
        Nat.add_mul, Nat.one_mul]; omega
    · rw [bgsBuildRoundOwnersM, evalWithAnswerFn_bind, (ih _ _ _).2, List.length_cons]; omega

private theorem compBlocks_bgsBuildMiddleRoundsM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem nextRoots edgesAcc, rem ≤ 10 →
      compBlocks h (bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc) = rem * (256 * 205) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [bgsBuildMiddleRoundsM]
  | succ rem ih =>
    intro nextRoots edgesAcc hrem
    have hri : rem + 1 < 12 := by omega
    have hcb := (compBlocks_bgsBuildRoundOwnersM h skSeed gd.posNat (rem + 1) 256 (gd.owner (rem + 1))
      (gd.leaf (rem + 1)) nextRoots gd hri 256 [] none []).1
    have hob : bgsOwnerBlocks (rem + 1) = 205 := by
      unfold bgsOwnerBlocks; rw [if_neg (by omega), if_neg (by omega)]
    rw [bgsBuildMiddleRoundsM, compBlocks_bind, hcb, hob, ih _ _ (by omega), Nat.add_mul, Nat.one_mul]
    omega

private theorem compBlocks_bgsMerklePairM (h : Hash) (pos k : Nat) :
    ∀ p cur acc,
      compBlocks h (bgsMerklePairM pos k p cur acc) = cur.length / 2 ∧
      (evalWithAnswerFn h (bgsMerklePairM pos k p cur acc)).length = acc.length + cur.length / 2 := by
  intro p cur
  induction cur using List.twoStepInduction generalizing p with
  | nil => intro acc; simp [bgsMerklePairM]
  | singleton x => intro acc; simp [bgsMerklePairM]
  | cons_cons l r rest ih =>
    intro acc
    constructor
    · rw [bgsMerklePairM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerkle, (ih (p + 1) _).1,
        List.length_cons, List.length_cons]; omega
    · rw [bgsMerklePairM, evalWithAnswerFn_bind, (ih (p + 1) _).2,
        List.length_cons, List.length_cons, List.length_cons]; omega

private theorem compBlocks_bgsMerkleReduceM (h : Hash) (pos : Nat) :
    ∀ rem k idx cur auth, cur.length = 2 ^ (rem + 1) →
      compBlocks h (bgsMerkleReduceM pos rem k idx cur auth) = 2 ^ (rem + 1) - 2 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro k idx cur auth hlen
    have hp := compBlocks_bgsMerklePairM h pos k 0 cur []
    have hlenNxt : (evalWithAnswerFn h (bgsMerklePairM pos k 0 cur [])).length = 2 ^ (rem + 1) := by
      rw [hp.2, List.length_nil, Nat.zero_add, hlen, pow_succ]; omega
    rw [bgsMerkleReduceM, compBlocks_bind, hp.1, hlen, ih (k + 1) _ _ _ hlenNxt, pow_succ]
    have hge : 2 ≤ 2 ^ (rem + 1) := by
      have : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]; omega
    omega

theorem compBlocks_bgsSignFtsM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    compBlocks h (bgsSignFtsM skSeed gd) = BGS_SIGN_BLOCKS := by
  unfold bgsSignFtsM
  rw [compBlocks_bind,
    (compBlocks_bgsBuildRoundOwnersM h skSeed gd.posNat 11 256 (gd.owner 11) (gd.leaf 11)
      [] gd (by decide) 256 [] none []).1]
  rcases evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed gd.posNat 11 256 (gd.owner 11) (gd.leaf 11)
      [] (gd.roundDigits 11) 256 [] none []) with ⟨roots11, _, eds11⟩
  dsimp only
  rw [compBlocks_bind, compBlocks_bgsBuildMiddleRoundsM h skSeed gd 10 roots11 eds11 le_rfl]
  rcases evalWithAnswerFn h (bgsBuildMiddleRoundsM skSeed gd 10 roots11 eds11) with ⟨roots1, _⟩
  dsimp only
  have hr0 := compBlocks_bgsBuildRoundOwnersM h skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0)
    roots1 gd (by decide) 16 [] none []
  rw [compBlocks_bind, hr0.1]
  have hlen0 : (evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0)
      roots1 (gd.roundDigits 0) 16 [] none [])).1.length = 2 ^ (3 + 1) := by
    simpa using hr0.2
  rcases hres0 : evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0)
      roots1 (gd.roundDigits 0) 16 [] none []) with ⟨roots0, _, _⟩
  rw [hres0] at hlen0; dsimp only at hlen0 ⊢
  rw [compBlocks_bind, show BGS_U_LOG - 1 = 3 by decide,
    compBlocks_bgsMerkleReduceM h gd.posNat 3 0 gd.uInit.val roots0 [] hlen0,
    compBlocks_pure, Nat.add_zero]
  decide

/-! ### 3. Exact Block Counts for `htLeafM`, `htSubtreeM`, and `htLeafSkipM` -/

private theorem compBlocks_htLeafOneChainM (h : Hash) (layer tree lf ch : Nat)
    (digs : Option WotsDigits) (sd : Node)
    (hv : ∀ v, digs = some v → wotsNat v ch ≤ htW layer - 1) :
    compBlocks h (htLeafOneChainM layer tree lf ch digs sd) = htW layer - 1 := by
  unfold htLeafOneChainM
  cases digs with
  | none => rw [compBlocks_bind, compBlocks_htChainM, compBlocks_pure, Nat.add_zero]
  | some v =>
    have hle := hv v rfl
    rw [compBlocks_bind, compBlocks_htChainM, compBlocks_bind, compBlocks_htChainM,
      compBlocks_pure, Nat.add_zero]; omega

private theorem compBlocks_htLeafPairsM (h : Hash) (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : Option WotsDigits) (hv : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1) :
    ∀ rem endsAcc midsAcc,
      compBlocks h (htLeafPairsM skSeed layer tree lf nPairs digs rem endsAcc midsAcc) =
        ∑ j ∈ Finset.range rem,
          let pair := nPairs - (rem - j)
          1 + (if 2 * pair < htL layer then htW layer - 1 else 0) +
              (if 2 * pair + 1 < htL layer then htW layer - 1 else 0) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [htLeafPairsM]
  | succ rem ih =>
    intro endsAcc midsAcc
    rw [htLeafPairsM, compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt]
    dsimp only
    by_cases hc0 : 2 * (nPairs - (rem + 1)) < htL layer <;>
    by_cases hc1 : 2 * (nPairs - (rem + 1)) + 1 < htL layer
    · simp only [hc0, hc1, ↓reduceIte, compBlocks_bind,
        compBlocks_htLeafOneChainM h layer tree lf _ digs _ (fun v hv' => hv v hv' _ hc0),
        compBlocks_htLeafOneChainM h layer tree lf _ digs _ (fun v hv' => hv v hv' _ hc1),
        ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, compBlocks_bind,
        compBlocks_htLeafOneChainM h layer tree lf _ digs _ (fun v hv' => hv v hv' _ hc0),
        compBlocks_pure, ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, compBlocks_bind,
        compBlocks_htLeafOneChainM h layer tree lf _ digs _ (fun v hv' => hv v hv' _ hc1),
        compBlocks_pure, ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, compBlocks_bind, compBlocks_pure, ih,
        Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega

theorem compBlocks_htLeafM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat)
    (digs : Option WotsDigits) (hv : ∀ v, digs = some v → wotsValidX layer v) :
    compBlocks h (htLeafM skSeed layer tree lf digs) = htLeafBlocks layer := by
  have hv' : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1 := by
    intro v hveq c hc
    have hc22 : c < 22 := lt_of_lt_of_le hc (htL_le_22 layer)
    have hlt := (hv v hveq).1.1 ⟨c, hc22⟩
    have hnat : wotsNat v c = (v ⟨c, hc22⟩).val := by simp [wotsNat, hc22]
    rw [hnat]; omega
  unfold htLeafM
  rw [compBlocks_bind, compBlocks_htLeafPairsM h skSeed layer tree lf _ digs hv',
    compBlocks_bind, compBlocks_hQuery, blocks_wireWotsLeaf, compBlocks_pure, Nat.add_zero]
  rcases layer with _ | _ | _ | k <;> simp only [htL, htW, htLeafBlocks, WOTS_LEAF_BLOCKS] <;> decide

theorem compBlocks_htLeafSkipM_3 (h : Hash) (skSeed : BitVec 128) (tree lf : Nat)
    (digs : WotsDigits) (hv : wotsValidX 3 digs) :
    compBlocks h (htLeafSkipM skSeed 3 tree lf digs) = htTreeCost 3 := by
  have hgo : ∀ rem midsAcc, rem ≤ 11 →
      compBlocks h (htLeafSkipPairsM skSeed 3 tree lf 11 digs rem midsAcc) =
        ∑ j ∈ Finset.range rem,
          let pair := 11 - (rem - j)
          1 + (42 - wotsNat digs (2 * pair)) + (42 - wotsNat digs (2 * pair + 1)) := by
    intro rem
    induction rem with
    | zero => intro _ _; simp [htLeafSkipPairsM]
    | succ rem ih =>
      intro midsAcc hrem
      have hc0 : 2 * (11 - (rem + 1)) < htL 3 := by simp [htL]; omega
      have hc1 : 2 * (11 - (rem + 1)) + 1 < htL 3 := by simp [htL]; omega
      rw [htLeafSkipPairsM, compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt]
      dsimp only
      rw [if_pos hc0, compBlocks_bind, compBlocks_htChainM, compBlocks_bind, compBlocks_pure,
        Nat.zero_add, evalWithAnswerFn_pure, if_pos hc1, compBlocks_bind, compBlocks_htChainM,
        compBlocks_bind, compBlocks_pure, Nat.zero_add, evalWithAnswerFn_pure,
        ih _ (by omega), Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, htW]
      omega
  unfold htLeafSkipM
  rw [show (htL 3 + 1) / 2 = 11 by decide, hgo 11 [] le_rfl]
  have hlt : ∀ c < 22, wotsNat digs c ≤ 42 := fun c hc => by
    have hlt' := hv.1.1 ⟨c, hc⟩
    have hnat : wotsNat digs c = (digs ⟨c, hc⟩).val := by simp [wotsNat, hc]
    rw [hnat]; simp [htW] at hlt'; omega
  have hsplit : (∑ j ∈ Finset.range 11,
      (1 + (42 - wotsNat digs (2 * (11 - (11 - j)))) + (42 - wotsNat digs (2 * (11 - (11 - j)) + 1)))) =
      11 + 22 * 42 - ∑ c ∈ Finset.range 22, wotsNat digs c := by
    have hsum2 : ∑ c ∈ Finset.range 22, wotsNat digs c =
        ∑ j ∈ Finset.range 11, (wotsNat digs (2 * j) + wotsNat digs (2 * j + 1)) := by
      have aux : ∀ n, ∑ c ∈ Finset.range (2 * n), wotsNat digs c =
          ∑ j ∈ Finset.range n, (wotsNat digs (2 * j) + wotsNat digs (2 * j + 1)) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ih]; omega
      exact aux 11
    rw [hsum2]
    have haux : ∀ n ≤ 11, (∑ j ∈ Finset.range n, (1 + (42 - wotsNat digs (2 * j)) + (42 - wotsNat digs (2 * j + 1)))) +
        (∑ j ∈ Finset.range n, (wotsNat digs (2 * j) + wotsNat digs (2 * j + 1))) = 85 * n := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h0 := hlt (2 * n) (by omega)
        have h1 := hlt (2 * n + 1) (by omega)
        have hi := ih (by omega)
        omega
    have hrew : (∑ j ∈ Finset.range 11,
        (1 + (42 - wotsNat digs (2 * (11 - (11 - j)))) + (42 - wotsNat digs (2 * (11 - (11 - j)) + 1)))) =
        ∑ j ∈ Finset.range 11, (1 + (42 - wotsNat digs (2 * j)) + (42 - wotsNat digs (2 * j + 1))) := by
      apply Finset.sum_congr rfl; intro j hj
      have hj11 : j < 11 := Finset.mem_range.mp hj
      rw [show 11 - (11 - j) = j by omega]
    rw [hrew]
    have h11 := haux 11 le_rfl
    omega
  rw [hsplit]
  have hV : ∑ c ∈ Finset.range 22, wotsNat digs c = 418 := by
    rw [← Fin.sum_univ_eq_sum_range (fun c => wotsNat digs c) 22]
    have heq : (∑ i : Fin 22, wotsNat digs i.val) = wotsSum digs := by
      unfold wotsSum
      apply Finset.sum_congr rfl; intro i _
      simp [wotsNat, i.isLt]
    rw [heq]; exact hv.1.2.2
  rw [hV]; decide

private theorem compBlocks_htSubtreeM (h : Hash) (skSeed : BitVec 128) (layer tree targetLf : Nat)
    (digs : WotsDigits) (hv : wotsValidX layer digs) (precompSib : Nat) (precompNode : Node) :
    ∀ k base,
      compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode k base) =
        (∑ i ∈ Finset.range (2 ^ k),
          if base + i = precompSib then 0
          else if base + i < htN layer then htLeafBlocks layer
          else 7) + (2 ^ k - 1) := by
  intro k
  induction k with
  | zero =>
    intro base
    rw [htSubtreeM]
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.add_zero, Nat.sub_self]
    by_cases h1 : base = precompSib
    · simp [h1]
    · by_cases h2 : base < htN layer
      · by_cases h3 : base = targetLf
        · rw [if_neg h1, if_pos h2, if_pos h3, if_neg h1, if_pos h2, compBlocks_bind, compBlocks_pure, Nat.add_zero]
          exact compBlocks_htLeafM h skSeed layer tree base (some digs) (fun v hveq => by
            cases Option.some.inj hveq; exact hv)
        · rw [if_neg h1, if_pos h2, if_neg h3, if_neg h1, if_pos h2, compBlocks_bind, compBlocks_pure, Nat.add_zero]
          exact compBlocks_htLeafM h skSeed layer tree base none (fun _ hc => by cases hc)
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, compBlocks_bind, compBlocks_htPadLeafM, compBlocks_pure, Nat.add_zero]
  | succ k ih =>
    intro base
    rw [htSubtreeM, compBlocks_bind, ih base, compBlocks_bind, ih (base + 2 ^ k),
      compBlocks_bind, compBlocks_hQuery, blocks_wireH]
    have hp : ∀ (a b c : Node × List Node × Option (List Node)),
        compBlocks h (if base ≤ targetLf ∧ targetLf < base + 2 * 2 ^ k then
          if targetLf < base + 2 ^ k then pure a else pure b else pure c) = 0 := by
      intro a b c; split_ifs <;> rfl
    rw [hp, Nat.add_zero]
    have hsplit : (∑ i ∈ Finset.range (2 ^ (k + 1)),
        if base + i = precompSib then 0 else if base + i < htN layer then htLeafBlocks layer else 7) =
        (∑ i ∈ Finset.range (2 ^ k),
          if base + i = precompSib then 0 else if base + i < htN layer then htLeafBlocks layer else 7) +
        (∑ i ∈ Finset.range (2 ^ k),
          if base + 2 ^ k + i = precompSib then 0 else if base + 2 ^ k + i < htN layer then htLeafBlocks layer else 7) := by
      rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
      congr 1; apply Finset.sum_congr rfl; intro i _; simp only [Nat.add_assoc]
    rw [hsplit]
    have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega

theorem compBlocks_htSubtreeM_pair (h : Hash) (skSeed : BitVec 128) (layer tree targetLf : Nat)
    (hly : layer < 3) (digs : WotsDigits) (hv : wotsValidX layer digs)
    (precompSib : Nat) (hsib : precompSib < htN layer) (precompNode : Node) :
    compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode (htHeight layer - 1) 0) +
      compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode (htHeight layer - 1) (2 ^ (htHeight layer - 1))) =
      htTreeCost layer := by
  rw [compBlocks_htSubtreeM h skSeed layer tree targetLf digs hv precompSib precompNode,
    compBlocks_htSubtreeM h skSeed layer tree targetLf digs hv precompSib precompNode]
  have hsumAll :
      (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
        if 0 + i = precompSib then 0 else if 0 + i < htN layer then htLeafBlocks layer else 7) +
      (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
        if 2 ^ (htHeight layer - 1) + i = precompSib then 0
        else if 2 ^ (htHeight layer - 1) + i < htN layer then htLeafBlocks layer else 7) =
      (htN layer - 1) * htLeafBlocks layer + (2 ^ htHeight layer - htN layer) * 7 := by
    have hpow : 2 ^ (htHeight layer - 1) + 2 ^ (htHeight layer - 1) = 2 ^ htHeight layer := by
      have hh : 1 ≤ htHeight layer := by
        have : layer = 0 ∨ layer = 1 ∨ layer = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel hh]
    have hcombine :
        (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
          if 0 + i = precompSib then 0 else if 0 + i < htN layer then htLeafBlocks layer else 7) +
        (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
          if 2 ^ (htHeight layer - 1) + i = precompSib then 0
          else if 2 ^ (htHeight layer - 1) + i < htN layer then htLeafBlocks layer else 7) =
        ∑ i ∈ Finset.range (2 ^ htHeight layer),
          if i = precompSib then 0 else if i < htN layer then htLeafBlocks layer else 7 := by
      rw [← hpow, Finset.sum_range_add]
      congr 1; apply Finset.sum_congr rfl; intro i _; simp only [Nat.zero_add]
    rw [hcombine]
    have hnLe : htN layer ≤ 2 ^ htHeight layer := htN_le_pow layer
    have hsplitN : ∑ i ∈ Finset.range (2 ^ htHeight layer),
        (if i = precompSib then 0 else if i < htN layer then htLeafBlocks layer else 7) =
        (∑ i ∈ Finset.range (htN layer), if i = precompSib then 0 else htLeafBlocks layer) +
        (∑ _i ∈ Finset.range (2 ^ htHeight layer - htN layer), 7) := by
      conv_lhs => rw [← Nat.add_sub_of_le hnLe, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl; intro i hi
        have hlt : i < htN layer := Finset.mem_range.mp hi
        simp [hlt]
      · apply Finset.sum_congr rfl; intro i _
        have hge : ¬ (htN layer + i < htN layer) := by omega
        have hne : htN layer + i ≠ precompSib := by omega
        simp [hne, hge]
    rw [hsplitN, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hsub1 : (∑ i ∈ Finset.range (htN layer), if i = precompSib then 0 else htLeafBlocks layer) +
        htLeafBlocks layer = htN layer * htLeafBlocks layer := by
      have hadd := Finset.add_sum_erase (Finset.range (htN layer))
        (fun i => if i = precompSib then 0 else htLeafBlocks layer) (Finset.mem_range.mpr hsib)
      simp only [↓reduceIte, zero_add] at hadd
      rw [← hadd]
      have hcongr : ∑ i ∈ (Finset.range (htN layer)).erase precompSib,
          (if i = precompSib then 0 else htLeafBlocks layer) =
          ∑ _i ∈ (Finset.range (htN layer)).erase precompSib, htLeafBlocks layer := by
        apply Finset.sum_congr rfl; intro i hi
        have hne : i ≠ precompSib := (Finset.mem_erase.mp hi).1
        simp [hne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hsib),
        Finset.card_range, smul_eq_mul]
      have hpos : 1 ≤ htN layer := by omega
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    have h1 : (htN layer - 1) * htLeafBlocks layer + htLeafBlocks layer = htN layer * htLeafBlocks layer := by
      have hpos : 1 ≤ htN layer := by omega
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    omega
  have h1 : (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
        if 0 + i = precompSib then 0 else if 0 + i < htN layer then htLeafBlocks layer else 7) +
      (2 ^ (htHeight layer - 1) - 1) +
      ((∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
        if 2 ^ (htHeight layer - 1) + i = precompSib then 0
        else if 2 ^ (htHeight layer - 1) + i < htN layer then htLeafBlocks layer else 7) +
      (2 ^ (htHeight layer - 1) - 1)) =
      (htN layer - 1) * htLeafBlocks layer + (2 ^ htHeight layer - htN layer) * 7 +
        2 * (2 ^ (htHeight layer - 1) - 1) := by omega
  rw [h1]
  have hcases : layer = 0 ∨ layer = 1 ∨ layer = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide


end SignLedger

def padExtraBlocks (l t : Nat) : Nat := if l < 3 ∧ padEnabled l = true then padJoins l*t else 0
abbrev padExtraCalls (l t : Nat) : Nat := padExtraBlocks l t

private def draws {α : Type} (fuel start : Nat) : Option (Nat × α) → Nat
  | none => fuel
  | some (ctr,_) => ctr+1-start

private theorem blocksCounter {α : Type} (h : Hash) (q : Nat → Query) (d : BitVec 256 → Option α)
    (one : ∀ c, (q c).blocks = 1) (fuel start : Nat) :
    compBlocks h (searchLoop q d fuel start) = draws fuel start (evalWithAnswerFn h (searchLoop q d fuel start)) := by
  induction fuel generalizing start with
  | zero => rw [searchLoop,compBlocks_pure,evalWithAnswerFn_pure,draws]
  | succ n ih =>
    rw [searchLoop,compBlocks_bind,compBlocks_hQuery,one,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]
    cases hd : d (h (q start)) with
    | some a => rw [compBlocks_pure,evalWithAnswerFn_pure,draws]; omega
    | none =>
      rw [ih]
      generalize hr : evalWithAnswerFn h (searchLoop q d n (start+1)) = r
      cases r with
      | none =>
        change 1 + n = n + 1
        exact Nat.add_comm 1 n
      | some cd =>
        obtain ⟨ctr,v⟩ := cd
        have lo : start + 1 ≤ ctr :=
          (evalWithAnswerFn_searchLoop_some h q d n (start+1) (ctr,v) hr).1
        change 1 + (ctr + 1 - (start + 1)) = ctr + 1 - start
        omega

private theorem blocks_auth0M (h : Hash) (s : BitVec 128) (hp : L3Heap) (l u lf : Nat) (hl : l < 4) :
    compBlocks h (auth0M s hp l u lf) = SignLedger.htSibCost l := by
  unfold auth0M
  by_cases he : l = 3
  · subst l; rw [if_pos rfl,compBlocks_pure]; rfl
  · rw [if_neg he,compBlocks_bind,SignLedger.compBlocks_htLeafM _ _ _ _ _ none (by rintro v ⟨⟩),
      compBlocks_pure,Nat.add_zero]
    interval_cases l <;> first | decide | contradiction

private theorem blocks_halfWalkM (h : Hash) (s : BitVec 128) (l u lf : Nat) (ds : WotsDigits)
    (hv : wotsValidX l ds) (hf : lf < htN l) (base : Nat) (hb : base%2^(htHeight l-1)=0) :
    compBlocks h (halfWalkM s l u lf ds (htCanonAuth0 h s l u lf) base) =
      compBlocks h (htSubtreeM s l u lf ds (lf ^^^ 1) (htCanonAuth0 h s l u lf) (htHeight l-1) base) := by
  unfold halfWalkM
  split
  · unfold htCanonAuth0
    have trace := (eval_htSubtreeCapM_spec h s l u lf ds hv _ (nat_xor_one_self_ne lf).symm hf _ base hb).2
    rw [compBlocks_eq_sum_queryTrace, compBlocks_eq_sum_queryTrace]
    exact congrArg (fun qs : List Query => (qs.map Query.blocks).sum) trace
  · rw [compBlocks_bind,compBlocks_pure,Nat.add_zero]

private theorem blocks_afterWalkM (h : Hash) (s : BitVec 128) (l u lf c ar : Nat) (ds : WotsDigits) (hl : l < 3) :
    let pq := fun j => (halfOutput h s l u lf ds j,halfCaptures h s l u j)
    compBlocks h (afterWalkM l u lf c ar ds (pq 0) (pq 1)) = padExtraBlocks l (padPaid (padOutcome h s l u)) := by
  dsimp only
  unfold afterWalkM padExtraBlocks
  cases en : padEnabled l with
  | false => rw [if_neg (by decide : ¬false=true),if_neg (by simp),compBlocks_pure]
  | true =>
    rw [if_pos rfl,if_pos ⟨hl,rfl⟩,compBlocks_bind,compBlocks_pure,Nat.add_zero,compBlocks_searchPadM]
    rw [halfCaptures_inputs h s l u en,eval_searchPadM_ordinary h s l u en]

def counterBill (padOnly : Bool) (l t : Nat) : Option (Nat × WotsDigits) → Nat
  | none => if padOnly then 0 else htMaxCtr l
  | some (ctr,_) => (if padOnly then 0 else ctr+1+SignLedger.htTreeCost l) + padExtraBlocks l t

def layerBill (padOnly : Bool) (h : Hash) (s : BitVec 128) (gd : GoodDigest) (l : Nat) (x y : Node) : Nat :=
  let u := htTree l gd.posNat
  (if padOnly then 0 else SignLedger.htSibCost l) +
    counterBill padOnly l (padPaid (padOutcome h s l u)) (htWotsOutcome h s l u (gd.htLeafAt l) x y)

private theorem add_paired_blocks (sib count extra : Nat) {left right tree : Nat}
    (pair : left + right = tree) :
    sib + (count + (left + (right + extra))) = sib + ((count + tree) + extra) := by
  rw [← Nat.add_assoc left right extra, pair, Nat.add_assoc count tree extra]

theorem compBlocks_signHtLayerM (h : Hash) (s : BitVec 128) (gd : GoodDigest) {l : Nat} (hl : l < 4) (x y : Node) :
    compBlocks h (signHtLayerM s (canonL3Heap h s) gd l x y) = layerBill false h s gd l x y := by
  rw [signHtLayerM,signHtLayerWith_eq,compBlocks_bind,compBlocks_pure,Nat.add_zero,
    layerChoiceM_eq,compBlocks_bind,blocks_auth0M _ _ _ _ _ _ hl,eval_auth0M h s gd hl,
    compBlocks_bind,eval_htWotsProgram]
  let u := htTree l gd.posNat
  let lf := gd.htLeafAt l
  have hf : lf < htN l := gd_htLeafAt_lt gd hl
  have price : compBlocks h (htWotsProgram l u lf x y (htCanonAuth0 h s l u lf)) =
      draws (htMaxCtr l) 0 (htWotsOutcome h s l u lf x y) := by
    rw [←eval_htWotsProgram,htWotsProgram,blocksCounter h _ _ (fun _ => blocks_wireHWots ..)]
  rw [price,layerBill,if_neg (by decide : ¬false=true)]
  cases hw : htWotsOutcome h s l u lf x y with
  | none => rw [draws,afterCounterM,compBlocks_pure,counterBill,Nat.add_zero,if_neg (by decide : ¬false=true)]
  | some cd =>
    obtain ⟨ctr,ds⟩ := cd
    have hv := (htWotsOutcome_some hw).2.2
    rw [draws,counterBill,afterCounterM,if_neg (by decide : ¬false=true),Nat.sub_zero]
    by_cases hlo : l < 3
    · rw [if_pos hlo,compBlocks_bind,blocks_halfWalkM _ _ _ _ _ _ hv hf _ (Nat.zero_mod _)]
      have pl := eval_halfWalkM h s l u lf ds 0 hv hf
      have pr := eval_halfWalkM h s l u lf ds 1 hv hf
      rw [Nat.zero_mul] at pl
      rw [Nat.one_mul] at pr
      rw [pl,compBlocks_bind,blocks_halfWalkM _ _ _ _ _ _ hv hf _ (Nat.mod_self _),pr,
        blocks_afterWalkM _ _ _ _ _ _ _ _ hlo]
      have pair := SignLedger.compBlocks_htSubtreeM_pair h s l u lf hlo ds hv (lf ^^^ 1)
        (nat_xor_one_lt_even (htN_even l) hf) (htCanonAuth0 h s l u lf)
      exact add_paired_blocks (SignLedger.htSibCost l) (ctr+1) (padExtraBlocks l (padPaid (padOutcome h s l u))) pair
    · obtain rfl : l = 3 := by omega
      rw [if_neg hlo,compBlocks_bind,SignLedger.compBlocks_htLeafSkipM_3 _ _ _ _ _ hv,compBlocks_pure,
        padExtraBlocks,if_neg (by omega)]
      omega

/-- The continuation consumes just the selected pair. A pad failure, like a WOTS
failure, has no further layer in this attempt. Only the WOTS failure can retry. -/
def reachedCharge (next : Node → Node → Nat) : LayerChoice → Nat
  | .usable (_,_,_,_,_,x,y) => next x y
  | .padMiss _ | .wotsMiss => 0

def stageBill (padOnly : Bool) (h : Hash) (s : BitVec 128) (gd : GoodDigest)
    (l : Nat) (x y : Node) (next : Node → Node → Nat) : Nat :=
  layerBill padOnly h s gd l x y + reachedCharge next (layerChoice h s gd l x y)

def attemptBill (padOnly : Bool) (h : Hash) (s : BitVec 128) (gd : GoodDigest) : Nat :=
  let step := stageBill padOnly h s gd
  let b := bgsTopPair h s gd.posNat
  (if padOnly then 0 else SignLedger.BGS_SIGN_BLOCKS) +
    step 0 b.1 b.2 (fun x y => step 1 x y (fun x y => step 2 x y (fun x y => step 3 x y (fun _ _ => 0))))

private theorem blocks_next {α : Type} (h : Hash) (s : BitVec 128) (gd : GoodDigest) (l : Nat)
    (hl : l < 4) (x y : Node) (miss : α) (next : HtOut → OracleComp HashSpec (PadResult α))
    (charge : Node → Node → Nat)
    (hn : ∀ c a z cs au l' r', compBlocks h (next (c,a,z,cs,au,l',r')) = charge l' r') :
    compBlocks h (do match ← signHtLayerM s (canonL3Heap h s) gd l x y with
                      | .exhausted => pure .exhausted
                      | .found none => pure (.found miss)
                      | .found (some o) => next o) = stageBill false h s gd l x y charge := by
  rw [compBlocks_bind,compBlocks_signHtLayerM h s gd hl,signHtLayerM,eval_signHtLayerWith h s gd hl,stageBill]
  apply congrArg (Nat.add _)
  cases layerChoice h s gd l x y with
  | wotsMiss => exact compBlocks_pure .. 
  | padMiss o => exact compBlocks_pure ..
  | usable o => obtain ⟨c,a,z,cs,au,l',r'⟩ := o; exact hn .. 

theorem compBlocks_signAttemptM (h : Hash) (s : BitVec 128) (r : RVal) (gd : GoodDigest) :
    compBlocks h (signAttemptM s (canonL3Heap h s) r gd) = attemptBill false h s gd := by
  unfold signAttemptM signAttemptWith attemptBill
  rw [compBlocks_bind,SignLedger.compBlocks_bgsSignFtsM,if_neg (by decide : ¬false=true)]
  have hp := (eval_bgsSignFtsM_spec h s gd).1
  generalize evalWithAnswerFn h (bgsSignFtsM s gd) = b at hp ⊢
  obtain ⟨⟨x,y⟩,z,cs,au⟩ := b
  dsimp only at hp ⊢
  rw [←hp]
  apply congrArg (Nat.add _)
  apply blocks_next h s gd 0 (by decide); intro c a z cs au x y
  apply blocks_next h s gd 1 (by decide); intro c a z cs au x y
  apply blocks_next h s gd 2 (by decide); intro c a z cs au x y
  apply blocks_next h s gd 3 (by decide); intro c a z cs au x y
  apply compBlocks_pure

irreducible_def attemptOutcome (h : Hash) (s : BitVec 128) (r : RVal) (gd : GoodDigest) : PadResult (Sum Nat CompactSig) :=
  evalWithAnswerFn h (signAttemptM s (canonL3Heap h s) r gd)

def retryCharge (rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) (gd : GoodDigest)
    (next : Nat → List Nat → List (Nat × Nat) → Nat) : PadResult (Sum Nat CompactSig) → Nat
  | .exhausted | .found (.inr _) => 0
  | .found (.inl fl) => if rej+1 > REJ_CAP then 0 else next (rej+1)
      (if fl=3 then gd.lf3.val :: b3 else b3) (if fl=2 then (gd.lf3.val,gd.lf2.val) :: b2 else b2)

def memoBill (padOnly : Bool) (h : Hash) (s : BitVec 128) (m : Message) (r0 : RVal) :
    Nat → Nat → Nat → List Nat → List (Nat × Nat) → Nat
  | 0, _, _, _, _ => 0
  | n+1, tr, rej, b3, b2 =>
    let r := rAt r0 tr
    let next := memoBill padOnly h s m r0 n (tr+1)
    (if padOnly then 0 else 1) +
      match decodeHMsgTarget (fun lf => (authTopStrip ((canonL3Heap h s).topSib lf)).2) (h (wireHMsg r m)) with
      | none => next rej b3 b2
      | some gd => if b3.contains gd.lf3.val || b2.contains (gd.lf3.val,gd.lf2.val)
          then next rej b3 b2 else attemptBill padOnly h s gd +
            retryCharge rej b3 b2 gd next (attemptOutcome h s r gd)

theorem compBlocks_signTryLoopMemo (h : Hash) (s : BitVec 128) (m : Message) (r0 : RVal)
    (fuel tr rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) :
    compBlocks h (signTryLoopMemo s m (canonL3Heap h s) r0 fuel tr rej b3 b2) =
      memoBill false h s m r0 fuel tr rej b3 b2 := by
  induction fuel generalizing tr rej b3 b2 with
  | zero => rw [signTryLoopMemo,compBlocks_pure,memoBill]
  | succ n ih =>
    rw [signTryLoopMemo,compBlocks_bind,compBlocks_hQuery,blocks_wireHMsg,evalWithAnswerFn_hQuery,
      memoBill,if_neg (by decide : ¬false=true)]
    apply congrArg (Nat.add _)
    dsimp only
    cases hd : decodeHMsgTarget (fun lf => (authTopStrip ((canonL3Heap h s).topSib lf)).2)
        (h (wireHMsg (rAt r0 tr) m)) with
    | none => exact ih _ _ _ _
    | some gd =>
      dsimp only
      by_cases skip : (b3.contains gd.lf3.val || b2.contains (gd.lf3.val,gd.lf2.val)) = true
      · rw [if_pos skip,if_pos skip]
        exact ih (tr+1) rej b3 b2
      · rw [if_neg skip,if_neg skip,compBlocks_bind,compBlocks_signAttemptM,←attemptOutcome_def h s (rAt r0 tr) gd]
        apply congrArg (Nat.add _)
        cases attemptOutcome h s (rAt r0 tr) gd with
        | exhausted => exact compBlocks_pure h (none : Option CompactSig)
        | found a =>
          cases a with
          | inr sig => exact compBlocks_pure h (some sig)
          | inl fl =>
            let bs3 := if fl = 3 then gd.lf3.val :: b3 else b3
            let bs2 := if fl = 2 then (gd.lf3.val, gd.lf2.val) :: b2 else b2
            change compBlocks h (if rej+1 > REJ_CAP then pure none else
                signTryLoopMemo s m (canonL3Heap h s) r0 n (tr+1) (rej+1) bs3 bs2) =
              if rej+1 > REJ_CAP then 0 else memoBill false h s m r0 n (tr+1) (rej+1) bs3 bs2
            by_cases stop : rej+1 > REJ_CAP
            · rw [if_pos stop,if_pos stop,compBlocks_pure]
            · rw [if_neg stop,if_neg stop]
              exact ih (tr+1) (rej+1) bs3 bs2

theorem compBlocks_signIdeal_ledger (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) :
    compBlocks h (signIdealWithFuel fuel sk m) =
      392638 + 2 * padPaid (padOutcome h (skSeedOf sk) 3 0) +
      afterBuild (fun _ => memoBill false h (skSeedOf sk) m (rOfAns (h (wirePrfMsg (skPrfOf sk) m))) fuel 0 0 [] [])
        (padOutcome h (skSeedOf sk) 3 0) := by
  rw [←oracleCost_blocks,cost_signIdealWithFuel,l3HeapBase_true]
  cases hw : padOutcome h (skSeedOf sk) 3 0 with
  | exhausted => rw [afterBuild_exhausted,afterBuild_exhausted]
  | found w =>
    rw [afterBuild_found,afterBuild_found,oracleCost_blocks,
      show (ordinaryL3Heap h (skSeedOf sk)).freeze w = canonL3Heap h (skSeedOf sk) from
        (canonL3Heap_of_found hw).symm,compBlocks_signTryLoopMemo]

theorem padPaid_le (h : Hash) (s : BitVec 128) (l u : Nat) :
    padPaid (padOutcome h s l u) ≤ PAD_TRIALS-1 := by
  cases en : padEnabled l with
  | false => rw [padOutcome_disabled _ _ _ _ en,padPaid]; exact Nat.zero_le _
  | true =>
    cases hw : padOutcome h s l u with
    | exhausted => exact Nat.le_refl _
    | found w =>
      have hi := (((padOutcome_first h s l u en).1 w).mp hw).2.1
      change w.tweak ≤ PAD_TRIALS-1; omega

def attemptPadLimit : Nat := padExtraBlocks 0 (PAD_TRIALS-1) + (padExtraBlocks 1 (PAD_TRIALS-1) +
  (padExtraBlocks 2 (PAD_TRIALS-1) + padExtraBlocks 3 (PAD_TRIALS-1)))

private theorem stage_pad_le (h : Hash) (s : BitVec 128) (gd : GoodDigest) (l : Nat) (x y : Node)
    (f : Node → Node → Nat) (b : Nat) (hf : ∀ x y, f x y ≤ b) :
    stageBill true h s gd l x y f ≤ padExtraBlocks l (PAD_TRIALS-1) + b := by
  unfold stageBill
  apply Nat.add_le_add
  · unfold layerBill
    rw [if_pos rfl,Nat.zero_add]
    cases htWotsOutcome h s l (htTree l gd.posNat) (gd.htLeafAt l) x y with
    | none => exact Nat.zero_le _
    | some cd =>
      obtain ⟨ctr,ds⟩ := cd
      rw [counterBill,if_pos rfl,Nat.zero_add]
      unfold padExtraBlocks; split
      · exact Nat.mul_le_mul_left _ (padPaid_le ..)
      · exact le_rfl
  · cases layerChoice h s gd l x y with
    | usable o => obtain ⟨_,_,_,_,_,x,y⟩ := o; exact hf x y
    | wotsMiss => exact Nat.zero_le _
    | padMiss o => exact Nat.zero_le _

theorem attemptBill_pad_le (h : Hash) (s : BitVec 128) (gd : GoodDigest) :
    attemptBill true h s gd ≤ attemptPadLimit := by
  unfold attemptBill attemptPadLimit
  rw [if_pos rfl,Nat.zero_add]
  apply stage_pad_le; intro x y
  apply stage_pad_le; intro x y
  apply stage_pad_le; intro x y
  exact (stage_pad_le h s gd 3 x y (fun _ _ => 0) 0 (fun _ _ => le_rfl)).trans (by rw [Nat.add_zero])

private theorem retryCharge_le_of_next {rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)} {gd : GoodDigest}
    {next : Nat → List Nat → List (Nat × Nat) → Nat} {limit : Nat} (out : PadResult (Sum Nat CompactSig))
    (hn : rej + 1 ≤ REJ_CAP → ∀ bs3 bs2, next (rej+1) bs3 bs2 ≤ limit) :
    retryCharge rej b3 b2 gd next out ≤ limit := by
  cases out with
  | exhausted => exact Nat.zero_le limit
  | found a =>
    cases a with
    | inr sig => exact Nat.zero_le limit
    | inl fl =>
      change (if rej+1 > REJ_CAP then 0 else next (rej+1)
        (if fl = 3 then gd.lf3.val :: b3 else b3)
        (if fl = 2 then (gd.lf3.val, gd.lf2.val) :: b2 else b2)) ≤ limit
      by_cases stop : rej+1 > REJ_CAP
      · rw [if_pos stop]
        exact Nat.zero_le limit
      · rw [if_neg stop]
        exact hn (Nat.le_of_not_lt stop) _ _

theorem memoBill_pad_le (h : Hash) (s : BitVec 128) (m : Message) (r0 : RVal)
    (fuel tr rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) (hj : rej ≤ REJ_CAP) :
    memoBill true h s m r0 fuel tr rej b3 b2 ≤ (REJ_CAP+1-rej) * attemptPadLimit := by
  induction fuel generalizing tr rej b3 b2 with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [memoBill,if_pos rfl,Nat.zero_add]
    try dsimp only
    cases decodeHMsgTarget (fun lf => (authTopStrip ((canonL3Heap h s).topSib lf)).2)
        (h (wireHMsg (rAt r0 tr) m)) with
    | none => exact ih (tr+1) rej b3 b2 hj
    | some gd =>
      dsimp only
      by_cases skip : (b3.contains gd.lf3.val || b2.contains (gd.lf3.val,gd.lf2.val)) = true
      · rw [if_pos skip]
        exact ih (tr+1) rej b3 b2 hj
      · rw [if_neg skip]
        have lim : REJ_CAP+1-rej = (REJ_CAP+1-(rej+1))+1 := by omega
        rw [lim,Nat.succ_mul,Nat.add_comm ((REJ_CAP+1-(rej+1))*attemptPadLimit) attemptPadLimit]
        apply Nat.add_le_add (attemptBill_pad_le h s gd)
        apply retryCharge_le_of_next (attemptOutcome h s (rAt r0 tr) gd)
        intro hcap bs3 bs2
        exact ih (tr+1) (rej+1) bs3 bs2 hcap

def signPadCharges (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) : Nat :=
  let s := skSeedOf sk
  let r := padOutcome h s 3 0
  2 * padPaid r + (match r with
    | .exhausted => 0
    | .found _ => memoBill true h s m (rOfAns (h (wirePrfMsg (skPrfOf sk) m))) fuel 0 0 [] [])

theorem signPadCharges_le (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) :
    signPadCharges h sk m fuel ≤ 2*(PAD_TRIALS-1) + (REJ_CAP+1)*attemptPadLimit := by
  unfold signPadCharges
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (padPaid_le ..))
  cases padOutcome h (skSeedOf sk) 3 0 with
  | exhausted => exact Nat.zero_le _
  | found w => exact memoBill_pad_le h _ m _ fuel 0 0 [] [] (Nat.zero_le _)

/-- The bound follows the row mask, including when layer 1 is disabled. -/
theorem signPadCharges_limit :
    2*(PAD_TRIALS-1) + (REJ_CAP+1)*attemptPadLimit =
      if padEnabled 1 then 5308254 else 2686894 := by decide

theorem signPadCharges_le_limit (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) :
    signPadCharges h sk m fuel ≤ if padEnabled 1 then 5308254 else 2686894 := by
  rw [←signPadCharges_limit]
  exact signPadCharges_le h sk m fuel

end ShrincsGolfCandidate.M167_2832.Scheme
