-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SchemeCorrectBgs
import ShrincsGolfCandidate.M167_2832.SchemeTopSearch

/-!
# `M167_2832` pilot (2,831 bytes): ideal scheme correctness & `MemoPR` domination (`SchemeCorrect.lean`)

Proves:
1. `eval_htLeafM_spec`, `eval_htLeafSkipM_eq`; the ordinary heap `ordinaryL3Heap` and the observed
   build `ordinaryHeapEval_eq`; the top search `l3SearchResult_spec` (first hit, or exhaustion of all
   32,768 candidates); the frozen heaps `frozenL3Heap`, `canonL3Heap` and their labels `frozenL3Node`;
   `eval_buildL3HeapM_spec`, `eval_keygenIdeal` (a key iff the search succeeds).
2. `eval_signHtLayerM_gen/_spec`, `eval_signAttemptM_gen/_spec`: on the frozen heap every live top
   leaf's path verifies; the verifier's late restoration from the compact quotient and the message
   residue returns the signer's opposite half; the final join gives the frozen raw root.
3. `MemoSound`, `queryTrace_signTryLoopMemo_sublist`, `compBlocks_signIdeal_le_plain`.
4. **`honest_correct`**: whenever `evalWithAnswerFn h (signIdeal sk msg) = some sig`, keygen returns
   some `pk` and `evalWithAnswerFn h (verifyIdeal pk msg sig) = true`.

No proof here evaluates the heap build or the search (see `SchemeTopSearch`).
-/

namespace ShrincsGolfCandidate.M167_2832.Scheme

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode

attribute [local irreducible] buildL3HeapM searchL3SpineM searchL3NonzeroM decodeCompactSig
  encodeCompactSig compactWide expandCompact

/-! ### Small Helpers -/

private theorem nat_xor_one_self_ne (n : Nat) : n ^^^ 1 ≠ n := by
  intro h
  have hb := congrArg (fun x => x.testBit 0) h
  simp only [Nat.testBit_xor, Nat.testBit_one_zero] at hb
  cases n.testBit 0 <;> simp at hb

private theorem nat_xor_one_eq (n : Nat) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero =>
    by_cases h : n % 2 = 0
    · rw [if_pos h, Nat.testBit_xor, Nat.testBit_one_zero, Nat.testBit_zero, Nat.testBit_zero]
      simp [h, show (n + 1) % 2 = 1 by omega]
    · rw [if_neg h, Nat.testBit_xor, Nat.testBit_one_zero, Nat.testBit_zero, Nat.testBit_zero]
      simp [show n % 2 = 1 by omega, show (n - 1) % 2 = 0 by omega]
  | succ k =>
    have h1 : (1 : Nat).testBit (k + 1) = false := by rw [Nat.testBit_succ]; simp
    simp only [Nat.testBit_xor, h1, Bool.xor_false]
    by_cases h : n % 2 = 0
    · rw [if_pos h, Nat.testBit_succ, Nat.testBit_succ, show (n + 1) / 2 = n / 2 by omega]
    · rw [if_neg h, Nat.testBit_succ, Nat.testBit_succ, show (n - 1) / 2 = n / 2 by omega]

private theorem nat_xor_one_lt_even {n m : Nat} (heven : m % 2 = 0) (hn : n < m) : n ^^^ 1 < m := by
  rw [nat_xor_one_eq]; split_ifs <;> omega

private theorem filterMap_eq_map_of_some {α β : Type} (l : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ l, f x = some (g x)) : l.filterMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons_some (h x List.mem_cons_self), List.map_cons,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem getD_cons_cons_sc {α : Type} (a b : α) (xs : List α) (n : Nat) (d : α) :
    (a :: b :: xs).getD (n + 2) d = xs.getD n d := rfl

theorem evalWithAnswerFn_searchLoop_some (h : Hash) {α : Type}
    (mkQ : Nat → Query) (dec : BitVec 256 → Option α) :
    ∀ rem ctr res,
      evalWithAnswerFn h (searchLoop mkQ dec rem ctr) = some res →
      ctr ≤ res.1 ∧ res.1 < ctr + rem ∧ dec (h (mkQ res.1)) = some res.2 := by
  intro rem
  induction rem with
  | zero => intro ctr res heq; simp [searchLoop] at heq
  | succ rem ih =>
    intro ctr res heq
    rw [searchLoop, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : dec (h (mkQ ctr)) with
    | some v =>
      rw [hd, evalWithAnswerFn_pure] at heq
      injection heq with hres; subst hres
      exact ⟨le_rfl, by omega, hd⟩
    | none =>
      rw [hd] at heq
      obtain ⟨h1, h2, h3⟩ := ih (ctr + 1) res heq
      exact ⟨by omega, by omega, h3⟩

theorem wotsValidX_ne_step1Idx {l : Nat} {v : WotsDigits} (hv : wotsValidX l v)
    {c : Nat} (hc : c < htL l) (hne : c ≠ step1Idx l v) :
    wotsNat v c ≠ htW l - 2 := by
  intro heq
  have hmem : c ∈ List.range (htL l) := List.mem_range.mpr hc
  have hpred : (wotsNat v c == htW l - 2) = true := beq_iff_eq.mpr heq
  cases hfind : (List.range (htL l)).find? (fun i => wotsNat v i == htW l - 2) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind c hmem
    simp [hpred] at hfalse
  | some s =>
    have hsEq : step1Idx l v = s := by unfold step1Idx; dsimp only; rw [hfind]; rfl
    have hsMem : s ∈ List.range (htL l) := List.mem_of_find?_eq_some hfind
    have hsLt : s < htL l := List.mem_range.mp hsMem
    have hsPred : (wotsNat v s == htW l - 2) = true := (List.find?_eq_some_iff_append.mp hfind).1
    have hsVal : wotsNat v s = htW l - 2 := beq_iff_eq.mp hsPred
    have hsc : s ≠ c := fun h => hne (hsEq.trans h).symm
    have hL22 : htL l ≤ 22 := htL_le_22 l
    have hcs1 : (⟨c, by omega⟩ : Fin 22) ≠ ⟨s, by omega⟩ := fun h => hsc (congrArg Fin.val h).symm
    have hsum : 2 ≤ wotsStep1Count l v := by
      unfold wotsStep1Count
      have hsub : ({⟨c, by omega⟩, ⟨s, by omega⟩} : Finset (Fin 22)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin 22 =>
        if i.val < htL l ∧ (v i).val = htW l - 2 then 1 else 0) hsub
      rw [Finset.sum_pair hcs1] at hle
      have hc' : (v ⟨c, by omega⟩).val = htW l - 2 := by simpa [wotsNat, show c < 22 by omega] using heq
      have hs' : (v ⟨s, by omega⟩).val = htW l - 2 := by simpa [wotsNat, show s < 22 by omega] using hsVal
      simp only [hc, hc', hsLt, hs', and_self, ↓reduceIte] at hle
      omega
    have := hv.2; omega

/-! ### Canonical Deterministic WOTS+C Chain, Leaf & HT Tree Definitions -/

def htChainVal (h : Hash) (layer tree lf ch : Nat) : Nat → Nat → Node → Node
  | _, 0, nd => nd
  | st, rem + 1, nd =>
      let ans := h (wireF layer tree lf ch st nd)
      let nxt := if st = 0 then step1NodeOf ans else chainNodeOf ans
      htChainVal h layer tree lf ch (st + 1) rem nxt

private theorem eval_htChainM (h : Hash) (layer tree lf ch : Nat) :
    ∀ steps start nd,
      evalWithAnswerFn h (htChainM layer tree lf ch start steps nd) =
        htChainVal h layer tree lf ch start steps nd := by
  intro steps
  induction steps with
  | zero => intro start nd; simp [htChainM, htChainVal]
  | succ steps ih =>
    intro start nd
    rw [htChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ih]
    rfl

private theorem htChainVal_add (h : Hash) (layer tree lf ch : Nat) :
    ∀ a b st nd,
      htChainVal h layer tree lf ch (st + a) b (htChainVal h layer tree lf ch st a nd) =
        htChainVal h layer tree lf ch st (a + b) nd := by
  intro a
  induction a with
  | zero => intro b st nd; simp [htChainVal]
  | succ a ih =>
    intro b st nd
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [htChainVal]
    rw [show st + (a + 1) = (st + 1) + a by omega]
    exact ih b (st + 1) _

private theorem htChainVal_inChain (h : Hash) (layer tree lf ch : Nat) :
    ∀ steps start nd, (steps = 0 → InChain nd) → (steps = 1 → start ≠ 0) →
      InChain (htChainVal h layer tree lf ch start steps nd) := by
  intro steps
  induction steps with
  | zero => intro start nd h0 _; exact h0 rfl
  | succ steps ih =>
    intro start nd _ h1
    simp only [htChainVal]
    cases steps with
    | zero =>
      simp only [htChainVal, if_neg (h1 rfl)]
      exact inChain_chainNodeOf _
    | succ k =>
      exact ih (start + 1) _ (by omega) (by intro _; omega)

private theorem htChainVal_inStep1 (h : Hash) (layer tree lf ch : Nat) :
    ∀ steps start nd, InStep1 nd → InStep1 (htChainVal h layer tree lf ch start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _ hnd; exact hnd
  | succ steps ih =>
    intro start nd _
    simp only [htChainVal]
    apply ih
    split_ifs
    · exact inStep1_step1NodeOf _
    · exact inStep1_of_inChain (inChain_chainNodeOf _)

def htSeedVal (h : Hash) (skSeed : BitVec 128) (layer tree lf ch : Nat) : Node :=
  let prf := h (wirePrfHt layer tree lf (ch / 2) skSeed)
  if ch % 2 = 0 then seedNode (prf.extractLsb' 0 128) else seedNode (prf.extractLsb' 128 128)

def htLeafEnd (h : Hash) (skSeed : BitVec 128) (layer tree lf ch : Nat) : Node :=
  htChainVal h layer tree lf ch 0 (htW layer - 1) (htSeedVal h skSeed layer tree lf ch)

def htLeafMid (h : Hash) (skSeed : BitVec 128) (layer tree lf ch : Nat) (v : WotsDigits) : Node :=
  htChainVal h layer tree lf ch 0 ((htW layer - 1) - wotsNat v ch) (htSeedVal h skSeed layer tree lf ch)

def htLeafRaw (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) : BitVec 256 :=
  h (wireWotsLeaf layer tree lf ((List.range (htL layer)).map fun ch => htLeafEnd h skSeed layer tree lf ch))

def htPadLeafRaw (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) : BitVec 256 :=
  let prf := h (wirePrfHt layer tree lf 0 skSeed)
  h (wireWotsLeaf layer tree lf [seedNode (prf.extractLsb' 0 128), seedNode (prf.extractLsb' 128 128)])

def htTreeNode (h : Hash) (skSeed : BitVec 128) (layer tree : Nat) : Nat → Nat → Node
  | 0, lf =>
      if lf < htN layer then merkleNodeOf (htLeafRaw h skSeed layer tree lf)
      else merkleNodeOf (htPadLeafRaw h skSeed layer tree lf)
  | k + 1, idx =>
      merkleNodeOf (h (wireH layer tree idx k
        (htTreeNode h skSeed layer tree k (2 * idx))
        (htTreeNode h skSeed layer tree k (2 * idx + 1))))

private theorem htTreeNode_inMerkle (h : Hash) (skSeed : BitVec 128) (layer tree : Nat) :
    ∀ k idx, InMerkle (htTreeNode h skSeed layer tree k idx)
  | 0, lf => by unfold htTreeNode; split_ifs <;> exact inMerkle_merkleNodeOf _
  | _ + 1, _ => by unfold htTreeNode; exact inMerkle_merkleNodeOf _

/-! ### WOTS+C Leaf & `htLeafSkipM` Evaluation -/

private theorem eval_htLeafOneChainM (h : Hash) (layer tree lf ch : Nat)
    (digs : Option WotsDigits) (sd : Node)
    (hdig : ∀ v, digs = some v → wotsNat v ch ≤ htW layer - 1) :
    evalWithAnswerFn h (htLeafOneChainM layer tree lf ch digs sd) =
      (htChainVal h layer tree lf ch 0 (htW layer - 1) sd,
       digs.map fun v => htChainVal h layer tree lf ch 0 ((htW layer - 1) - wotsNat v ch) sd) := by
  cases digs with
  | none => simp [htLeafOneChainM, eval_htChainM]
  | some v =>
    have hle := hdig v rfl
    simp only [htLeafOneChainM, evalWithAnswerFn_bind, eval_htChainM, evalWithAnswerFn_pure, Option.map_some]
    congr 1
    have hadd := htChainVal_add h layer tree lf ch ((htW layer - 1) - wotsNat v ch) (wotsNat v ch) 0 sd
    rw [Nat.zero_add, Nat.sub_add_cancel hle] at hadd
    exact hadd

private theorem eval_htLeafPairsM (h : Hash) (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (_hnP : htL layer ≤ 2 * nPairs) (digs : Option WotsDigits)
    (hdig : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1) :
    ∀ rem endsAcc midsAcc, rem ≤ nPairs →
      evalWithAnswerFn h (htLeafPairsM skSeed layer tree lf nPairs digs rem endsAcc midsAcc) =
        (endsAcc.reverse ++ ((List.range (2 * rem)).filterMap fun j =>
            let c := 2 * (nPairs - rem) + j
            if c < htL layer then some (htLeafEnd h skSeed layer tree lf c) else none),
         midsAcc.reverse ++ match digs with
          | none => []
          | some v => ((List.range (2 * rem)).filterMap fun j =>
              let c := 2 * (nPairs - rem) + j
              if c < htL layer then some (htLeafMid h skSeed layer tree lf c v) else none)) := by
  intro rem
  induction rem with
  | zero =>
    intro endsAcc midsAcc _
    simp only [htLeafPairsM, evalWithAnswerFn_pure, Nat.mul_zero, List.range_zero, List.filterMap_nil,
      List.append_nil]
    cases digs <;> simp
  | succ rem ih =>
    intro endsAcc midsAcc hrem
    rw [htLeafPairsM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    set pair := nPairs - (rem + 1)
    set prf := h (wirePrfHt layer tree lf pair skSeed)
    set s0 := seedNode (prf.extractLsb' 0 128)
    set s1 := seedNode (prf.extractLsb' 128 128)
    have hs0 : htSeedVal h skSeed layer tree lf (2 * pair) = s0 := by
      unfold htSeedVal
      rw [show (2 * pair) / 2 = pair by omega, show (2 * pair) % 2 = 0 by omega, if_pos rfl]
    have hs1 : htSeedVal h skSeed layer tree lf (2 * pair + 1) = s1 := by
      unfold htSeedVal
      rw [show (2 * pair + 1) / 2 = pair by omega, if_neg (by omega : (2 * pair + 1) % 2 ≠ 0)]
    have hstep0 : ∀ (jp : Node × Option Node → OracleComp HashSpec (List Node × List Node)),
        evalWithAnswerFn h (if 2 * pair < htL layer then (htLeafOneChainM layer tree lf (2 * pair) digs s0 >>= jp)
          else (pure (0, none) >>= jp)) =
        evalWithAnswerFn h (jp (if 2 * pair < htL layer then
          (htLeafEnd h skSeed layer tree lf (2 * pair),
           digs.map fun v => htLeafMid h skSeed layer tree lf (2 * pair) v)
        else (0, none))) := by
      intro jp; split_ifs with hc0
      · rw [evalWithAnswerFn_bind, eval_htLeafOneChainM h _ _ _ _ _ _ (fun v hv => hdig v hv _ hc0)]
        unfold htLeafEnd htLeafMid; rw [hs0]
      · rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hstep1 : ∀ (jp : Node × Option Node → OracleComp HashSpec (List Node × List Node)),
        evalWithAnswerFn h (if 2 * pair + 1 < htL layer then (htLeafOneChainM layer tree lf (2 * pair + 1) digs s1 >>= jp)
          else (pure (0, none) >>= jp)) =
        evalWithAnswerFn h (jp (if 2 * pair + 1 < htL layer then
          (htLeafEnd h skSeed layer tree lf (2 * pair + 1),
           digs.map fun v => htLeafMid h skSeed layer tree lf (2 * pair + 1) v)
        else (0, none))) := by
      intro jp; split_ifs with hc1
      · rw [evalWithAnswerFn_bind, eval_htLeafOneChainM h _ _ _ _ _ _ (fun v hv => hdig v hv _ hc1)]
        unfold htLeafEnd htLeafMid; rw [hs1]
      · rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    dsimp only
    rw [hstep0]
    rw [hstep1]
    rw [ih _ _ (by omega)]
    have hrange2 : List.range (2 * (rem + 1)) = 0 :: 1 :: (List.range (2 * rem)).map (· + 2) := by
      rw [show 2 * (rem + 1) = (2 * rem + 1) + 1 by omega, list_range_succ_zero,
        list_range_succ_zero, List.map_cons, List.map_map]
      rfl
    have hshift : ∀ j, 2 * (nPairs - rem) + j = 2 * pair + (j + 2) := fun j => by omega
    apply Prod.ext
    · dsimp only
      rw [hrange2, List.filterMap_cons, List.filterMap_cons, List.filterMap_map]
      have hfm : (List.range (2 * rem)).filterMap
          (fun j => if 2 * (nPairs - rem) + j < htL layer then some (htLeafEnd h skSeed layer tree lf (2 * (nPairs - rem) + j)) else none) =
          (List.range (2 * rem)).filterMap
          ((fun j => if 2 * pair + j < htL layer then some (htLeafEnd h skSeed layer tree lf (2 * pair + j)) else none) ∘ (· + 2)) := by
        congr 1; funext j; simp only [Function.comp_def, hshift j]
      rw [hfm]
      simp only [Nat.add_zero]
      by_cases hc0 : 2 * pair < htL layer <;> by_cases hc1 : 2 * pair + 1 < htL layer <;>
        simp [hc0, hc1, List.reverse_cons, List.append_assoc]
    · dsimp only
      cases digs with
      | none =>
        by_cases hc0 : 2 * pair < htL layer <;> by_cases hc1 : 2 * pair + 1 < htL layer <;>
          simp [hc0, hc1]
      | some v =>
        dsimp only
        rw [hrange2, List.filterMap_cons, List.filterMap_cons, List.filterMap_map]
        have hfm : (List.range (2 * rem)).filterMap
            (fun j => if 2 * (nPairs - rem) + j < htL layer then some (htLeafMid h skSeed layer tree lf (2 * (nPairs - rem) + j) v) else none) =
            (List.range (2 * rem)).filterMap
            ((fun j => if 2 * pair + j < htL layer then some (htLeafMid h skSeed layer tree lf (2 * pair + j) v) else none) ∘ (· + 2)) := by
          congr 1; funext j; simp only [Function.comp_def, hshift j]
        rw [hfm]
        simp only [Nat.add_zero]
        by_cases hc0 : 2 * pair < htL layer <;> by_cases hc1 : 2 * pair + 1 < htL layer <;>
          simp [hc0, hc1, List.reverse_cons, List.append_assoc]

private theorem filterMap_range_lt {α : Type} (n m : Nat) (h : n ≤ m) (f : Nat → α) :
    (List.range m).filterMap (fun j => if j < n then some (f j) else none) = (List.range n).map f := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; rfl
  | succ m ih =>
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    by_cases hlt : m < n
    · have hn : n = m + 1 := by omega
      subst hn
      rw [if_pos (by omega), List.range_succ, List.map_append, List.map_singleton]
      congr 1
      have hfm : (List.range m).filterMap (fun j => if j < m + 1 then some (f j) else none) =
          (List.range m).filterMap (fun j => if j < m then some (f j) else none) := by
        apply List.filterMap_congr; intro j hj
        have hjm := List.mem_range.mp hj
        rw [if_pos (by omega), if_pos hjm]
      rw [hfm, ih m le_rfl]
    · rw [if_neg hlt, List.append_nil]
      exact ih n (by omega)

theorem eval_htLeafM_spec (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat)
    (digs : Option WotsDigits)
    (hdig : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1) :
    evalWithAnswerFn h (htLeafM skSeed layer tree lf digs) =
      (htLeafRaw h skSeed layer tree lf,
       match digs with
       | none => []
       | some v => (List.range (htL layer)).map fun c => htLeafMid h skSeed layer tree lf c v) := by
  unfold htLeafM
  rw [evalWithAnswerFn_bind]
  set nPairs := (htL layer + 1) / 2
  have hnP : htL layer ≤ 2 * nPairs := by omega
  rw [eval_htLeafPairsM h skSeed layer tree lf nPairs hnP digs hdig nPairs [] [] le_rfl]
  simp only [List.reverse_nil, List.nil_append, Nat.sub_self, Nat.mul_zero, Nat.zero_add,
    filterMap_range_lt (htL layer) (2 * nPairs) hnP, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
    evalWithAnswerFn_pure]
  cases digs <;> rfl

private theorem eval_htLeafSkipPairsM (h : Hash) (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (v : WotsDigits) :
    ∀ rem midsAcc, rem ≤ nPairs →
      evalWithAnswerFn h (htLeafSkipPairsM skSeed layer tree lf nPairs v rem midsAcc) =
        midsAcc.reverse ++ ((List.range (2 * rem)).filterMap fun j =>
          let c := 2 * (nPairs - rem) + j
          if c < htL layer then some (htLeafMid h skSeed layer tree lf c v) else none) := by
  intro rem
  induction rem with
  | zero => intro midsAcc _; simp [htLeafSkipPairsM]
  | succ rem ih =>
    intro midsAcc hrem
    rw [htLeafSkipPairsM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    set pair := nPairs - (rem + 1)
    set prf := h (wirePrfHt layer tree lf pair skSeed)
    set s0 := seedNode (prf.extractLsb' 0 128)
    set s1 := seedNode (prf.extractLsb' 128 128)
    have hs0 : htSeedVal h skSeed layer tree lf (2 * pair) = s0 := by
      unfold htSeedVal
      rw [show (2 * pair) / 2 = pair by omega, show (2 * pair) % 2 = 0 by omega, if_pos rfl]
    have hs1 : htSeedVal h skSeed layer tree lf (2 * pair + 1) = s1 := by
      unfold htSeedVal
      rw [show (2 * pair + 1) / 2 = pair by omega, if_neg (by omega : (2 * pair + 1) % 2 ≠ 0)]
    have hstep0 : ∀ (jp : List Node → OracleComp HashSpec (List Node)),
        evalWithAnswerFn h (if 2 * pair < htL layer then
            (htChainM layer tree lf (2 * pair) 0 (htW layer - 1 - wotsNat v (2 * pair)) s0 >>= fun m0 => pure (m0 :: midsAcc) >>= jp)
          else (pure midsAcc >>= jp)) =
        evalWithAnswerFn h (jp (if 2 * pair < htL layer then htLeafMid h skSeed layer tree lf (2 * pair) v :: midsAcc else midsAcc)) := by
      intro jp; split_ifs
      · rw [evalWithAnswerFn_bind, eval_htChainM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]; unfold htLeafMid; rw [hs0]
      · rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    set m1 := if 2 * pair < htL layer then htLeafMid h skSeed layer tree lf (2 * pair) v :: midsAcc else midsAcc
    have hstep1 : ∀ (jp : List Node → OracleComp HashSpec (List Node)),
        evalWithAnswerFn h (if 2 * pair + 1 < htL layer then
            (htChainM layer tree lf (2 * pair + 1) 0 (htW layer - 1 - wotsNat v (2 * pair + 1)) s1 >>= fun m2 => pure (m2 :: m1) >>= jp)
          else (pure m1 >>= jp)) =
        evalWithAnswerFn h (jp (if 2 * pair + 1 < htL layer then htLeafMid h skSeed layer tree lf (2 * pair + 1) v :: m1 else m1)) := by
      intro jp; split_ifs
      · rw [evalWithAnswerFn_bind, eval_htChainM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]; unfold htLeafMid; rw [hs1]
      · rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    dsimp only
    rw [hstep0]
    rw [hstep1]
    rw [ih _ (by omega)]
    have hrange2 : List.range (2 * (rem + 1)) = 0 :: 1 :: (List.range (2 * rem)).map (· + 2) := by
      rw [show 2 * (rem + 1) = (2 * rem + 1) + 1 by omega, list_range_succ_zero,
        list_range_succ_zero, List.map_cons, List.map_map]; rfl
    have hshift : ∀ j, 2 * (nPairs - rem) + j = 2 * pair + (j + 2) := fun j => by omega
    rw [hrange2, List.filterMap_cons, List.filterMap_cons, List.filterMap_map]
    have hfm : (List.range (2 * rem)).filterMap
        (fun j => if 2 * (nPairs - rem) + j < htL layer then some (htLeafMid h skSeed layer tree lf (2 * (nPairs - rem) + j) v) else none) =
        (List.range (2 * rem)).filterMap
        ((fun j => if 2 * pair + j < htL layer then some (htLeafMid h skSeed layer tree lf (2 * pair + j) v) else none) ∘ (· + 2)) := by
      congr 1; funext j; simp only [Function.comp_def, hshift j]
    rw [hfm]; dsimp only [m1]; simp only [Nat.add_zero]
    by_cases hc0 : 2 * pair < htL layer <;> by_cases hc1 : 2 * pair + 1 < htL layer <;>
      simp [hc0, hc1, List.reverse_cons, List.append_assoc]

theorem eval_htLeafSkipM_eq (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) (v : WotsDigits) :
    evalWithAnswerFn h (htLeafSkipM skSeed layer tree lf v) =
      (List.range (htL layer)).map fun c => htLeafMid h skSeed layer tree lf c v := by
  unfold htLeafSkipM
  set nPairs := (htL layer + 1) / 2
  have hnP : htL layer ≤ 2 * nPairs := by omega
  rw [eval_htLeafSkipPairsM h skSeed layer tree lf nPairs v nPairs [] le_rfl]
  simp only [List.reverse_nil, List.nil_append, Nat.sub_self, Nat.mul_zero, Nat.zero_add,
    filterMap_range_lt (htL layer) (2 * nPairs) hnP]

private theorem eval_htPadLeafM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) :
    evalWithAnswerFn h (htPadLeafM skSeed layer tree lf) = htPadLeafRaw h skSeed layer tree lf := by
  simp [htPadLeafM, htPadLeafRaw]

/-! ### `splitStep1Chain` & `htVerifyChainsM` Correctness -/

private theorem splitStep1Chain_spec {ly : Nat} {v : WotsDigits} (hv : wotsValidX ly v)
    (h : Hash) (skSeed : BitVec 128) (tree lf : Nat) :
    let chs := (List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c v
    let res := splitStep1Chain ly v chs
    InStep1 res.1 ∧
    res.2.length = htL ly - 1 ∧
    (∀ x ∈ res.2, InChain x) ∧
    (∀ c < htL ly,
      (if c = step1Idx ly v then res.1
       else res.2.getD (if c < step1Idx ly v then c else c - 1) 0) =
      htLeafMid h skSeed ly tree lf c v) := by
  set chs := (List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c v
  set s1i := step1Idx ly v
  have hs1Lt : s1i < htL ly := step1Idx_lt ly v
  have hzip : chs.zipIdx = (List.range (htL ly)).map fun c => (htLeafMid h skSeed ly tree lf c v, c) := by
    apply List.ext_getElem (by simp [chs])
    intro i hi1 hi2
    simp only [chs, List.getElem_zipIdx, List.getElem_map, List.getElem_range, Nat.zero_add]
  have hrestEq : (chs.zipIdx.filterMap fun (nd, c) => if c = s1i then none else some nd) =
      ((List.range s1i).map fun c => htLeafMid h skSeed ly tree lf c v) ++
      ((List.range (htL ly - 1 - s1i)).map fun j => htLeafMid h skSeed ly tree lf (s1i + 1 + j) v) := by
    have hsplit : List.range (htL ly) =
        List.range s1i ++ [s1i] ++ (List.range (htL ly - 1 - s1i)).map (fun j => s1i + 1 + j) := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      simp only [List.getElem_range]
      by_cases h1 : i < s1i
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_range]
      · by_cases h2 : i = s1i
        · subst h2; rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_range, List.length_singleton, List.getElem_map, List.getElem_range]
          omega
    rw [hzip, hsplit, List.map_append, List.map_append, List.map_singleton,
      List.filterMap_append, List.filterMap_append, List.filterMap_cons_none (by simp),
      List.filterMap_nil, List.append_nil, List.filterMap_map, List.filterMap_map]
    congr 1
    · apply filterMap_eq_map_of_some
      intro c hc; simp only [Function.comp_def, if_neg (by have := List.mem_range.mp hc; omega : c ≠ s1i)]
    · rw [List.filterMap_map]
      apply filterMap_eq_map_of_some
      intro j _; simp only [Function.comp_def, if_neg (by omega : s1i + 1 + j ≠ s1i)]
  dsimp only [splitStep1Chain]
  have hs1Eq : chs.getD s1i 0 = htLeafMid h skSeed ly tree lf s1i v := by
    simp only [chs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs1Lt,
      Option.map_some, Option.getD_some]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs1Eq]; unfold htLeafMid
    apply htChainVal_inStep1
    unfold htSeedVal; split_ifs <;> exact seedNode_inStep1 _
  · rw [hrestEq]; simp; omega
  · intro x hx
    rw [hrestEq, List.mem_append, List.mem_map, List.mem_map] at hx
    have hmidIn : ∀ c < htL ly, c ≠ s1i → InChain (htLeafMid h skSeed ly tree lf c v) := by
      intro c hc hne
      unfold htLeafMid
      have hne2 := wotsValidX_ne_step1Idx hv hc hne
      have hltW : wotsNat v c < htW ly := by
        have hL22 := htL_le_22 ly
        simpa [wotsNat, show c < 22 by omega] using hv.1.1 ⟨c, by omega⟩
      have hW2 := htW_ge_2 ly
      apply htChainVal_inChain
      · intro _; unfold htSeedVal; split_ifs <;> exact seedNode_inChain _
      · intro h1; omega
    rcases hx with ⟨c, hc, rfl⟩ | ⟨j, hj, rfl⟩
    · have := List.mem_range.mp hc; exact hmidIn c (by omega) (by omega)
    · have := List.mem_range.mp hj; exact hmidIn (s1i + 1 + j) (by omega) (by omega)
  · intro c hc
    split_ifs with heq hlt
    · subst heq; exact hs1Eq
    · rw [hrestEq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hlt),
        List.getElem?_map, List.getElem?_range hlt]; rfl
    · rw [hrestEq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some, show s1i + 1 + (c - 1 - s1i) = c by omega]

private theorem eval_htVerifyChainsM (h : Hash) (skSeed : BitVec 128) (ly tree lf chainOff : Nat)
    (hly : ly < 4) (v : WotsDigits) (hv : wotsValidX ly v) (p : ParsedSig)
    (hoff : chainOff + (htL ly - 1) ≤ N_CHAINS)
    (hs1 : p.step1 ⟨1 + ly, by unfold N_STEP1; omega⟩ = htLeafMid h skSeed ly tree lf (step1Idx ly v) v)
    (hch : ∀ k (hk : k < htL ly - 1), p.chains ⟨chainOff + k, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk chainOff) hoff⟩ =
      htLeafMid h skSeed ly tree lf (if k < step1Idx ly v then k else k + 1) v) :
    ∀ rem c off acc, c + rem = htL ly →
      off = chainOff + (if c ≤ step1Idx ly v then c else c - 1) →
      evalWithAnswerFn h (htVerifyChainsM ly tree lf (step1Idx ly v) chainOff v p rem c off acc) =
        acc.reverse ++ (List.range rem).map fun j => htLeafEnd h skSeed ly tree lf (c + j) := by
  intro rem
  induction rem with
  | zero => intro c off acc _ _; simp [htVerifyChainsM]
  | succ rem ih =>
    intro c off acc hcr hoffEq
    have hcLt : c < htL ly := by omega
    have hL22 := htL_le_22 ly
    have hleW : wotsNat v c ≤ htW ly - 1 := by
      have := hv.1.1 ⟨c, by omega⟩
      simp only [wotsNat, show c < 22 by omega, ↓reduceDIte]; omega
    rw [htVerifyChainsM, evalWithAnswerFn_bind, eval_htChainM]
    simp only [apply_ite Prod.fst, apply_ite Prod.snd]
    have hmidEq : (if c = step1Idx ly v then
        if h1 : 1 + ly < N_STEP1 then p.step1 ⟨1 + ly, h1⟩ else 0
      else if h2 : off < N_CHAINS then p.chains ⟨off, h2⟩ else 0) =
        htLeafMid h skSeed ly tree lf c v := by
      by_cases hcs : c = step1Idx ly v
      · rw [if_pos hcs, dif_pos (by unfold N_STEP1; omega), hs1, hcs]
      · rw [if_neg hcs]
        have hs1Lt := step1Idx_lt ly v
        by_cases hlt : c < step1Idx ly v
        · have hoff' : off = chainOff + c := by rw [hoffEq, if_pos (by omega)]
          rw [dif_pos (by omega)]
          have hc' := hch c (by omega)
          rw [if_pos hlt] at hc'
          simpa only [hoff'] using hc'
        · have hoff' : off = chainOff + (c - 1) := by rw [hoffEq, if_neg (by omega)]
          rw [dif_pos (by omega)]
          have hc' := hch (c - 1) (by omega)
          rw [if_neg (by omega), show c - 1 + 1 = c by omega] at hc'
          simpa only [hoff'] using hc'
    have hendEq : htChainVal h ly tree lf c (htW ly - 1 - wotsNat v c) (wotsNat v c)
        (htLeafMid h skSeed ly tree lf c v) = htLeafEnd h skSeed ly tree lf c := by
      unfold htLeafMid htLeafEnd
      have hadd := htChainVal_add h ly tree lf c (htW ly - 1 - wotsNat v c) (wotsNat v c) 0
        (htSeedVal h skSeed ly tree lf c)
      rw [Nat.zero_add, Nat.sub_add_cancel hleW] at hadd
      exact hadd
    have hoffNext : (if c = step1Idx ly v then off else off + 1) =
        chainOff + (if c + 1 ≤ step1Idx ly v then c + 1 else c + 1 - 1) := by
      rw [hoffEq]; split_ifs <;> omega
    rw [hmidEq, hendEq, ih (c + 1) _ _ (by omega) hoffNext]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [list_range_succ_zero, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ ?_
    · rw [Nat.add_zero]
    · apply List.map_congr_left; intro j _
      simp only [Function.comp_def, show c + 1 + j = c + (j + 1) by omega]

/-! ### Upfront L3 Heap & Keygen Correctness -/

private theorem eval_buildL3LeavesM (h : Hash) (skSeed : BitVec 128) :
    ∀ rem acc, rem ≤ 512 →
      evalWithAnswerFn h (buildL3LeavesM skSeed rem acc) =
        acc.reverse ++ (List.range rem).map fun j => htTreeNode h skSeed 3 0 0 ((512 - rem) + j) := by
  intro rem
  induction rem with
  | zero => intro acc _; simp [buildL3LeavesM]
  | succ rem ih =>
    intro acc hrem
    rw [buildL3LeavesM]; dsimp only
    have hstep : evalWithAnswerFn h (if 512 - (rem + 1) < htN 3 then do
          let __x ← htLeafM skSeed 3 0 (512 - (rem + 1)) none
          let raw ← pure __x.1
          buildL3LeavesM skSeed rem (merkleNodeOf raw :: acc)
        else do
          let raw ← htPadLeafM skSeed 3 0 (512 - (rem + 1))
          buildL3LeavesM skSeed rem (merkleNodeOf raw :: acc)) =
        evalWithAnswerFn h (buildL3LeavesM skSeed rem (htTreeNode h skSeed 3 0 0 (512 - (rem + 1)) :: acc)) := by
      by_cases hlt : 512 - (rem + 1) < htN 3
      · rw [if_pos hlt, evalWithAnswerFn_bind, eval_htLeafM_spec h skSeed 3 0 _ none (fun _ h => by cases h),
          evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        unfold htTreeNode; rw [if_pos hlt]
      · rw [if_neg hlt, evalWithAnswerFn_bind, eval_htPadLeafM]
        unfold htTreeNode; rw [if_neg hlt]
    rw [hstep, ih _ (by omega)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [list_range_succ_zero, List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl ?_
    apply List.map_congr_left; intro j _
    simp only [Function.comp_def, show 512 - rem + j = 512 - (rem + 1) + (j + 1) by omega]

private theorem eval_htMerklePairL3M (h : Hash) (k : Nat) :
    ∀ xs idx acc,
      evalWithAnswerFn h (htMerklePairL3M k idx xs acc) =
        acc.reverse ++ (List.range (xs.length / 2)).map fun j =>
          merkleNodeOf (h (wireH 3 0 (idx + j) k (xs.getD (2 * j) 0) (xs.getD (2 * j + 1) 0))) := by
  intro xs
  induction xs using List.twoStepInduction with
  | nil => intro idx acc; simp [htMerklePairL3M]
  | singleton x => intro idx acc; simp [htMerklePairL3M]
  | cons_cons l r rest ih =>
    intro idx acc
    rw [htMerklePairL3M, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    congr 1
    rw [show (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 by omega, list_range_succ_zero,
      List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl ?_
    apply List.map_congr_left; intro j _
    dsimp only [Function.comp_def]
    rw [show idx + 1 + j = idx + (j + 1) by omega, show 2 * (j + 1) = 2 * j + 2 by omega,
      show 2 * j + 2 + 1 = (2 * j + 1) + 2 by omega, getD_cons_cons_sc, getD_cons_cons_sc]

def l3LevelList (h : Hash) (skSeed : BitVec 128) (k : Nat) : List Node :=
  (List.range (2 ^ (9 - k))).map fun idx => htTreeNode h skSeed 3 0 k idx

private theorem eval_buildL3LevelsM (h : Hash) (skSeed : BitVec 128) :
    ∀ rem k acc, k + rem = 8 →
      evalWithAnswerFn h (buildL3LevelsM rem k (l3LevelList h skSeed k) acc) =
        acc.reverse ++ (List.range rem).map fun j => l3LevelList h skSeed (k + 1 + j) := by
  intro rem
  induction rem with
  | zero => intro k acc _; simp [buildL3LevelsM]
  | succ rem ih =>
    intro k acc hk
    rw [buildL3LevelsM, evalWithAnswerFn_bind, eval_htMerklePairL3M]
    have hnxt : ([] : List Node).reverse ++
        (List.range ((l3LevelList h skSeed k).length / 2)).map (fun j =>
          merkleNodeOf (h (wireH 3 0 (0 + j) k
            ((l3LevelList h skSeed k).getD (2 * j) 0)
            ((l3LevelList h skSeed k).getD (2 * j + 1) 0)))) =
        l3LevelList h skSeed (k + 1) := by
      have hlen : (l3LevelList h skSeed k).length / 2 = 2 ^ (9 - (k + 1)) := by
        simp only [l3LevelList, List.length_map, List.length_range]
        rw [show 9 - k = (9 - (k + 1)) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      simp only [List.reverse_nil, List.nil_append, hlen]
      unfold l3LevelList
      apply List.map_congr_left; intro j hj
      have hjLt := List.mem_range.mp hj
      have h2j0 : 2 * j < 2 ^ (9 - k) := by
        rw [show 9 - k = (9 - (k + 1)) + 1 by omega, pow_succ]; omega
      have h2j1 : 2 * j + 1 < 2 ^ (9 - k) := by
        rw [show 9 - k = (9 - (k + 1)) + 1 by omega, pow_succ]; omega
      rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_map, List.getElem?_range h2j0, List.getElem?_range h2j1]
      rfl
    rw [hnxt, ih (k + 1) _ (by omega)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [list_range_succ_zero, List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl ?_
    apply List.map_congr_left; intro j _
    simp only [Function.comp_def, show k + 1 + 1 + j = k + 1 + (j + 1) by omega]


/-! ### The ordinary heap, the stopped top search and the frozen heap

`ordinaryL3Heap` is the accepted heap (the ordinary `htTreeNode` rows). The pilot's search
replaces, as one spine, the labels at (height, index) = (6,7), (7,3), (8,1) by the first winning
candidate; `frozenL3Heap h seed w` is the ordinary heap with an arbitrary spine `w` installed,
and `canonL3Heap h seed` the heap the build actually returns on success (the ordinary heap on
exhaustion, a value neither program ever returns). -/

private theorem htTreeNode_parent_sc (h : Hash) (seed : BitVec 128) (ly tr k i : Nat) :
    htTreeNode h seed ly tr (k + 1) i = merkleNodeOf (h (wireH ly tr i k
      (htTreeNode h seed ly tr k (2 * i)) (htTreeNode h seed ly tr k (2 * i + 1)))) := rfl

def ordinaryL3Heap (h : Hash) (skSeed : BitVec 128) : L3Heap :=
  ⟨(List.range 9).map fun k => l3LevelList h skSeed k⟩

theorem ordinaryL3Heap_level_getD (h : Hash) (skSeed : BitVec 128) {k idx : Nat}
    (hk : k ≤ 8) (hidx : idx < 2 ^ (9 - k)) :
    ((ordinaryL3Heap h skSeed).level k).getD idx 0 = htTreeNode h skSeed 3 0 k idx := by
  simp only [L3Heap.level, ordinaryL3Heap, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : k < 9), Option.map_some, Option.getD_some,
    l3LevelList, List.getElem?_range hidx]

/-- The observed ordinary build is the accepted heap. -/
theorem ordinaryHeapEval_eq (h : Hash) (skSeed : BitVec 128) :
    ordinaryHeapEval h skSeed = ordinaryL3Heap h skSeed := by
  rw [ordinaryHeapEval_def, eval_buildL3LeavesM h skSeed 512 [] le_rfl]
  have hl0 : ([] : List Node).reverse ++ (List.range 512).map (fun j => htTreeNode h skSeed 3 0 0 (512 - 512 + j)) =
      l3LevelList h skSeed 0 := by
    unfold l3LevelList
    rw [show (2 ^ (9 - 0) : Nat) = 512 by decide]
    simp only [List.reverse_nil, List.nil_append, Nat.sub_self, Nat.zero_add]
  rw [hl0, eval_buildL3LevelsM h skSeed 8 0 [l3LevelList h skSeed 0] rfl]
  have hlvls : [l3LevelList h skSeed 0].reverse ++ (List.range 8).map (fun j => l3LevelList h skSeed (0 + 1 + j)) =
      (ordinaryL3Heap h skSeed).levels := by
    unfold ordinaryL3Heap
    conv_rhs => rw [show (9 : Nat) = 8 + 1 from rfl, list_range_succ_zero, List.map_cons, List.map_map]
    simp only [List.reverse_singleton, List.singleton_append, Nat.zero_add]
    refine congrArg₂ List.cons rfl (List.map_congr_left fun j _ => ?_)
    simp only [Function.comp_def, show 1 + j = j + 1 by omega]
  exact (congrArg L3Heap.mk hlvls).trans rfl

theorem eval_ordinaryL3BuildM_heap (h : Hash) (seed : BitVec 128) :
    evalWithAnswerFn h (ordinaryL3BuildM seed) = ordinaryL3Heap h seed := by
  rw [eval_ordinaryL3BuildM, ordinaryHeapEval_eq]

private theorem ordinary_topLeft (h : Hash) (seed : BitVec 128) :
    (ordinaryL3Heap h seed).topLeft = htTreeNode h seed 3 0 8 0 :=
  ordinaryL3Heap_level_getD h seed (k := 8) (idx := 0) le_rfl (by decide)

private theorem ordinary_topRight (h : Hash) (seed : BitVec 128) :
    (ordinaryL3Heap h seed).topRight = htTreeNode h seed 3 0 8 1 :=
  ordinaryL3Heap_level_getD h seed (k := 8) (idx := 1) le_rfl (by decide)

/-- Candidate `t` of the top search, on the ordinary labels. -/
def topCandidate (h : Hash) (seed : BitVec 128) (t : Nat) : L3Spine :=
  l3Candidate h (htTreeNode h seed 3 0 6 7) (htTreeNode h seed 3 0 6 6) (htTreeNode h seed 3 0 7 2) t

private theorem xor_ofNat_zero (d : Node) : d ^^^ BitVec.ofNat 129 0 = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp

/-- Candidate zero is the accepted (ordinary) spine. -/
theorem topCandidate_zero (h : Hash) (seed : BitVec 128) :
    topCandidate h seed 0 =
      ⟨0, htTreeNode h seed 3 0 6 7, htTreeNode h seed 3 0 7 3, htTreeNode h seed 3 0 8 1⟩ := by
  unfold topCandidate l3Candidate
  rw [xor_ofNat_zero]
  rfl

/-- The first hit is the named candidate and every earlier candidate misses; on exhaustion
*every* candidate misses, the zero-cost baseline included. -/
theorem l3SearchResult_spec (h : Hash) (seed : BitVec 128) :
    match l3SearchResult h seed with
    | .exhausted => ∀ t < TOP_TRIALS,
        (topCandidate h seed t).right.toNat % 256 ≠ (htTreeNode h seed 3 0 8 0).toNat % 256
    | .found w => w.tweak < TOP_TRIALS ∧ w = topCandidate h seed w.tweak ∧
        (topCandidate h seed w.tweak).right.toNat % 256 = (htTreeNode h seed 3 0 8 0).toNat % 256 ∧
        ∀ j < w.tweak,
          (topCandidate h seed j).right.toNat % 256 ≠ (htTreeNode h seed 3 0 8 0).toNat % 256 := by
  rw [← eval_searchL3SpineM_ordinary, ordinaryHeapEval_eq, searchL3SpineM_eq, ordinary_topLeft,
    ordinary_topRight,
    ordinaryL3Heap_level_getD h seed (k := 6) (idx := 7) (by decide) (by decide),
    ordinaryL3Heap_level_getD h seed (k := 6) (idx := 6) (by decide) (by decide),
    ordinaryL3Heap_level_getD h seed (k := 7) (idx := 3) (by decide) (by decide),
    ordinaryL3Heap_level_getD h seed (k := 7) (idx := 2) (by decide) (by decide)]
  have hT : TOP_TRIALS = 32768 := rfl
  by_cases hit0 : (htTreeNode h seed 3 0 8 1).toNat % 256 = (htTreeNode h seed 3 0 8 0).toNat % 256
  · rw [if_pos hit0, evalWithAnswerFn_pure]
    dsimp only
    refine ⟨by decide, (topCandidate_zero h seed).symm, ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    rw [topCandidate_zero]; exact hit0
  · rw [if_neg hit0]
    have tail := eval_searchL3NonzeroM_spec h (htTreeNode h seed 3 0 6 7) (htTreeNode h seed 3 0 6 6)
      (htTreeNode h seed 3 0 7 2) ((htTreeNode h seed 3 0 8 0).toNat % 256) (TOP_TRIALS - 1) 1
    revert tail
    cases evalWithAnswerFn h (searchL3NonzeroM (htTreeNode h seed 3 0 6 7) (htTreeNode h seed 3 0 6 6)
        (htTreeNode h seed 3 0 7 2) ((htTreeNode h seed 3 0 8 0).toNat % 256) (TOP_TRIALS - 1) 1) with
    | exhausted =>
      intro tail
      dsimp only at tail ⊢
      intro t ht
      cases t with
      | zero => rw [topCandidate_zero]; exact hit0
      | succ k => exact tail (k + 1) (by omega) (by omega)
    | found w =>
      intro tail
      dsimp only at tail ⊢
      obtain ⟨_, hb, hw, hr, hm⟩ := tail
      refine ⟨by omega, hw, (congrArg (fun v : L3Spine => v.right.toNat % 256) hw).symm.trans hr, ?_⟩
      intro j hj
      cases j with
      | zero => rw [topCandidate_zero]; exact hit0
      | succ k => exact hm (k + 1) (by omega) hj

private theorem found_spec {h : Hash} {seed : BitVec 128} {w : L3Spine}
    (hw : l3SearchResult h seed = .found w) :
    w.tweak < TOP_TRIALS ∧ w = topCandidate h seed w.tweak ∧
      (topCandidate h seed w.tweak).right.toNat % 256 = (htTreeNode h seed 3 0 8 0).toNat % 256 := by
  have hs := l3SearchResult_spec h seed
  rw [hw] at hs
  dsimp only at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- The three labels of the winning spine, as hash equations on the ordinary siblings. -/
theorem winner_labels {h : Hash} {seed : BitVec 128} {w : L3Spine}
    (hw : l3SearchResult h seed = .found w) :
    w.interval = htTreeNode h seed 3 0 6 7 ^^^ BitVec.ofNat 129 w.tweak ∧
    w.parent = merkleNodeOf (h (wireH 3 0 3 6 (htTreeNode h seed 3 0 6 6) w.interval)) ∧
    w.right = merkleNodeOf (h (wireH 3 0 1 7 (htTreeNode h seed 3 0 7 2) w.parent)) := by
  obtain ⟨-, hc, -⟩ := found_spec hw
  have hi : w.interval = htTreeNode h seed 3 0 6 7 ^^^ BitVec.ofNat 129 w.tweak :=
    (congrArg L3Spine.interval hc).trans rfl
  have hp : w.parent = merkleNodeOf (h (wireH 3 0 3 6 (htTreeNode h seed 3 0 6 6) w.interval)) := by
    rw [hi]; exact (congrArg L3Spine.parent hc).trans rfl
  have hr : w.right = merkleNodeOf (h (wireH 3 0 1 7 (htTreeNode h seed 3 0 7 2) w.parent)) := by
    rw [hp, hi]; exact (congrArg L3Spine.right hc).trans rfl
  exact ⟨hi, hp, hr⟩

/-- The ordinary heap with spine `w` installed (any `w`, winning or not). -/
def frozenL3Heap (h : Hash) (seed : BitVec 128) (w : L3Spine) : L3Heap :=
  (ordinaryL3Heap h seed).freeze w

private theorem lookup_ordinary (w : L3Spine) (k i : Nat) (nd : Node)
    (h6 : ¬ (k = 6 ∧ i = 7)) (h7 : ¬ (k = 7 ∧ i = 3)) (h8 : ¬ (k = 8 ∧ i = 1)) :
    w.lookup k i nd = nd := by
  unfold L3Spine.lookup
  split <;> first | rfl | (exfalso; omega)

private theorem mapIdx_getD_sc {α β : Type} (f : Nat → α → β) (xs : List α)
    (i : Nat) (hi : i < xs.length) (a : α) (b : β) :
    (xs.mapIdx f).getD i b = f i (xs.getD i a) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show i < (xs.mapIdx f).length by simpa using hi),
    Option.getD_some, List.getElem_mapIdx]

private theorem freeze_level_getD_sc (hp : L3Heap) (w : L3Spine) (k idx : Nat)
    (hk' : k < hp.levels.length) (hi : idx < (hp.levels.getD k []).length) :
    ((hp.freeze w).level k).getD idx 0 = w.lookup k idx ((hp.levels.getD k []).getD idx 0) := by
  show (((hp.levels.mapIdx fun n row => if n < 6 then row else row.mapIdx (w.lookup n)).getD k []).getD idx 0) = _
  rw [mapIdx_getD_sc _ _ k hk' [] []]
  by_cases hsmall : k < 6
  · rw [if_pos hsmall]
    exact (lookup_ordinary w k idx _ (by omega) (by omega) (by omega)).symm
  · rw [if_neg hsmall, mapIdx_getD_sc (w.lookup k) (hp.levels.getD k []) idx hi 0 0]

theorem frozenL3Heap_level_getD (h : Hash) (seed : BitVec 128) (w : L3Spine)
    {k idx : Nat} (hk : k ≤ 8) (hi : idx < 2 ^ (9 - k)) :
    ((frozenL3Heap h seed w).level k).getD idx 0 = w.lookup k idx (htTreeNode h seed 3 0 k idx) := by
  have hk9 : k < 9 := by omega
  have hlevels : (ordinaryL3Heap h seed).levels.length = 9 := by
    simp only [ordinaryL3Heap, List.length_map, List.length_range]
  have hrow : (ordinaryL3Heap h seed).levels.getD k [] = l3LevelList h seed k := by
    simp only [ordinaryL3Heap, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk9, Option.map_some, Option.getD_some]
  have hlen : ((ordinaryL3Heap h seed).levels.getD k []).length = 2 ^ (9 - k) := by
    rw [hrow, l3LevelList, List.length_map, List.length_range]
  rw [frozenL3Heap, freeze_level_getD_sc _ _ k idx (by rw [hlevels]; exact hk9) (by rw [hlen]; exact hi)]
  rw [show ((ordinaryL3Heap h seed).levels.getD k []).getD idx 0 = htTreeNode h seed 3 0 k idx from
    ordinaryL3Heap_level_getD h seed hk hi]

theorem frozenL3Heap_topLeft (h : Hash) (seed : BitVec 128) (w : L3Spine) :
    (frozenL3Heap h seed w).topLeft = (ordinaryL3Heap h seed).topLeft := by
  unfold L3Heap.topLeft
  rw [frozenL3Heap_level_getD h seed w (k := 8) (idx := 0) le_rfl (by decide),
    ordinaryL3Heap_level_getD h seed (k := 8) (idx := 0) le_rfl (by decide)]
  exact lookup_ordinary w 8 0 _ (by omega) (by omega) (by omega)

theorem frozenL3Heap_topRight (h : Hash) (seed : BitVec 128) (w : L3Spine) :
    (frozenL3Heap h seed w).topRight = w.right := by
  unfold L3Heap.topRight
  rw [frozenL3Heap_level_getD h seed w (k := 8) (idx := 1) le_rfl (by decide)]
  rfl

private theorem frozen_leaf_any (h : Hash) (seed : BitVec 128) (w : L3Spine) :
    ∀ i, i < 512 → ((frozenL3Heap h seed w).level 0).getD i 0 = htTreeNode h seed 3 0 0 i := by
  intro i hi
  rw [frozenL3Heap_level_getD h seed w (k := 0) (idx := i) (by decide) hi]
  exact lookup_ordinary w 0 i _ (by omega) (by omega) (by omega)

/-- The canonical (analysis) heap for each search result. -/
def canonOfSearch (h : Hash) (seed : BitVec 128) : PadResult L3Spine → L3Heap
  | .exhausted => ordinaryL3Heap h seed
  | .found w => frozenL3Heap h seed w

/-- The heap the build returns on success; the ordinary heap on exhaustion (unreturned). -/
def canonL3Heap (h : Hash) (seed : BitVec 128) : L3Heap :=
  canonOfSearch h seed (l3SearchResult h seed)

def searchNode (h : Hash) (seed : BitVec 128) : PadResult L3Spine → Nat → Nat → Node
  | .exhausted, k, i => htTreeNode h seed 3 0 k i
  | .found w, k, i => w.lookup k i (htTreeNode h seed 3 0 k i)

/-- The label stored at (height `k`, index `i`) of the canonical top heap. -/
def frozenL3Node (h : Hash) (seed : BitVec 128) (k i : Nat) : Node :=
  searchNode h seed (l3SearchResult h seed) k i

theorem canonL3Heap_of_found {h : Hash} {seed : BitVec 128} {w : L3Spine}
    (hw : l3SearchResult h seed = .found w) : canonL3Heap h seed = frozenL3Heap h seed w := by
  unfold canonL3Heap; rw [hw]; rfl

theorem canonL3Heap_of_exhausted {h : Hash} {seed : BitVec 128}
    (hw : l3SearchResult h seed = .exhausted) : canonL3Heap h seed = ordinaryL3Heap h seed := by
  unfold canonL3Heap; rw [hw]; rfl

theorem frozenL3Node_of_found {h : Hash} {seed : BitVec 128} {w : L3Spine}
    (hw : l3SearchResult h seed = .found w) (k i : Nat) :
    frozenL3Node h seed k i = w.lookup k i (htTreeNode h seed 3 0 k i) := by
  unfold frozenL3Node; rw [hw]; rfl

theorem frozenL3Node_ordinary (h : Hash) (seed : BitVec 128) {k i : Nat}
    (h6 : ¬ (k = 6 ∧ i = 7)) (h7 : ¬ (k = 7 ∧ i = 3)) (h8 : ¬ (k = 8 ∧ i = 1)) :
    frozenL3Node h seed k i = htTreeNode h seed 3 0 k i := by
  unfold frozenL3Node
  cases l3SearchResult h seed with
  | exhausted => rfl
  | found w => exact lookup_ordinary w k i _ h6 h7 h8

theorem frozenL3Node_leaf (h : Hash) (seed : BitVec 128) (i : Nat) :
    frozenL3Node h seed 0 i = htTreeNode h seed 3 0 0 i :=
  frozenL3Node_ordinary h seed (by omega) (by omega) (by omega)

theorem canonL3Heap_level_getD (h : Hash) (skSeed : BitVec 128) {k idx : Nat}
    (hk : k ≤ 8) (hidx : idx < 2 ^ (9 - k)) :
    ((canonL3Heap h skSeed).level k).getD idx 0 = frozenL3Node h skSeed k idx := by
  unfold canonL3Heap frozenL3Node
  cases l3SearchResult h skSeed with
  | exhausted => exact ordinaryL3Heap_level_getD h skSeed hk hidx
  | found w => exact frozenL3Heap_level_getD h skSeed w hk hidx

private theorem canon_leaf (h : Hash) (seed : BitVec 128) :
    ∀ i, i < 512 → ((canonL3Heap h seed).level 0).getD i 0 = htTreeNode h seed 3 0 0 i := fun i hi =>
  (canonL3Heap_level_getD h seed (k := 0) (idx := i) (by decide) hi).trans (frozenL3Node_leaf h seed i)

/-- The final hash of the canonical frozen halves (keygen's root on success). -/
def htRoot3Raw (h : Hash) (skSeed : BitVec 128) : BitVec 256 :=
  h (wireH 3 0 0 8 (frozenL3Node h skSeed 8 0) (frozenL3Node h skSeed 8 1))

theorem canonL3Heap_topLeft (h : Hash) (seed : BitVec 128) :
    (canonL3Heap h seed).topLeft = frozenL3Node h seed 8 0 :=
  canonL3Heap_level_getD h seed (k := 8) (idx := 0) le_rfl (by decide)

theorem canonL3Heap_topRight (h : Hash) (seed : BitVec 128) :
    (canonL3Heap h seed).topRight = frozenL3Node h seed 8 1 :=
  canonL3Heap_level_getD h seed (k := 8) (idx := 1) le_rfl (by decide)

theorem canonL3Heap_topSib (h : Hash) (skSeed : BitVec 128) {lf3 : Nat} (hlf3 : lf3 < 512) :
    (canonL3Heap h skSeed).topSib lf3 = frozenL3Node h skSeed 8 ((lf3 / 2 ^ 8) ^^^ 1) := by
  unfold L3Heap.topSib
  rw [canonL3Heap_topLeft, canonL3Heap_topRight]
  have h01 : lf3 / 256 = 0 ∨ lf3 / 256 = 1 := by omega
  rcases h01 with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem tweak_inMerkle {d : Node} (hd : InMerkle d) {t : Nat} (ht : t < TOP_TRIALS) :
    InMerkle (d ^^^ BitVec.ofNat 129 t) := by
  have ht15 : t < 2 ^ 15 := ht
  have ht129 : t < 2 ^ 129 := lt_of_lt_of_le ht15 (Nat.pow_le_pow_right (by decide) (by decide))
  have hdiv : (d.toNat ^^^ t) / 32768 = d.toNat / 32768 := by
    show (d.toNat ^^^ t) / 2 ^ 15 = d.toNat / 2 ^ 15
    apply Nat.eq_of_testBit_eq
    intro i
    have hti : t.testBit (i + 15) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ht15 (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor, hti, Bool.xor_false]
  have hd' : d.toNat < 221981075296080950774935779066817544192 := hd
  unfold InMerkle
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht129]
  show d.toNat ^^^ t < 221981075296080950774935779066817544192
  omega

theorem frozenL3Node_inMerkle (h : Hash) (seed : BitVec 128) (k i : Nat) :
    InMerkle (frozenL3Node h seed k i) := by
  cases hR : l3SearchResult h seed with
  | exhausted =>
    unfold frozenL3Node; rw [hR]; exact htTreeNode_inMerkle h seed 3 0 k i
  | found w =>
    rw [frozenL3Node_of_found hR]
    obtain ⟨hlt, -, -⟩ := found_spec hR
    obtain ⟨hi, hp, hr⟩ := winner_labels hR
    by_cases h6 : k = 6 ∧ i = 7
    · obtain ⟨rfl, rfl⟩ := h6
      show InMerkle w.interval
      rw [hi]; exact tweak_inMerkle (htTreeNode_inMerkle h seed 3 0 6 7) hlt
    by_cases h7 : k = 7 ∧ i = 3
    · obtain ⟨rfl, rfl⟩ := h7
      show InMerkle w.parent
      rw [hp]; exact inMerkle_merkleNodeOf _
    by_cases h8 : k = 8 ∧ i = 1
    · obtain ⟨rfl, rfl⟩ := h8
      show InMerkle w.right
      rw [hr]; exact inMerkle_merkleNodeOf _
    rw [lookup_ordinary w k i _ h6 h7 h8]
    exact htTreeNode_inMerkle h seed 3 0 k i

/-- Every join below the halves holds on the frozen labels, except the output replaced at
(6,7), which no live leaf's path computes. -/
theorem frozenL3Node_parent (h : Hash) (seed : BitVec 128) (k i : Nat)
    (hk : k < 8) (hc : ¬ (k = 5 ∧ i = 7)) :
    frozenL3Node h seed (k + 1) i =
      merkleNodeOf (h (wireH 3 0 i k (frozenL3Node h seed k (2 * i))
        (frozenL3Node h seed k (2 * i + 1)))) := by
  cases hR : l3SearchResult h seed with
  | exhausted =>
    unfold frozenL3Node; rw [hR]; exact htTreeNode_parent_sc h seed 3 0 k i
  | found w =>
    rw [frozenL3Node_of_found hR, frozenL3Node_of_found hR, frozenL3Node_of_found hR]
    obtain ⟨hi, hp, hr⟩ := winner_labels hR
    by_cases h63 : k = 6 ∧ i = 3
    · obtain ⟨rfl, rfl⟩ := h63
      show w.parent = merkleNodeOf (h (wireH 3 0 3 6 (htTreeNode h seed 3 0 6 6) w.interval))
      exact hp
    by_cases h71 : k = 7 ∧ i = 1
    · obtain ⟨rfl, rfl⟩ := h71
      show w.right = merkleNodeOf (h (wireH 3 0 1 7 (htTreeNode h seed 3 0 7 2) w.parent))
      exact hr
    rw [lookup_ordinary w (k + 1) i _ (by omega) (by omega) (by omega),
      lookup_ordinary w k (2 * i) _ (by omega) (by omega) (by omega),
      lookup_ordinary w k (2 * i + 1) _ (by omega) (by omega) (by omega)]
    exact htTreeNode_parent_sc h seed 3 0 k i

/-- On structural success the two frozen halves agree on their low 8 bits. -/
theorem frozenHalves_agree (h : Hash) (seed : BitVec 128) (hs : l3SearchResult h seed ≠ .exhausted) :
    (canonL3Heap h seed).topLeft.toNat % 256 = (canonL3Heap h seed).topRight.toNat % 256 := by
  rw [canonL3Heap_topLeft, canonL3Heap_topRight]
  cases hR : l3SearchResult h seed with
  | exhausted => exact absurd hR hs
  | found w =>
    rw [frozenL3Node_of_found hR, frozenL3Node_of_found hR]
    obtain ⟨-, hc, hhit⟩ := found_spec hR
    have hright : w.right = (topCandidate h seed w.tweak).right := congrArg L3Spine.right hc
    show (htTreeNode h seed 3 0 8 0).toNat % 256 = w.right.toNat % 256
    rw [hright]; exact hhit.symm

/-- The successful build's root payload: unit for a signing build, the raw root for keygen. -/
def canonRootOutput (h : Hash) (seed : BitVec 128) : (b : Bool) → L3RootOutput b
  | false => ()
  | true => htRoot3Raw h seed

theorem eval_buildL3HeapM_spec (h : Hash) (skSeed : BitVec 128) (computeRoot : Bool) :
    evalWithAnswerFn h (buildL3HeapM skSeed computeRoot) =
      match l3SearchResult h skSeed with
      | .exhausted => .exhausted
      | .found _ => .found (canonL3Heap h skSeed, canonRootOutput h skSeed computeRoot) := by
  rw [eval_buildL3HeapM_from_search]
  cases hR : l3SearchResult h skSeed with
  | exhausted => rfl
  | found w =>
    dsimp only
    have hhp : (ordinaryHeapEval h skSeed).freeze w = canonL3Heap h skSeed := by
      rw [canonL3Heap_of_found hR, ordinaryHeapEval_eq]; rfl
    rw [hhp]
    cases computeRoot with
    | false => rfl
    | true =>
      show PadResult.found (canonL3Heap h skSeed,
        h (wireH 3 0 0 8 (canonL3Heap h skSeed).topLeft (canonL3Heap h skSeed).topRight)) = _
      rw [canonL3Heap_topLeft, canonL3Heap_topRight]
      rfl

theorem eval_keygenIdeal (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (keygenIdeal sk) =
      match l3SearchResult h (skSeedOf sk) with
      | .exhausted => none
      | .found _ => some (pkRootOf (htRoot3Raw h (skSeedOf sk))) := by
  rw [keygenIdeal_eq, evalWithAnswerFn_bind, eval_buildL3HeapM_spec]
  cases l3SearchResult h (skSeedOf sk) <;> rfl

/-- For the security files: the no-root build read through the search on the ordinary heap. -/
theorem eval_buildL3HeapM_false_search (h : Hash) (seed : BitVec 128) :
    evalWithAnswerFn h (buildL3HeapM seed false) =
      match evalWithAnswerFn h (searchL3SpineM (ordinaryL3Heap h seed)) with
      | .exhausted => .exhausted
      | .found w => .found (frozenL3Heap h seed w, ()) := by
  rw [eval_buildL3HeapM_from_search, ← eval_searchL3SpineM_ordinary, ordinaryHeapEval_eq]
  cases evalWithAnswerFn h (searchL3SpineM (ordinaryL3Heap h seed)) with
  | exhausted => rfl
  | found w => rfl

/-- For the security files: keygen read through the search on the ordinary heap. -/
theorem eval_keygenIdeal_search (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (keygenIdeal sk) =
      match evalWithAnswerFn h (searchL3SpineM (ordinaryL3Heap h (skSeedOf sk))) with
      | .exhausted => none
      | .found w => some (pkRootOf (h (wireH 3 0 0 8
            (frozenL3Heap h (skSeedOf sk) w).topLeft (frozenL3Heap h (skSeedOf sk) w).topRight))) := by
  rw [keygenIdeal_eq, evalWithAnswerFn_bind, eval_buildL3HeapM_from_search,
    ← eval_searchL3SpineM_ordinary, ordinaryHeapEval_eq]
  cases evalWithAnswerFn h (searchL3SpineM (ordinaryL3Heap h (skSeedOf sk))) with
  | exhausted => rfl
  | found w => rfl

/-- For the budget files: the canonical heap is the build's heap; past exhaustion it is the ordinary one. -/
theorem canonL3Heap_eq_build (h : Hash) (seed : BitVec 128) :
    canonL3Heap h seed =
      match evalWithAnswerFn h (buildL3HeapM seed false) with
      | .found (hp, _) => hp
      | .exhausted => evalWithAnswerFn h (ordinaryL3BuildM seed) := by
  rw [eval_buildL3HeapM_from_search, eval_ordinaryL3BuildM, ordinaryHeapEval_eq]
  unfold canonL3Heap
  cases l3SearchResult h seed with
  | exhausted => rfl
  | found w => rfl

/-! ### HT Subtree (`htSubtreeM`) & Layer Signing / Verification Correctness -/

theorem eval_htSubtreeM_spec (h : Hash) (skSeed : BitVec 128) (ly tree targetLf : Nat)
    (v : WotsDigits) (hv : wotsValidX ly v) (precompSib : Nat)
    (hnePre : targetLf ≠ precompSib) (htgtN : targetLf < htN ly) :
    ∀ k base, base % 2 ^ k = 0 →
      evalWithAnswerFn h (htSubtreeM skSeed ly tree targetLf v precompSib
          (htTreeNode h skSeed ly tree 0 precompSib) k base) =
        (htTreeNode h skSeed ly tree k (base / 2 ^ k),
         if base ≤ targetLf ∧ targetLf < base + 2 ^ k then
           (List.range k).map fun j => htTreeNode h skSeed ly tree j ((targetLf / 2 ^ j) ^^^ 1)
         else [],
         if base ≤ targetLf ∧ targetLf < base + 2 ^ k then
           some ((List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree targetLf c v)
         else none) := by
  intro k
  induction k with
  | zero =>
    intro base _
    simp only [htSubtreeM, pow_zero, Nat.div_one, List.range_zero, List.map_nil]
    have hdig : ∀ w, some v = some w → ∀ c < htL ly, wotsNat w c ≤ htW ly - 1 := by
      intro w hw c hc; injection hw with hw; subst hw
      have hL22 := htL_le_22 ly; have := hv.1.1 ⟨c, by omega⟩
      simp only [wotsNat, show c < 22 by omega, ↓reduceDIte]; omega
    by_cases hp : base = precompSib
    · rw [if_pos hp, evalWithAnswerFn_pure]
      have hnot : ¬ (base ≤ targetLf ∧ targetLf < base + 1) := by omega
      rw [if_neg hnot, if_neg hnot, hp]
    · rw [if_neg hp]
      by_cases hn : base < htN ly
      · rw [if_pos hn]
        by_cases ht : base = targetLf
        · rw [if_pos ht, evalWithAnswerFn_bind, eval_htLeafM_spec h skSeed ly tree base (some v) hdig,
            evalWithAnswerFn_pure, if_pos (by omega), if_pos (by omega)]
          simp only [htTreeNode, ht, htgtN, ↓reduceIte]
        · rw [if_neg ht, evalWithAnswerFn_bind, eval_htLeafM_spec h skSeed ly tree base none (fun _ h => by cases h),
            evalWithAnswerFn_pure, if_neg (by omega), if_neg (by omega)]
          simp only [htTreeNode, hn, ↓reduceIte]
      · rw [if_neg hn, evalWithAnswerFn_bind, eval_htPadLeafM, evalWithAnswerFn_pure,
          if_neg (by omega), if_neg (by omega)]
        simp only [htTreeNode, hn, ↓reduceIte]
  | succ k ih =>
    intro base hmod
    have hdiv2 : base / 2 ^ k = 2 * (base / 2 ^ (k + 1)) := by
      rw [pow_succ] at hmod ⊢
      have h1 : base = 2 ^ k * 2 * (base / (2 ^ k * 2)) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
      conv_lhs => rw [h1, show 2 ^ k * 2 * (base / (2 ^ k * 2)) = 2 ^ k * (2 * (base / (2 ^ k * 2))) by ring]
      exact Nat.mul_div_cancel_left _ (by positivity)
    have hmodL : base % 2 ^ k = 0 := by
      rw [pow_succ] at hmod
      exact Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right (2 ^ k) 2) (Nat.dvd_of_mod_eq_zero hmod))
    have hmodR : (base + 2 ^ k) % 2 ^ k = 0 := by
      rw [Nat.add_mod, hmodL, Nat.zero_add, Nat.mod_self, Nat.zero_mod]
    have hdivR : (base + 2 ^ k) / 2 ^ k = 2 * (base / 2 ^ (k + 1)) + 1 := by
      rw [Nat.add_div_right _ (by positivity : 0 < 2 ^ k), hdiv2]
    rw [htSubtreeM, evalWithAnswerFn_bind, ih base hmodL]; dsimp only
    rw [evalWithAnswerFn_bind, ih (base + 2 ^ k) hmodR]; dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    rw [hdiv2, hdivR]
    have hnd : merkleNodeOf (h (wireH ly tree (base / 2 ^ (k + 1)) k
        (htTreeNode h skSeed ly tree k (2 * (base / 2 ^ (k + 1))))
        (htTreeNode h skSeed ly tree k (2 * (base / 2 ^ (k + 1)) + 1)))) =
        htTreeNode h skSeed ly tree (k + 1) (base / 2 ^ (k + 1)) := rfl
    rw [hnd]
    have hpow2 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
    by_cases hin : base ≤ targetLf ∧ targetLf < base + 2 * 2 ^ k
    · rw [if_pos hin]
      have hin' : base ≤ targetLf ∧ targetLf < base + 2 ^ (k + 1) := by rwa [← hpow2]
      by_cases hl : targetLf < base + 2 ^ k
      · rw [if_pos hl, evalWithAnswerFn_pure, if_pos ⟨hin.1, hl⟩, if_pos ⟨hin.1, hl⟩, if_pos hin', if_pos hin']
        have hb : base / 2 ^ k * 2 ^ k = base := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmodL)
        have hqt : targetLf / 2 ^ k = 2 * (base / 2 ^ (k + 1)) := by
          have hd : targetLf / 2 ^ k = base / 2 ^ k := by
            apply Nat.div_eq_of_lt_le
            · rw [hb]; exact hin.1
            · rw [Nat.add_mul, Nat.one_mul, hb]; exact hl
          rw [hd, hdiv2]
        have hsib : (targetLf / 2 ^ k) ^^^ 1 = 2 * (base / 2 ^ (k + 1)) + 1 := by
          rw [hqt, nat_xor_one_eq, if_pos (by omega)]
        simp only [List.range_succ, List.map_append, List.map_singleton, hsib]
      · rw [if_neg hl, evalWithAnswerFn_pure, if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩,
          if_pos hin', if_pos hin']
        have hb : (base + 2 ^ k) / 2 ^ k * 2 ^ k = base + 2 ^ k := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmodR)
        have hqt : targetLf / 2 ^ k = 2 * (base / 2 ^ (k + 1)) + 1 := by
          have hd : targetLf / 2 ^ k = (base + 2 ^ k) / 2 ^ k := by
            apply Nat.div_eq_of_lt_le
            · rw [hb]; omega
            · rw [Nat.add_mul, Nat.one_mul, hb]; omega
          rw [hd, hdivR]
        have hsib : (targetLf / 2 ^ k) ^^^ 1 = 2 * (base / 2 ^ (k + 1)) := by
          rw [hqt, nat_xor_one_eq, if_neg (by omega)]; omega
        simp only [List.range_succ, List.map_append, List.map_singleton, hsib]
    · rw [if_neg hin, evalWithAnswerFn_pure]
      have hin' : ¬ (base ≤ targetLf ∧ targetLf < base + 2 ^ (k + 1)) := by rwa [← hpow2]
      rw [if_neg hin', if_neg hin']

private theorem eval_htVerifyClimbM (h : Hash) (skSeed : BitVec 128) (ly tree lf : Nat) :
    ∀ rem k authList lastRaw,
      (∀ j < rem, authList.getD (k + j) 0 = htTreeNode h skSeed ly tree (k + j) ((lf / 2 ^ (k + j)) ^^^ 1)) →
      let res := evalWithAnswerFn h (htVerifyClimbM ly tree authList rem k (lf / 2 ^ k)
        (htTreeNode h skSeed ly tree k (lf / 2 ^ k)) lastRaw)
      res.1 = htTreeNode h skSeed ly tree (k + rem) (lf / 2 ^ (k + rem)) ∧
      (rem > 0 → res.2 = h (wireH ly tree (lf / 2 ^ (k + rem)) (k + rem - 1)
        (htTreeNode h skSeed ly tree (k + rem - 1) (2 * (lf / 2 ^ (k + rem))))
        (htTreeNode h skSeed ly tree (k + rem - 1) (2 * (lf / 2 ^ (k + rem)) + 1)))) := by
  intro rem
  induction rem with
  | zero => intro k authList lastRaw _; simp [htVerifyClimbM]
  | succ rem ih =>
    intro k authList lastRaw hauth
    rw [htVerifyClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have h0 := hauth 0 (by omega); rw [Nat.add_zero] at h0
    set idx := lf / 2 ^ k
    have hdiv : idx / 2 = lf / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    have hpair : (if idx % 2 = 0 then htTreeNode h skSeed ly tree k idx else authList.getD k 0) =
        htTreeNode h skSeed ly tree k (2 * (idx / 2)) ∧
      (if idx % 2 = 0 then authList.getD k 0 else htTreeNode h skSeed ly tree k idx) =
        htTreeNode h skSeed ly tree k (2 * (idx / 2) + 1) := by
      rw [h0, nat_xor_one_eq]
      by_cases he : idx % 2 = 0
      · rw [if_pos he, if_pos he, if_pos he, show 2 * (idx / 2) = idx by omega]; exact ⟨rfl, rfl⟩
      · have hidx1 : 1 ≤ idx := Nat.pos_of_ne_zero (fun h0 => he (by simp [h0]))
        rw [if_neg he, if_neg he, if_neg he, show 2 * (idx / 2) = idx - 1 by omega,
          Nat.sub_add_cancel hidx1]; exact ⟨rfl, rfl⟩
    rw [hpair.1, hpair.2, hdiv]
    have hnxt : merkleNodeOf (h (wireH ly tree (lf / 2 ^ (k + 1)) k
        (htTreeNode h skSeed ly tree k (2 * (lf / 2 ^ (k + 1))))
        (htTreeNode h skSeed ly tree k (2 * (lf / 2 ^ (k + 1)) + 1)))) =
        htTreeNode h skSeed ly tree (k + 1) (lf / 2 ^ (k + 1)) := rfl
    rw [hnxt]
    cases rem with
    | zero =>
      simp only [htVerifyClimbM, evalWithAnswerFn_pure,
        gt_iff_lt, Nat.zero_lt_succ, forall_const, true_and]
      rfl
    | succ rem' =>
      have hrec := ih (k + 1) authList
        (h (wireH ly tree (lf / 2 ^ (k + 1)) k
          (htTreeNode h skSeed ly tree k (2 * (lf / 2 ^ (k + 1))))
          (htTreeNode h skSeed ly tree k (2 * (lf / 2 ^ (k + 1)) + 1))))
        (fun j hj => by
          have := hauth (j + 1) (by omega)
          rwa [show k + (j + 1) = k + 1 + j by omega] at this)
      dsimp only at hrec
      have hidxEq : k + 1 + (rem' + 1) = k + (rem' + 1 + 1) := by omega
      rw [hidxEq] at hrec
      exact ⟨hrec.1, fun _ => hrec.2 (by omega)⟩

/-- The verifier's climb through an arbitrary labelling `T` whose joins along the path hold. -/
private theorem eval_htVerifyClimbM_T (h : Hash) (ly tree lf : Nat) (T : Nat → Nat → Node) :
    ∀ rem k authList lastRaw,
      (∀ j < rem, authList.getD (k + j) 0 = T (k + j) ((lf / 2 ^ (k + j)) ^^^ 1)) →
      (∀ j < rem, T (k + j + 1) (lf / 2 ^ (k + j + 1)) =
        merkleNodeOf (h (wireH ly tree (lf / 2 ^ (k + j + 1)) (k + j)
          (T (k + j) (2 * (lf / 2 ^ (k + j + 1)))) (T (k + j) (2 * (lf / 2 ^ (k + j + 1)) + 1))))) →
      (evalWithAnswerFn h (htVerifyClimbM ly tree authList rem k (lf / 2 ^ k) (T k (lf / 2 ^ k)) lastRaw)).1 =
        T (k + rem) (lf / 2 ^ (k + rem)) := by
  intro rem
  induction rem with
  | zero => intro k authList lastRaw _ _; simp [htVerifyClimbM]
  | succ rem ih =>
    intro k authList lastRaw hauth hjoin
    rw [htVerifyClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have h0 := hauth 0 (by omega); simp only [Nat.add_zero] at h0
    have hj0 := hjoin 0 (by omega); simp only [Nat.add_zero] at hj0
    set idx := lf / 2 ^ k
    have hdiv : idx / 2 = lf / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    have hpair : (if idx % 2 = 0 then T k idx else authList.getD k 0) = T k (2 * (idx / 2)) ∧
      (if idx % 2 = 0 then authList.getD k 0 else T k idx) = T k (2 * (idx / 2) + 1) := by
      rw [h0, nat_xor_one_eq]
      by_cases he : idx % 2 = 0
      · rw [if_pos he, if_pos he, if_pos he, show 2 * (idx / 2) = idx by omega]; exact ⟨rfl, rfl⟩
      · have hidx1 : 1 ≤ idx := Nat.pos_of_ne_zero (fun h0 => he (by simp [h0]))
        rw [if_neg he, if_neg he, if_neg he, show 2 * (idx / 2) = idx - 1 by omega,
          Nat.sub_add_cancel hidx1]; exact ⟨rfl, rfl⟩
    rw [hpair.1, hpair.2, hdiv, ← hj0]
    have hrec := ih (k + 1) authList
      (h (wireH ly tree (lf / 2 ^ (k + 1)) k
        (T k (2 * (lf / 2 ^ (k + 1)))) (T k (2 * (lf / 2 ^ (k + 1)) + 1))))
      (fun j hj => by
        have := hauth (j + 1) (by omega)
        rwa [show k + (j + 1) = k + 1 + j by omega] at this)
      (fun j hj => by
        have := hjoin (j + 1) (by omega)
        rwa [show k + (j + 1) = k + 1 + j by omega] at this)
    rw [show k + (rem + 1) = k + 1 + rem by omega]
    exact hrec

/-! ### Canonical HT Layer Search, Signing & Verification Bridge -/

def htCanonCur (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) : Nat → Node × Node
  | 0 => bgsTopPair h skSeed gd.posNat
  | ly + 1 =>
      (htTreeNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 0,
       htTreeNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 1)

def htCanonAuth0 (h : Hash) (skSeed : BitVec 128) (ly tree lf : Nat) : Node :=
  htTreeNode h skSeed ly tree 0 (lf ^^^ 1)

def htLayerFailsAt (h : Hash) (skSeed : BitVec 128) (ly tree lf : Nat) (curL curR : Node) : Prop :=
  evalWithAnswerFn h (searchLoop
    (fun ctr => wireHWots ly tree lf ctr curL curR)
    (decodeHWotsTarget ly (auth0Strip ly (htCanonAuth0 h skSeed ly tree lf)).2)
    (htMaxCtr ly) 0) = none

def htLayerFails3 (h : Hash) (skSeed : BitVec 128) (lf3 : Nat) : Prop :=
  htLayerFailsAt h skSeed 3 0 lf3
    (htTreeNode h skSeed 2 lf3 8 0) (htTreeNode h skSeed 2 lf3 8 1)

def htLayerFails2 (h : Hash) (skSeed : BitVec 128) (lf3 lf2 : Nat) : Prop :=
  htLayerFailsAt h skSeed 2 lf3 lf2
    (htTreeNode h skSeed 1 (lf2 + 512 * lf3) 9 0) (htTreeNode h skSeed 1 (lf2 + 512 * lf3) 9 1)

theorem gd_htTree_eq (gd : GoodDigest) :
    htTree 3 gd.posNat = 0 ∧
    htTree 2 gd.posNat = gd.lf3.val ∧
    htTree 1 gd.posNat = gd.lf2.val + 512 * gd.lf3.val := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  simp only [htN] at h0 h1 h2 h3
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htTree, htBitOffset, htHeight]
  refine ⟨by omega, by omega, by omega⟩

theorem gd_htLeafAt_lt (gd : GoodDigest) {ly : Nat} (hly : ly < 4) :
    gd.htLeafAt ly < htN ly := by
  have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact gd.lf0.isLt
  · exact gd.lf1.isLt
  · exact gd.lf2.isLt
  · exact gd.lf3.isLt

theorem htN_even (ly : Nat) : htN ly % 2 = 0 := by
  rcases ly with _ | _ | _ | _ | k <;> simp [htN]

theorem htN_le_pow_height {ly : Nat} (hly : ly < 4) : htN ly ≤ 2 ^ htHeight ly := by
  have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

/-- A top heap whose stored labels are `T`, whose leaves are the ordinary ones, and whose joins
hold everywhere except at the output (6,7), which no live leaf's path computes. -/
structure TopHeapOK (h : Hash) (seed : BitVec 128) (hp : L3Heap) (T : Nat → Nat → Node) : Prop where
  level : ∀ k idx, k ≤ 8 → idx < 2 ^ (9 - k) → (hp.level k).getD idx 0 = T k idx
  leaf : ∀ i, T 0 i = htTreeNode h seed 3 0 0 i
  join : ∀ k i, k < 8 → ¬ (k = 5 ∧ i = 7) →
    T (k + 1) i = merkleNodeOf (h (wireH 3 0 i k (T k (2 * i)) (T k (2 * i + 1))))
  merkle : ∀ k i, InMerkle (T k i)

theorem canon_topHeapOK (h : Hash) (seed : BitVec 128) :
    TopHeapOK h seed (canonL3Heap h seed) (frozenL3Node h seed) :=
  ⟨fun _ _ hk hi => canonL3Heap_level_getD h seed hk hi, frozenL3Node_leaf h seed,
    frozenL3Node_parent h seed, frozenL3Node_inMerkle h seed⟩

theorem ordinary_topHeapOK (h : Hash) (seed : BitVec 128) :
    TopHeapOK h seed (ordinaryL3Heap h seed) (htTreeNode h seed 3 0) :=
  ⟨fun _ _ hk hi => ordinaryL3Heap_level_getD h seed hk hi, fun _ => rfl,
    fun k i _ _ => htTreeNode_parent_sc h seed 3 0 k i, htTreeNode_inMerkle h seed 3 0⟩

/-- Every live top leaf's authentication path through the canonical frozen heap climbs, by the
verifier's eight joins, to the leaf's own frozen half. -/
theorem eval_frozenTopPath (h : Hash) (seed : BitVec 128) {lf : Nat} (hlf : lf < htN 3)
    (lastRaw : BitVec 256) :
    (evalWithAnswerFn h (htVerifyClimbM 3 0
      ((canonL3Heap h seed).auth0 lf :: (canonL3Heap h seed).authMid lf) 8 0 lf
      (htTreeNode h seed 3 0 0 lf) lastRaw)).1 = frozenL3Node h seed 8 (lf / 256) := by
  have hT := canon_topHeapOK h seed
  have hlfPow : lf < 2 ^ 9 := lt_of_lt_of_le hlf (by decide)
  have hA : ∀ j < 8, ((canonL3Heap h seed).auth0 lf :: (canonL3Heap h seed).authMid lf).getD (0 + j) 0 =
      frozenL3Node h seed (0 + j) ((lf / 2 ^ (0 + j)) ^^^ 1) := by
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.zero_add, pow_zero, Nat.div_one, List.getD_cons_zero, L3Heap.auth0]
      exact hT.level 0 _ (by decide) (lt_of_lt_of_le (nat_xor_one_lt_even (htN_even 3) hlf) (by decide))
    | succ j' =>
      simp only [Nat.zero_add, List.getD_cons_succ]
      have hlt : lf / 2 ^ (j' + 1) < 2 ^ (9 - (j' + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 9 - (j' + 1) + (j' + 1) = 9 by omega]
        exact hlfPow
      have hev : 2 ^ (9 - (j' + 1)) % 2 = 0 := by
        rw [show 9 - (j' + 1) = (8 - (j' + 1)) + 1 by omega, pow_succ]; omega
      simp only [L3Heap.authMid, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : j' < 7), Option.map_some, Option.getD_some]
      exact hT.level (j' + 1) _ (by omega) (nat_xor_one_lt_even hev hlt)
  have hJ : ∀ j < 8, frozenL3Node h seed (0 + j + 1) (lf / 2 ^ (0 + j + 1)) =
      merkleNodeOf (h (wireH 3 0 (lf / 2 ^ (0 + j + 1)) (0 + j)
        (frozenL3Node h seed (0 + j) (2 * (lf / 2 ^ (0 + j + 1))))
        (frozenL3Node h seed (0 + j) (2 * (lf / 2 ^ (0 + j + 1)) + 1)))) := by
    intro j hj
    apply hT.join (0 + j) _ (by omega)
    rintro ⟨hj5, hi7⟩
    have hlf' : lf < 416 := hlf
    rw [show 0 + j + 1 = 6 by omega, show (2 : Nat) ^ 6 = 64 from rfl] at hi7
    omega
  have hcl := eval_htVerifyClimbM_T h 3 0 lf (frozenL3Node h seed) 8 0 _ lastRaw hA hJ
  simp only [pow_zero, Nat.div_one, Nat.zero_add] at hcl
  rw [frozenL3Node_leaf] at hcl
  simpa using hcl

/-- On structural success, the late restoration from the compact (byte-cleared) quotient and the
message residue returns the signer's opposite half exactly, for every leaf of the top tree. -/
theorem frozenTopRestore (h : Hash) (seed : BitVec 128) (hs : l3SearchResult h seed ≠ .exhausted)
    {lf : Nat} (hlf : lf < 512) :
    authTopRestore (clearTopQuotient (authTopStrip ((canonL3Heap h seed).topSib lf)).1)
        (authTopStrip ((canonL3Heap h seed).topSib lf)).2 (frozenL3Node h seed 8 (lf / 256)) =
      some ((canonL3Heap h seed).topSib lf) := by
  have hagree := frozenHalves_agree h seed hs
  rw [canonL3Heap_topLeft, canonL3Heap_topRight] at hagree
  rw [canonL3Heap_topSib h seed hlf]
  have h01 : lf / 256 = 0 ∨ lf / 256 = 1 := by omega
  rcases h01 with h0 | h1
  · have hx : (lf / 2 ^ 8) ^^^ 1 = 1 := by simp [h0]
    rw [hx, h0]
    exact authTopRestore_strip (frozenL3Node_inMerkle h seed 8 1) hagree
  · have hx : (lf / 2 ^ 8) ^^^ 1 = 0 := by simp [h1]
    rw [hx, h1]
    exact authTopRestore_strip (frozenL3Node_inMerkle h seed 8 0) hagree.symm

/-- The verifier's top layer on a signer's opening through a heap satisfying `TopHeapOK`: eight
joins through the stored path, late restoration of the opposite half from the compact quotient and
the message residue, and the final join of the two halves in physical order. -/
private theorem eval_verifyHtLayerM_top_gen (h : Hash) (skSeed : BitVec 128) (hp : L3Heap)
    (T : Nat → Nat → Node) (hT : TopHeapOK h skSeed hp T) (gd : GoodDigest) (p : ParsedSig)
    (hly : 3 < 4) (curL curR : Node) (rCtr : Nat) (wdigs : WotsDigits)
    (hrP : p.rHt ⟨3, hly⟩ = rCtr)
    (hdecCarry : decodeHWotsCarry 3 (h (wireHWots 3 (htTree 3 gd.posNat) (gd.htLeafAt 3) rCtr curL curR)) =
      some (wdigs, (auth0Strip 3 (htCanonAuth0 h skSeed 3 (htTree 3 gd.posNat) (gd.htLeafAt 3))).2))
    (ha0P : p.auth0Rem ⟨3, hly⟩ = (auth0Strip 3 (htCanonAuth0 h skSeed 3 (htTree 3 gd.posNat) (gd.htLeafAt 3))).1)
    (hch : evalWithAnswerFn h (htVerifyChainsM 3 0 (gd.htLeafAt 3) (step1Idx 3 wdigs) (htChainOff 3) wdigs p
        (htL 3) 0 (htChainOff 3) []) = (List.range (htL 3)).map fun c => htLeafEnd h skSeed 3 0 (gd.htLeafAt 3) c)
    (hmkP : sliceMerkle p (htMerkleOff 3) 7 = hp.authMid (gd.htLeafAt 3))
    (hq : p.authTopRem = clearTopQuotient (authTopStrip (hp.topSib gd.lf3.val)).1)
    (hagree : hp.topLeft.toNat % 256 = hp.topRight.toNat % 256) :
    evalWithAnswerFn h (verifyHtLayerM gd p (authTopStrip (hp.topSib gd.lf3.val)).2 3 hly curL curR) =
      some ((0, 0), h (wireH 3 0 0 8 hp.topLeft hp.topRight)) := by
  have htree3 : htTree 3 gd.posNat = 0 := (gd_htTree_eq gd).1
  have hlfN : gd.htLeafAt 3 < htN 3 := gd_htLeafAt_lt gd hly
  have hlfPow : gd.htLeafAt 3 < 2 ^ 9 := lt_of_lt_of_le hlfN (by decide)
  have hTL : hp.topLeft = T 8 0 := hT.level 8 0 le_rfl (by decide)
  have hTR : hp.topRight = T 8 1 := hT.level 8 1 le_rfl (by decide)
  rw [htree3] at hdecCarry ha0P
  have ha0M : InMerkle (htCanonAuth0 h skSeed 3 0 (gd.htLeafAt 3)) :=
    htTreeNode_inMerkle h skSeed 3 0 0 (gd.htLeafAt 3 ^^^ 1)
  have hmidEq : ∀ j < 7, (hp.authMid (gd.htLeafAt 3)).getD j 0 =
      T (j + 1) ((gd.htLeafAt 3 / 2 ^ (j + 1)) ^^^ 1) := by
    intro j hj
    have hlt : gd.htLeafAt 3 / 2 ^ (j + 1) < 2 ^ (9 - (j + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 9 - (j + 1) + (j + 1) = 9 by omega]
      exact hlfPow
    have hev : 2 ^ (9 - (j + 1)) % 2 = 0 := by
      rw [show 9 - (j + 1) = (8 - (j + 1)) + 1 by omega, pow_succ]; omega
    simp only [L3Heap.authMid, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some]
    exact hT.level (j + 1) _ (by omega) (nat_xor_one_lt_even hev hlt)
  unfold verifyHtLayerM; dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hrP, htree3, hdecCarry]
  dsimp only
  rw [ha0P, auth0Reconstruct_strip 3 ha0M]
  dsimp only
  rw [evalWithAnswerFn_bind, hch, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
    if_neg (by decide : ¬ (3 < 3))]
  have hlfM : merkleNodeOf (h (wireWotsLeaf 3 0 (gd.htLeafAt 3)
      ((List.range (htL 3)).map fun c => htLeafEnd h skSeed 3 0 (gd.htLeafAt 3) c))) =
      htTreeNode h skSeed 3 0 0 (gd.htLeafAt 3) := by
    unfold htTreeNode; rw [if_pos hlfN]; rfl
  rw [hlfM, evalWithAnswerFn_bind]
  have hA : ∀ j < 8, (htCanonAuth0 h skSeed 3 0 (gd.htLeafAt 3) :: sliceMerkle p (htMerkleOff 3) 7).getD (0 + j) 0 =
      T (0 + j) ((gd.htLeafAt 3 / 2 ^ (0 + j)) ^^^ 1) := by
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.zero_add, pow_zero, Nat.div_one, List.getD_cons_zero, htCanonAuth0]
      exact (hT.leaf _).symm
    | succ j' =>
      simp only [Nat.zero_add, List.getD_cons_succ, hmkP]
      exact hmidEq j' (by omega)
  have hJ : ∀ j < 8, T (0 + j + 1) (gd.htLeafAt 3 / 2 ^ (0 + j + 1)) =
      merkleNodeOf (h (wireH 3 0 (gd.htLeafAt 3 / 2 ^ (0 + j + 1)) (0 + j)
        (T (0 + j) (2 * (gd.htLeafAt 3 / 2 ^ (0 + j + 1))))
        (T (0 + j) (2 * (gd.htLeafAt 3 / 2 ^ (0 + j + 1)) + 1)))) := by
    intro j hj
    apply hT.join (0 + j) _ (by omega)
    rintro ⟨hj5, hi7⟩
    have hlf' : gd.htLeafAt 3 < 416 := hlfN
    rw [show 0 + j + 1 = 6 by omega, show (2 : Nat) ^ 6 = 64 from rfl] at hi7
    omega
  have hcl := eval_htVerifyClimbM_T h 3 0 (gd.htLeafAt 3) T 8 0 _ 0 hA hJ
  simp only [pow_zero, Nat.div_one, Nat.zero_add] at hcl
  rw [hT.leaf] at hcl
  rcases hclRes : evalWithAnswerFn h (htVerifyClimbM 3 0
      (htCanonAuth0 h skSeed 3 0 (gd.htLeafAt 3) :: sliceMerkle p (htMerkleOff 3) 7)
      8 0 (gd.htLeafAt 3) (htTreeNode h skSeed 3 0 0 (gd.htLeafAt 3)) 0) with ⟨x, raw⟩
  rw [hclRes] at hcl
  dsimp only at hcl ⊢
  have hsibEq : hp.topSib gd.lf3.val =
      if gd.htLeafAt 3 / 256 = 0 then hp.topRight else hp.topLeft := rfl
  rw [hq, hsibEq]
  have hLM : InMerkle hp.topLeft := by rw [hTL]; exact hT.merkle 8 0
  have hRM : InMerkle hp.topRight := by rw [hTR]; exact hT.merkle 8 1
  have hlf512 : gd.htLeafAt 3 < 512 := lt_of_lt_of_le hlfN (by decide)
  by_cases hside : gd.htLeafAt 3 / 256 = 0
  · have hx : x = hp.topLeft := by
      rw [hcl, hTL]; congr 1
      all_goals simpa using hside
    rw [if_pos hside, hx, authTopRestore_strip hRM hagree]
    simp only [if_pos hside, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  · have hside1 : gd.htLeafAt 3 / 256 = 1 := by omega
    have hx : x = hp.topRight := by
      rw [hcl, hTR]; congr 1
      all_goals simpa using hside1
    rw [if_neg hside, hx, authTopRestore_strip hLM hagree.symm]
    simp only [if_neg hside, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]

/-- One signing layer on any top heap with ordinary-labelled leaves and honest live paths. At the
top, given the restored quotient and the agreement of the two halves, the verifier's eight joins,
its late restoration and its final join return the raw root of the heap's two halves. -/
theorem eval_signHtLayerM_gen (h : Hash) (skSeed : BitVec 128) (hp : L3Heap) (T : Nat → Nat → Node)
    (hT : TopHeapOK h skSeed hp T) (gd : GoodDigest)
    {ly : Nat} (hly : ly < 4) (curL curR : Node) :
    ∀ res, evalWithAnswerFn h (signHtLayerM skSeed hp gd ly curL curR) = res →
    match res with
    | none => htLayerFailsAt h skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR
    | some (rCtr, a0Rem, s1Nd, restChs, midAuth, nextL, nextR) =>
        ¬ htLayerFailsAt h skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR ∧
        rCtr < htMaxCtr ly ∧
        a0Rem < htAuth0HiRadix ly * 2 ^ 104 ∧
        InStep1 s1Nd ∧
        restChs.length = htL ly - 1 ∧
        (∀ x ∈ restChs, InChain x) ∧
        midAuth.length = (if ly < 3 then htHeight ly - 1 else 7) ∧
        (∀ x ∈ midAuth, InMerkle x) ∧
        (ly < 3 → nextL = htTreeNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 0 ∧
                  nextR = htTreeNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 1) ∧
        (∀ p : ParsedSig,
          p.rHt ⟨ly, hly⟩ = rCtr →
          p.auth0Rem ⟨ly, hly⟩ = a0Rem →
          p.step1 ⟨1 + ly, by unfold N_STEP1; omega⟩ = s1Nd →
          sliceChains p (htChainOff ly) (htL ly - 1) = restChs →
          sliceMerkle p (htMerkleOff ly) (if ly < 3 then htHeight ly - 1 else 7) = midAuth →
          (ly = 3 → p.authTopRem = clearTopQuotient (authTopStrip (hp.topSib gd.lf3.val)).1 ∧
            hp.topLeft.toNat % 256 = hp.topRight.toNat % 256) →
          evalWithAnswerFn h (verifyHtLayerM gd p (authTopStrip (hp.topSib gd.lf3.val)).2 ly hly curL curR) =
            if ly < 3 then some ((nextL, nextR), 0)
            else some ((0, 0), h (wireH 3 0 0 8 hp.topLeft hp.topRight))) := by
  intro res hres; subst hres
  let tree := htTree ly gd.posNat
  let lf := gd.htLeafAt ly
  have hlfN : lf < htN ly := gd_htLeafAt_lt gd hly
  have hlfPow : lf < 2 ^ htHeight ly := lt_of_lt_of_le hlfN (htN_le_pow_height hly)
  have hsibN : lf ^^^ 1 < htN ly := nat_xor_one_lt_even (htN_even ly) hlfN
  have hauth0Step : ∀ (jp : Node → OracleComp HashSpec (Option (Nat × Nat × Node × List Node × List Node × Node × Node))),
      evalWithAnswerFn h (if ly = 3 then (pure (hp.auth0 lf) >>= jp) else
        (htLeafM skSeed ly tree (lf ^^^ 1) none >>= fun x => pure (merkleNodeOf x.1) >>= jp)) =
      evalWithAnswerFn h (jp (htCanonAuth0 h skSeed ly tree lf)) := by
    intro jp
    by_cases h3 : ly = 3
    · subst h3
      rw [if_pos rfl, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      unfold L3Heap.auth0 htCanonAuth0
      have htree3 : tree = 0 := (gd_htTree_eq gd).1
      have hsib512 : lf ^^^ 1 < 2 ^ (9 - 0) := lt_of_lt_of_le hsibN (by decide)
      rw [hT.level 0 _ (by decide) hsib512, hT.leaf, htree3]
    · rw [if_neg h3, evalWithAnswerFn_bind,
        eval_htLeafM_spec h skSeed ly tree (lf ^^^ 1) none (fun _ h => by cases h),
        evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      unfold htCanonAuth0 htTreeNode; rw [if_pos hsibN]
  have ha0M : InMerkle (htCanonAuth0 h skSeed ly tree lf) := htTreeNode_inMerkle h skSeed ly tree 0 (lf ^^^ 1)
  unfold signHtLayerM; dsimp only
  rw [hauth0Step]; rw [evalWithAnswerFn_bind]
  cases hf : evalWithAnswerFn h (searchLoop
      (fun ctr => wireHWots ly tree lf ctr curL curR)
      (decodeHWotsTarget ly (auth0Strip ly (htCanonAuth0 h skSeed ly tree lf)).2)
      (htMaxCtr ly) 0) with
  | none =>
    dsimp only; rw [evalWithAnswerFn_pure]; exact hf
  | some pW =>
    rcases pW with ⟨rCtr, wdigs⟩
    dsimp only
    obtain ⟨_, hrCtrLt, hdecTgt⟩ := evalWithAnswerFn_searchLoop_some h _ _ _ 0 (rCtr, wdigs) hf
    rw [Nat.zero_add] at hrCtrLt
    have hdecCarry : decodeHWotsCarry ly (h (wireHWots ly tree lf rCtr curL curR)) =
        some (wdigs, (auth0Strip ly (htCanonAuth0 h skSeed ly tree lf)).2) :=
      (decodeHWotsTarget_some_iff ly (auth0Strip ly (htCanonAuth0 h skSeed ly tree lf)).2
        (h (wireHWots ly tree lf rCtr curL curR)) wdigs).mp hdecTgt
    have hv : wotsValidX ly wdigs :=
      ((decodeHWotsCarry_some_iff ly _ _ _).mp hdecCarry).1
    have hsp := splitStep1Chain_spec hv h skSeed tree lf
    dsimp only at hsp
    have hverifyChains : ∀ p : ParsedSig,
        p.step1 ⟨1 + ly, by unfold N_STEP1; omega⟩ = (splitStep1Chain ly wdigs ((List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c wdigs)).1 →
        sliceChains p (htChainOff ly) (htL ly - 1) = (splitStep1Chain ly wdigs ((List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c wdigs)).2 →
        evalWithAnswerFn h (htVerifyChainsM ly tree lf (step1Idx ly wdigs) (htChainOff ly) wdigs p (htL ly) 0 (htChainOff ly) []) =
          (List.range (htL ly)).map fun c => htLeafEnd h skSeed ly tree lf c := by
      intro p hs1P hchP
      have hoff : htChainOff ly + (htL ly - 1) ≤ N_CHAINS := by
        have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> decide
      have hs1Eq : p.step1 ⟨1 + ly, by unfold N_STEP1; omega⟩ = htLeafMid h skSeed ly tree lf (step1Idx ly wdigs) wdigs := by
        rw [hs1P]
        have := hsp.2.2.2 (step1Idx ly wdigs) (step1Idx_lt ly wdigs)
        simpa only [↓reduceIte] using this
      have hchEq : ∀ k (hk : k < htL ly - 1), p.chains ⟨htChainOff ly + k, by omega⟩ =
          htLeafMid h skSeed ly tree lf (if k < step1Idx ly wdigs then k else k + 1) wdigs := by
        intro k hk
        have h1 : (sliceChains p (htChainOff ly) (htL ly - 1)).getD k 0 = p.chains ⟨htChainOff ly + k, by omega⟩ := by
          simp only [sliceChains, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hk, Option.map_some, Option.getD_some,
            show htChainOff ly + k < N_CHAINS by omega, ↓reduceDIte]
        rw [← h1, hchP]
        by_cases hlt : k < step1Idx ly wdigs
        · have := hsp.2.2.2 k (by omega)
          rw [if_neg (by omega), if_pos hlt] at this
          rw [if_pos hlt]; exact this
        · have := hsp.2.2.2 (k + 1) (by omega)
          rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel] at this
          rw [if_neg hlt]; exact this
      have hev := eval_htVerifyChainsM h skSeed ly tree lf (htChainOff ly) hly wdigs hv p hoff hs1Eq hchEq
        (htL ly) 0 (htChainOff ly) [] (Nat.zero_add _) (by simp)
      simpa only [List.reverse_nil, List.nil_append, Nat.zero_add] using hev
    by_cases hlt3 : ly < 3
    · rw [if_pos hlt3]
      have hht2 : 2 ≤ htHeight ly := by
        have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> decide
      set hh := htHeight ly
      set half := 2 ^ (hh - 1)
      have hhalf2 : 2 * half = 2 ^ hh := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hca0 : htCanonAuth0 h skSeed ly tree lf = htTreeNode h skSeed ly tree 0 (lf ^^^ 1) := rfl
      rw [evalWithAnswerFn_bind]
      have hsubL := eval_htSubtreeM_spec h skSeed ly tree lf wdigs hv (lf ^^^ 1) (nat_xor_one_self_ne lf).symm hlfN (hh - 1) 0 (Nat.zero_mod _)
      have hsubR := eval_htSubtreeM_spec h skSeed ly tree lf wdigs hv (lf ^^^ 1) (nat_xor_one_self_ne lf).symm hlfN (hh - 1) half (Nat.mod_self _)
      rw [← hca0] at hsubL hsubR
      rw [hsubL]; dsimp only
      rw [evalWithAnswerFn_bind, hsubR]; dsimp only
      rw [evalWithAnswerFn_pure]
      have hdiv0 : 0 / half = 0 := Nat.zero_div _
      have hdiv1 : half / half = 1 := Nat.div_self (by positivity)
      rw [hdiv0, hdiv1]
      have hchList : (if lf < half then
            if 0 ≤ lf ∧ lf < 0 + half then some ((List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c wdigs) else none
          else
            if half ≤ lf ∧ lf < half + half then some ((List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c wdigs) else none).getD [] =
          (List.range (htL ly)).map fun c => htLeafMid h skSeed ly tree lf c wdigs := by
        split_ifs <;> simp at * <;> omega
      have hauthEq : ((if lf < half then
            if 0 ≤ lf ∧ lf < 0 + half then (List.range (hh - 1)).map fun j => htTreeNode h skSeed ly tree j ((lf / 2 ^ j) ^^^ 1) else []
          else
            if half ≤ lf ∧ lf < half + half then (List.range (hh - 1)).map fun j => htTreeNode h skSeed ly tree j ((lf / 2 ^ j) ^^^ 1) else []) ++
            [if lf < half then htTreeNode h skSeed ly tree (hh - 1) 1 else htTreeNode h skSeed ly tree (hh - 1) 0]).drop 1 =
          ((List.range (hh - 2)).map fun j => htTreeNode h skSeed ly tree (j + 1) ((lf / 2 ^ (j + 1)) ^^^ 1)) ++
            [if lf < half then htTreeNode h skSeed ly tree (hh - 1) 1 else htTreeNode h skSeed ly tree (hh - 1) 0] := by
        have hif : (if lf < half then
              if 0 ≤ lf ∧ lf < 0 + half then (List.range (hh - 1)).map fun j => htTreeNode h skSeed ly tree j ((lf / 2 ^ j) ^^^ 1) else []
            else
              if half ≤ lf ∧ lf < half + half then (List.range (hh - 1)).map fun j => htTreeNode h skSeed ly tree j ((lf / 2 ^ j) ^^^ 1) else []) =
            (List.range (hh - 1)).map fun j => htTreeNode h skSeed ly tree j ((lf / 2 ^ j) ^^^ 1) := by
          split_ifs <;> first | rfl | omega
        rw [hif, show hh - 1 = (hh - 2) + 1 by omega, list_range_succ_zero, List.map_cons, List.map_map,
          List.cons_append, List.drop_succ_cons, List.drop_zero]
        rfl
      rw [hchList, hauthEq]
      refine ⟨by rw [htLayerFailsAt, hf]; simp, hrCtrLt, auth0Strip_rem_lt hly ha0M, hsp.1, hsp.2.1, hsp.2.2.1,
        by simp [hlt3]; omega, ?_, fun _ => ⟨rfl, rfl⟩, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
        rcases hx with ⟨j, _, rfl⟩ | rfl
        · exact htTreeNode_inMerkle _ _ _ _ _ _
        · split_ifs <;> exact htTreeNode_inMerkle _ _ _ _ _ _
      · intro p hrP ha0P hs1P hchP hmkP _htop
        simp only [hlt3, ↓reduceIte] at hmkP ⊢
        unfold verifyHtLayerM; dsimp only
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hrP, hdecCarry]
        dsimp only
        rw [ha0P, auth0Reconstruct_strip ly ha0M]
        dsimp only
        rw [evalWithAnswerFn_bind, hverifyChains p hs1P hchP, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
          if_pos hlt3]
        have hlfM : merkleNodeOf (h (wireWotsLeaf ly tree lf ((List.range (htL ly)).map fun c => htLeafEnd h skSeed ly tree lf c))) =
            htTreeNode h skSeed ly tree 0 lf := by
          unfold htTreeNode; rw [if_pos hlfN]; rfl
        rw [hlfM, evalWithAnswerFn_bind]
        have hmkSub : ∀ j < hh - 1,
            (htCanonAuth0 h skSeed ly tree lf :: sliceMerkle p (htMerkleOff ly) (hh - 2)).getD (0 + j) 0 =
              htTreeNode h skSeed ly tree (0 + j) ((lf / 2 ^ (0 + j)) ^^^ 1) := by
          intro j hj
          cases j with
          | zero => simp [htCanonAuth0]
          | succ j' =>
            have hj' : j' < hh - 2 := by omega
            have h1 : (sliceMerkle p (htMerkleOff ly) (hh - 2)).getD j' 0 =
                (sliceMerkle p (htMerkleOff ly) (hh - 1)).getD j' 0 := by
              simp only [sliceMerkle, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range hj', List.getElem?_range (by omega : j' < hh - 1), Option.map_some, Option.getD_some]
            rw [Nat.zero_add, List.getD_cons_succ, h1, hmkP, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp; exact hj'), List.getElem?_map, List.getElem?_range hj']
            rfl
        have hcl := eval_htVerifyClimbM h skSeed ly tree lf (hh - 1) 0 _ 0 hmkSub
        simp only [pow_zero, Nat.div_one, Nat.zero_add] at hcl
        have hcl1 : (evalWithAnswerFn h (htVerifyClimbM ly tree
              (htCanonAuth0 h skSeed ly tree lf :: sliceMerkle p (htMerkleOff ly) (hh - 2)) (hh - 1) 0 lf
              (htTreeNode h skSeed ly tree 0 lf) 0)).1 =
            htTreeNode h skSeed ly tree (hh - 1) (lf / half) := hcl.1
        rcases hclRes : evalWithAnswerFn h (htVerifyClimbM ly tree
            (htCanonAuth0 h skSeed ly tree lf :: sliceMerkle p (htMerkleOff ly) (hh - 2)) (hh - 1) 0 lf
            (htTreeNode h skSeed ly tree 0 lf) 0) with ⟨curH, _⟩
        rw [hclRes] at hcl1; simp only [] at hcl1 ⊢
        rw [evalWithAnswerFn_pure, hcl1]
        have htopLt : htMerkleOff ly + (hh - 2) < N_MERKLE_UNCARRY := by
          have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 := by omega
          rcases hcases with rfl | rfl | rfl <;> decide
        have htopS : (if ht : htMerkleOff ly + (hh - 2) < N_MERKLE_UNCARRY then p.merkle ⟨htMerkleOff ly + (hh - 2), ht⟩ else 0) =
            if lf < half then htTreeNode h skSeed ly tree (hh - 1) 1 else htTreeNode h skSeed ly tree (hh - 1) 0 := by
          rw [dif_pos htopLt]
          have h2 : (sliceMerkle p (htMerkleOff ly) (hh - 1)).getD (hh - 2) 0 =
              p.merkle ⟨htMerkleOff ly + (hh - 2), htopLt⟩ := by
            simp only [sliceMerkle, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range (by omega : hh - 2 < hh - 1), Option.map_some, Option.getD_some,
              htopLt, ↓reduceDIte]
          rw [← h2, hmkP, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp)]
          simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem?_singleton,
            ↓reduceIte, Option.getD_some]
        rw [htopS]
        by_cases hlfH : lf < half
        · have hd0 : lf / half = 0 := Nat.div_eq_of_lt hlfH
          have hd0' : gd.htLeafAt ly / 2 ^ (htHeight ly - 1) = 0 := hd0
          simp [hlfH, hd0, hd0']
        · have hd1 : lf / half = 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          have hd1' : gd.htLeafAt ly / 2 ^ (htHeight ly - 1) = 1 := hd1
          simp [hlfH, hd1, hd1']
    · have hly3 : ly = 3 := by omega
      subst hly3
      have htree3 : tree = 0 := (gd_htTree_eq gd).1
      have hidxOf : ∀ j < 7, (lf / 2 ^ (j + 1)) ^^^ 1 < 2 ^ (9 - (j + 1)) := by
        intro j hj
        have hlt : lf / 2 ^ (j + 1) < 2 ^ (9 - (j + 1)) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 9 - (j + 1) + (j + 1) = 9 by omega]
          exact hlfPow
        have hev : 2 ^ (9 - (j + 1)) % 2 = 0 := by
          rw [show 9 - (j + 1) = (8 - (j + 1)) + 1 by omega, pow_succ]; omega
        exact nat_xor_one_lt_even hev hlt
      rw [htree3] at hsp hverifyChains
      rw [if_neg (by decide : ¬ (3 < 3)), evalWithAnswerFn_bind, eval_htLeafSkipM_eq, evalWithAnswerFn_pure]
      refine ⟨by rw [htLayerFailsAt, hf]; simp, hrCtrLt, auth0Strip_rem_lt (by decide) ha0M,
        hsp.1, hsp.2.1, hsp.2.2.1, by simp [L3Heap.authMid], ?_, fun h => by omega, ?_⟩
      · intro x hx
        simp only [L3Heap.authMid, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨j, hj, rfl⟩
        rw [hT.level (j + 1) _ (by omega) (hidxOf j hj)]
        exact hT.merkle _ _
      · intro p hrP ha0P hs1P hchP hmkP htop
        obtain ⟨hq, hagree⟩ := htop rfl
        simp only [show ¬ (3 < 3) by decide, ↓reduceIte] at hmkP ⊢
        exact eval_verifyHtLayerM_top_gen h skSeed hp T hT gd p hly curL curR rCtr wdigs hrP hdecCarry
          ha0P (hverifyChains p hs1P hchP) hmkP hq hagree

/-- The failure/next-pair projection of one signing layer. It reads the top heap only through
its leaf row, so it holds for every installed spine, winning or not. -/
theorem eval_signHtLayerM_fail_gen (h : Hash) (skSeed : BitVec 128) (hp : L3Heap)
    (hleaf : ∀ i, i < 512 → (hp.level 0).getD i 0 = htTreeNode h skSeed 3 0 0 i)
    (gd : GoodDigest) {ly : Nat} (hly : ly < 4) (curL curR : Node) :
    ∀ res, evalWithAnswerFn h (signHtLayerM skSeed hp gd ly curL curR) = res →
    match res with
    | none => htLayerFailsAt h skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR
    | some (_, _, _, _, _, nextL, nextR) =>
        ¬ htLayerFailsAt h skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR ∧
        (ly < 3 → nextL = htTreeNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 0 ∧
                  nextR = htTreeNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 1) := by
  intro res hres; subst hres
  let tree := htTree ly gd.posNat
  let lf := gd.htLeafAt ly
  have hlfN : lf < htN ly := gd_htLeafAt_lt gd hly
  have hsibN : lf ^^^ 1 < htN ly := nat_xor_one_lt_even (htN_even ly) hlfN
  have hauth0Step : ∀ (jp : Node → OracleComp HashSpec (Option (Nat × Nat × Node × List Node × List Node × Node × Node))),
      evalWithAnswerFn h (if ly = 3 then (pure (hp.auth0 lf) >>= jp) else
        (htLeafM skSeed ly tree (lf ^^^ 1) none >>= fun x => pure (merkleNodeOf x.1) >>= jp)) =
      evalWithAnswerFn h (jp (htCanonAuth0 h skSeed ly tree lf)) := by
    intro jp
    by_cases h3 : ly = 3
    · subst h3
      rw [if_pos rfl, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      unfold L3Heap.auth0 htCanonAuth0
      have htree3 : tree = 0 := (gd_htTree_eq gd).1
      rw [hleaf _ (lt_of_lt_of_le hsibN (by decide)), htree3]
    · rw [if_neg h3, evalWithAnswerFn_bind,
        eval_htLeafM_spec h skSeed ly tree (lf ^^^ 1) none (fun _ h => by cases h),
        evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      unfold htCanonAuth0 htTreeNode; rw [if_pos hsibN]
  unfold signHtLayerM; dsimp only
  rw [hauth0Step]; rw [evalWithAnswerFn_bind]
  cases hf : evalWithAnswerFn h (searchLoop
      (fun ctr => wireHWots ly tree lf ctr curL curR)
      (decodeHWotsTarget ly (auth0Strip ly (htCanonAuth0 h skSeed ly tree lf)).2)
      (htMaxCtr ly) 0) with
  | none =>
    dsimp only; rw [evalWithAnswerFn_pure]; exact hf
  | some pW =>
    rcases pW with ⟨rCtr, wdigs⟩
    dsimp only
    obtain ⟨_, _, hdecTgt⟩ := evalWithAnswerFn_searchLoop_some h _ _ _ 0 (rCtr, wdigs) hf
    have hdecCarry : decodeHWotsCarry ly (h (wireHWots ly tree lf rCtr curL curR)) =
        some (wdigs, (auth0Strip ly (htCanonAuth0 h skSeed ly tree lf)).2) :=
      (decodeHWotsTarget_some_iff ly (auth0Strip ly (htCanonAuth0 h skSeed ly tree lf)).2
        (h (wireHWots ly tree lf rCtr curL curR)) wdigs).mp hdecTgt
    have hv : wotsValidX ly wdigs :=
      ((decodeHWotsCarry_some_iff ly _ _ _).mp hdecCarry).1
    have hnf : ¬ htLayerFailsAt h skSeed ly tree lf curL curR := by
      rw [htLayerFailsAt, hf]; simp
    by_cases hlt3 : ly < 3
    · rw [if_pos hlt3]
      have hht2 : 2 ≤ htHeight ly := by
        have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> decide
      set hh := htHeight ly
      set half := 2 ^ (hh - 1)
      have hca0 : htCanonAuth0 h skSeed ly tree lf = htTreeNode h skSeed ly tree 0 (lf ^^^ 1) := rfl
      rw [evalWithAnswerFn_bind]
      have hsubL := eval_htSubtreeM_spec h skSeed ly tree lf wdigs hv (lf ^^^ 1) (nat_xor_one_self_ne lf).symm hlfN (hh - 1) 0 (Nat.zero_mod _)
      have hsubR := eval_htSubtreeM_spec h skSeed ly tree lf wdigs hv (lf ^^^ 1) (nat_xor_one_self_ne lf).symm hlfN (hh - 1) half (Nat.mod_self _)
      rw [← hca0] at hsubL hsubR
      rw [hsubL]; dsimp only
      rw [evalWithAnswerFn_bind, hsubR]; dsimp only
      rw [evalWithAnswerFn_pure]
      have hdiv0 : 0 / half = 0 := Nat.zero_div _
      have hdiv1 : half / half = 1 := Nat.div_self (by positivity)
      rw [hdiv0, hdiv1]
      exact ⟨hnf, fun _ => ⟨rfl, rfl⟩⟩
    · rw [if_neg hlt3, evalWithAnswerFn_bind, eval_htLeafSkipM_eq, evalWithAnswerFn_pure]
      exact ⟨hnf, fun h => absurd h hlt3⟩

/-- For the budget files: the no-hit/next-pair projection of one layer on the canonical heap. -/
theorem eval_signHtLayerM_budget (h : Hash) (seed : BitVec 128) (gd : GoodDigest) {ly : Nat}
    (hly : ly < 4) (curL curR : Node)
    (res : Option (Nat × Nat × Node × List Node × List Node × Node × Node))
    (he : evalWithAnswerFn h (signHtLayerM seed (canonL3Heap h seed) gd ly curL curR) = res) :
    match (generalizing := false) res with
    | none => htLayerFailsAt h seed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR
    | some (_, _, _, _, _, nextL, nextR) =>
        ¬ htLayerFailsAt h seed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR ∧
        (ly < 3 → nextL = htTreeNode h seed ly (htTree ly gd.posNat) (htHeight ly - 1) 0 ∧
                  nextR = htTreeNode h seed ly (htTree ly gd.posNat) (htHeight ly - 1) 1) :=
  eval_signHtLayerM_fail_gen h seed (canonL3Heap h seed) (canon_leaf h seed) gd hly curL curR res he

/-- One signing layer on the canonical frozen heap. At the top the verifier's eight joins, its
late restoration of the opposite half from the compact quotient `q₀` and the message residue,
and its final join return the raw root of the frozen halves `htRoot3Raw`. -/
theorem eval_signHtLayerM_spec (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest)
    {ly : Nat} (hly : ly < 4) (curL curR : Node) :
    ∀ res, evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd ly curL curR) = res →
    match res with
    | none => htLayerFailsAt h skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR
    | some (rCtr, a0Rem, s1Nd, restChs, midAuth, nextL, nextR) =>
        ¬ htLayerFailsAt h skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR ∧
        rCtr < htMaxCtr ly ∧
        a0Rem < htAuth0HiRadix ly * 2 ^ 104 ∧
        InStep1 s1Nd ∧
        restChs.length = htL ly - 1 ∧
        (∀ x ∈ restChs, InChain x) ∧
        midAuth.length = (if ly < 3 then htHeight ly - 1 else 7) ∧
        (∀ x ∈ midAuth, InMerkle x) ∧
        (ly < 3 → nextL = htTreeNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 0 ∧
                  nextR = htTreeNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 1) ∧
        (∀ p : ParsedSig,
          p.rHt ⟨ly, hly⟩ = rCtr →
          p.auth0Rem ⟨ly, hly⟩ = a0Rem →
          p.step1 ⟨1 + ly, by unfold N_STEP1; omega⟩ = s1Nd →
          sliceChains p (htChainOff ly) (htL ly - 1) = restChs →
          sliceMerkle p (htMerkleOff ly) (if ly < 3 then htHeight ly - 1 else 7) = midAuth →
          (ly = 3 → p.authTopRem = clearTopQuotient (authTopStrip ((canonL3Heap h skSeed).topSib gd.lf3.val)).1 ∧
            l3SearchResult h skSeed ≠ .exhausted) →
          evalWithAnswerFn h (verifyHtLayerM gd p (authTopStrip ((canonL3Heap h skSeed).topSib gd.lf3.val)).2
              ly hly curL curR) =
            if ly < 3 then some ((nextL, nextR), 0) else some ((0, 0), htRoot3Raw h skSeed)) := by
  intro res hres
  have hg := eval_signHtLayerM_gen h skSeed (canonL3Heap h skSeed) (frozenL3Node h skSeed)
    (canon_topHeapOK h skSeed) gd hly curL curR res hres
  rcases res with _ | ⟨rCtr, a0Rem, s1Nd, restChs, midAuth, nextL, nextR⟩
  · exact hg
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hg
    refine ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, fun p h1 h2 h3 h4 h5 htop => ?_⟩
    rw [g10 p h1 h2 h3 h4 h5 (fun e => ⟨(htop e).1, frozenHalves_agree h skSeed (htop e).2⟩),
      canonL3Heap_topLeft, canonL3Heap_topRight]
    rfl

/-! ### `signAttemptM` Verification & `MemoPR` Failure Soundness -/

private theorem sliceChains_append_eq {a b c d e : List Node} :
    let all := a ++ b ++ c ++ d ++ e
    let p_chains : Fin N_CHAINS → Node := fun i => all.getD i.val 0
    (∀ off len (xs : List Node),
      off + len ≤ N_CHAINS →
      xs.length = len →
      (∀ k < len, all.getD (off + k) 0 = xs.getD k 0) →
      (List.range len).map (fun i => if h : off + i < N_CHAINS then p_chains ⟨off + i, h⟩ else 0) = xs) := by
  intro all p_chains off len xs hle hlen hget
  apply List.ext_getElem (by simp [hlen])
  intro k hk1 hk2
  simp only [List.length_map, List.length_range] at hk1
  simp only [List.getElem_map, List.getElem_range, show off + k < N_CHAINS by omega, ↓reduceDIte, p_chains]
  have hg := hget k hk1
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some] using hg

private theorem getD_append5 {a b c d e : List Node}
    (ha : a.length = 46) (hb : b.length = 21) (hc : c.length = 21) (hd : d.length = 20) (he : e.length = 21) :
    let all := a ++ b ++ c ++ d ++ e
    all.length = N_CHAINS ∧
    (∀ k < 46, all.getD (0 + k) 0 = a.getD k 0) ∧
    (∀ k < 21, all.getD (46 + k) 0 = b.getD k 0) ∧
    (∀ k < 21, all.getD (67 + k) 0 = c.getD k 0) ∧
    (∀ k < 20, all.getD (88 + k) 0 = d.getD k 0) ∧
    (∀ k < 21, all.getD (108 + k) 0 = e.getD k 0) := by
  refine ⟨by simp [ha, hb, hc, hd, he, N_CHAINS], ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [Nat.zero_add, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 67 + k - 46 = 21 + k by omega,
      List.getElem?_append_right (by omega), hb, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 88 + k - 46 = 42 + k by omega,
      List.getElem?_append_right (by omega), hb, show 42 + k - 21 = 21 + k by omega,
      List.getElem?_append_right (by omega), hc, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 108 + k - 46 = 62 + k by omega,
      List.getElem?_append_right (by omega), hb, show 62 + k - 21 = 41 + k by omega,
      List.getElem?_append_right (by omega), hc, show 41 + k - 21 = 20 + k by omega,
      List.getElem?_append_right (by omega), hd, Nat.add_sub_cancel_left]

private theorem getD_append5_mk {a b c d e : List Node}
    (ha : a.length = 4) (hb : b.length = 9) (hc : c.length = 9) (hd : d.length = 8) (he : e.length = 7) :
    let all := a ++ b ++ c ++ d ++ e
    all.length = N_MERKLE_UNCARRY ∧
    (∀ k < 4, all.getD (0 + k) 0 = a.getD k 0) ∧
    (∀ k < 9, all.getD (4 + k) 0 = b.getD k 0) ∧
    (∀ k < 9, all.getD (13 + k) 0 = c.getD k 0) ∧
    (∀ k < 8, all.getD (22 + k) 0 = d.getD k 0) ∧
    (∀ k < 7, all.getD (30 + k) 0 = e.getD k 0) := by
  refine ⟨by simp [ha, hb, hc, hd, he, N_MERKLE_UNCARRY], ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [Nat.zero_add, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 13 + k - 4 = 9 + k by omega,
      List.getElem?_append_right (by omega), hb, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 22 + k - 4 = 18 + k by omega,
      List.getElem?_append_right (by omega), hb, show 18 + k - 9 = 9 + k by omega,
      List.getElem?_append_right (by omega), hc, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro k hk
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), ha, show 30 + k - 4 = 26 + k by omega,
      List.getElem?_append_right (by omega), hb, show 26 + k - 9 = 17 + k by omega,
      List.getElem?_append_right (by omega), hc, show 17 + k - 9 = 8 + k by omega,
      List.getElem?_append_right (by omega), hd, Nat.add_sub_cancel_left]

/-- One signing attempt on any top heap with ordinary leaves and honest live paths. On success,
if the message draw targets this digest and the two halves agree on their low byte, the compact
signature is accepted under the heap's raw root. -/
theorem eval_signAttemptM_gen (h : Hash) (skSeed : BitVec 128) (msg : Message) (r : RVal) (gd : GoodDigest)
    (hp : L3Heap) (T : Nat → Nat → Node) (hT : TopHeapOK h skSeed hp T) :
    ∀ res, evalWithAnswerFn h (signAttemptM skSeed hp r gd) = res →
    match res with
    | Sum.inl failedLayer =>
        (failedLayer = 3 → htLayerFails3 h skSeed gd.lf3.val) ∧
        (failedLayer = 2 → htLayerFails2 h skSeed gd.lf3.val gd.lf2.val)
    | Sum.inr sig =>
        (¬ htLayerFails3 h skSeed gd.lf3.val ∧ ¬ htLayerFails2 h skSeed gd.lf3.val gd.lf2.val) ∧
        (decodeHMsgTarget (fun lf3 => (authTopStrip (hp.topSib lf3)).2) (h (wireHMsg r msg)) = some gd →
          hp.topLeft.toNat % 256 = hp.topRight.toNat % 256 →
          evalWithAnswerFn h (verifyIdeal (pkRootOf (h (wireH 3 0 0 8 hp.topLeft hp.topRight))) msg sig) = true) := by
  intro res hres; subst hres
  obtain ⟨hbgsTop, hbgsS1, hbgsELen, hbgsECh, hbgsMLen, hbgsMMk, hbgsVFn⟩ := eval_bgsSignFtsM_spec h skSeed gd
  unfold signAttemptM; dsimp only
  rw [evalWithAnswerFn_bind]
  generalize evalWithAnswerFn h (bgsSignFtsM skSeed gd) = bgsRes at hbgsTop hbgsS1 hbgsELen hbgsECh hbgsMLen hbgsMMk hbgsVFn ⊢
  rcases bgsRes with ⟨⟨bgsL, bgsR⟩, step1G, bgsEdges, bgsMk⟩
  dsimp only at hbgsTop hbgsS1 hbgsELen hbgsECh hbgsMLen hbgsMMk hbgsVFn ⊢
  rw [evalWithAnswerFn_bind]
  generalize hs0 : evalWithAnswerFn h (signHtLayerM skSeed hp gd 0 bgsL bgsR) = res0
  have hl0 := eval_signHtLayerM_gen h skSeed hp T hT gd (by decide : 0 < 4) bgsL bgsR res0 hs0
  clear hs0
  cases res0 with
  | none =>
    rw [evalWithAnswerFn_pure]; dsimp only; exact ⟨(fun he => by cases he), (fun he => by cases he)⟩
  | some o0 =>
    rcases o0 with ⟨r0, a0, s0, c0, m0, l0, r0n⟩
    dsimp only at hl0
    have hr0Lt := hl0.2.1; have ha0Lt := hl0.2.2.1; have hs0S1 := hl0.2.2.2.1
    have hc0Len := hl0.2.2.2.2.1; have hc0Ch := hl0.2.2.2.2.2.1
    have hm0Len := hl0.2.2.2.2.2.2.1; have hm0Mk := hl0.2.2.2.2.2.2.2.1
    have hv0Fn := hl0.2.2.2.2.2.2.2.2.2
    clear hl0
    rw [evalWithAnswerFn_bind]
    generalize hs1 : evalWithAnswerFn h (signHtLayerM skSeed hp gd 1 l0 r0n) = res1
    have hl1 := eval_signHtLayerM_gen h skSeed hp T hT gd (by decide : 1 < 4) l0 r0n res1 hs1
    clear hs1
    cases res1 with
    | none =>
      rw [evalWithAnswerFn_pure]; dsimp only; exact ⟨(fun he => by cases he), (fun he => by cases he)⟩
    | some o1 =>
      rcases o1 with ⟨r1, a1, s1, c1, m1, l1, r1n⟩
      dsimp only at hl1
      have hr1Lt := hl1.2.1; have ha1Lt := hl1.2.2.1; have hs1S1 := hl1.2.2.2.1
      have hc1Len := hl1.2.2.2.2.1; have hc1Ch := hl1.2.2.2.2.2.1
      have hm1Len := hl1.2.2.2.2.2.2.1; have hm1Mk := hl1.2.2.2.2.2.2.2.1
      have hl1Top := hl1.2.2.2.2.2.2.2.2.1 (by decide)
      have hv1Fn := hl1.2.2.2.2.2.2.2.2.2
      clear hl1
      rw [evalWithAnswerFn_bind]
      generalize hs2 : evalWithAnswerFn h (signHtLayerM skSeed hp gd 2 l1 r1n) = res2
      have hl2 := eval_signHtLayerM_gen h skSeed hp T hT gd (by decide : 2 < 4) l1 r1n res2 hs2
      clear hs2
      cases res2 with
      | none =>
        rw [evalWithAnswerFn_pure]; dsimp only
        refine ⟨(fun he => by cases he), fun _ => ?_⟩
        unfold htLayerFails2
        rw [hl1Top.1, hl1Top.2, (gd_htTree_eq gd).2.1, (gd_htTree_eq gd).2.2] at hl2
        exact hl2
      | some o2 =>
        rcases o2 with ⟨r2, a2, s2, c2, m2, l2, r2n⟩
        dsimp only at hl2
        have hnot2Raw := hl2.1; have hr2Lt := hl2.2.1; have ha2Lt := hl2.2.2.1; have hs2S1 := hl2.2.2.2.1
        have hc2Len := hl2.2.2.2.2.1; have hc2Ch := hl2.2.2.2.2.2.1
        have hm2Len := hl2.2.2.2.2.2.2.1; have hm2Mk := hl2.2.2.2.2.2.2.2.1
        have hl2Top := hl2.2.2.2.2.2.2.2.2.1 (by decide)
        have hv2Fn := hl2.2.2.2.2.2.2.2.2.2
        clear hl2
        rw [evalWithAnswerFn_bind]
        generalize hs3 : evalWithAnswerFn h (signHtLayerM skSeed hp gd 3 l2 r2n) = res3
        have hl3 := eval_signHtLayerM_gen h skSeed hp T hT gd (by decide : 3 < 4) l2 r2n res3 hs3
        clear hs3
        cases res3 with
        | none =>
          rw [evalWithAnswerFn_pure]; dsimp only
          refine ⟨fun _ => ?_, (fun he => by cases he)⟩
          unfold htLayerFails3
          rw [hl2Top.1, hl2Top.2, (gd_htTree_eq gd).1, (gd_htTree_eq gd).2.1] at hl3
          exact hl3
        | some o3 =>
          rcases o3 with ⟨r3, a3, s3, c3, m3, _, _⟩
          dsimp only at hl3
          have hnot3Raw := hl3.1; have hr3Lt := hl3.2.1; have ha3Lt := hl3.2.2.1; have hs3S1 := hl3.2.2.2.1
          have hc3Len := hl3.2.2.2.2.1; have hc3Ch := hl3.2.2.2.2.2.1
          have hm3Len := hl3.2.2.2.2.2.2.1; have hm3Mk := hl3.2.2.2.2.2.2.2.1
          have hv3Fn := hl3.2.2.2.2.2.2.2.2.2
          clear hl3
          rw [evalWithAnswerFn_pure]; dsimp only
          have hnot3 : ¬ htLayerFails3 h skSeed gd.lf3.val := by
            unfold htLayerFails3
            rw [hl2Top.1, hl2Top.2, (gd_htTree_eq gd).1, (gd_htTree_eq gd).2.1] at hnot3Raw
            exact hnot3Raw
          have hnot2 : ¬ htLayerFails2 h skSeed gd.lf3.val gd.lf2.val := by
            unfold htLayerFails2
            rw [hl1Top.1, hl1Top.2, (gd_htTree_eq gd).2.1, (gd_htTree_eq gd).2.2] at hnot2Raw
            exact hnot2Raw
          refine ⟨⟨hnot3, hnot2⟩, fun hmsg hagree => ?_⟩
          set ps := mkParsedSig r [r0, r1, r2, r3] (authTopStrip (hp.topSib gd.lf3.val)).1
            [a0, a1, a2, a3] [step1G, s0, s1, s2, s3]
            (bgsEdges ++ c0 ++ c1 ++ c2 ++ c3) (bgsMk ++ m0 ++ m1 ++ m2 ++ m3)
          have hLM : InMerkle hp.topLeft := by
            have := hT.merkle 8 0
            rw [← hT.level 8 0 le_rfl (by decide)] at this
            exact this
          have hRM : InMerkle hp.topRight := by
            have := hT.merkle 8 1
            rw [← hT.level 8 1 le_rfl (by decide)] at this
            exact this
          have htopM : InMerkle (hp.topSib gd.lf3.val) := by
            unfold L3Heap.topSib
            split_ifs
            · exact hRM
            · exact hLM
          have hm0L : m0.length = 9 := by simpa [htHeight] using hm0Len
          have hm1L : m1.length = 9 := by simpa [htHeight] using hm1Len
          have hm2L : m2.length = 8 := by simpa [htHeight] using hm2Len
          have hm3L : m3.length = 7 := by simpa [htHeight] using hm3Len
          have hch5 := getD_append5 hbgsELen hc0Len hc1Len hc2Len hc3Len
          have hmk5 := getD_append5_mk hbgsMLen hm0L hm1L hm2L hm3L
          have henc : Encodable ps := by
            refine ⟨?_, authTopStrip_rem_lt htopM, ?_, ?_, ?_, ?_⟩
            · intro l; fin_cases l
              · exact hr0Lt
              · exact hr1Lt
              · exact hr2Lt
              · exact hr3Lt
            · intro l; fin_cases l
              · exact ha0Lt
              · exact ha1Lt
              · exact ha2Lt
              · exact ha3Lt
            · intro i; fin_cases i
              · exact hbgsS1
              · exact hs0S1
              · exact hs1S1
              · exact hs2S1
              · exact hs3S1
            · intro i
              have hmem : (bgsEdges ++ c0 ++ c1 ++ c2 ++ c3).getD i.val 0 ∈ (bgsEdges ++ c0 ++ c1 ++ c2 ++ c3) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hch5.1]; exact i.isLt), Option.getD_some]
                exact List.getElem_mem _
              simp only [List.mem_append] at hmem
              rcases hmem with (((h | h) | h) | h) | h
              · exact hbgsECh _ h
              · exact hc0Ch _ h
              · exact hc1Ch _ h
              · exact hc2Ch _ h
              · exact hc3Ch _ h
            · intro j
              have hmem : (bgsMk ++ m0 ++ m1 ++ m2 ++ m3).getD j.val 0 ∈ (bgsMk ++ m0 ++ m1 ++ m2 ++ m3) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hmk5.1]; exact j.isLt), Option.getD_some]
                exact List.getElem_mem _
              simp only [List.mem_append] at hmem
              rcases hmem with (((h | h) | h) | h) | h
              · exact hbgsMMk _ h
              · exact hm0Mk _ h
              · exact hm1Mk _ h
              · exact hm2Mk _ h
              · exact hm3Mk _ h
          have hsc := sliceChains_append_eq (a := bgsEdges) (b := c0) (c := c1) (d := c2) (e := c3)
          have hsm : ∀ off len (xs : List Node),
              off + len ≤ N_MERKLE_UNCARRY → xs.length = len →
              (∀ k < len, (bgsMk ++ m0 ++ m1 ++ m2 ++ m3).getD (off + k) 0 = xs.getD k 0) →
              sliceMerkle ps off len = xs := by
            intro off len xs hle hlen hget
            apply List.ext_getElem (by simp [sliceMerkle, hlen])
            intro k hk1 hk2
            simp only [sliceMerkle, List.length_map, List.length_range] at hk1
            simp only [sliceMerkle, List.getElem_map, List.getElem_range, show off + k < N_MERKLE_UNCARRY by omega,
              ↓reduceDIte, ps, mkParsedSig]
            have hg := hget k hk1
            simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some] using hg
          have hbgsV := hbgsVFn ps.clearTopByte rfl
            (hsc 0 46 bgsEdges (by decide) hbgsELen hch5.2.1)
            (hsm 0 4 bgsMk (by decide) hbgsMLen hmk5.2.1)
          have hv0 := hv0Fn ps.clearTopByte rfl rfl rfl
            (hsc 46 21 c0 (by decide) hc0Len hch5.2.2.1)
            (hsm 4 9 m0 (by decide) hm0L hmk5.2.2.1) (fun e => absurd e (by decide))
          have hv1 := hv1Fn ps.clearTopByte rfl rfl rfl
            (hsc 67 21 c1 (by decide) hc1Len hch5.2.2.2.1)
            (hsm 13 9 m1 (by decide) hm1L hmk5.2.2.2.1) (fun e => absurd e (by decide))
          have hv2 := hv2Fn ps.clearTopByte rfl rfl rfl
            (hsc 88 20 c2 (by decide) hc2Len hch5.2.2.2.2.1)
            (hsm 22 8 m2 (by decide) hm2L hmk5.2.2.2.2.1) (fun e => absurd e (by decide))
          have hv3 := hv3Fn ps.clearTopByte rfl rfl rfl
            (hsc 108 21 c3 (by decide) hc3Len hch5.2.2.2.2.2)
            (hsm 30 7 m3 (by decide) hm3L hmk5.2.2.2.2.2) (fun _ => ⟨rfl, hagree⟩)
          simp only [show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide,
            show (2 : Nat) < 3 by decide, show ¬ ((3 : Nat) < 3) by decide, ↓reduceIte] at hv0 hv1 hv2 hv3
          have hmsgCarry : decodeHMsgCarry (h (wireHMsg ps.clearTopByte.r msg)) =
              some (gd, (authTopStrip (hp.topSib gd.lf3.val)).2) :=
            (decodeHMsgTarget_some_iff (fun lf3 => (authTopStrip (hp.topSib lf3)).2)
              (h (wireHMsg r msg)) gd).mp hmsg
          unfold verifyIdeal; dsimp only
          rw [decodeCompactSig_encodeCompactSig henc]; dsimp only
          rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hmsgCarry]; dsimp only
          rw [evalWithAnswerFn_bind, hbgsV, ← hbgsTop]; dsimp only
          rw [evalWithAnswerFn_bind, hv0]; dsimp only
          rw [evalWithAnswerFn_bind, hv1]; dsimp only
          rw [evalWithAnswerFn_bind, hv2]; dsimp only
          rw [evalWithAnswerFn_bind, hv3]; dsimp only
          rw [evalWithAnswerFn_pure, beq_self_eq_true]


/-- One signing attempt on the canonical frozen heap. A success is accepted under the frozen raw
root as soon as the message draw targets this digest and the top search succeeded. -/
theorem eval_signAttemptM_spec (h : Hash) (skSeed : BitVec 128) (msg : Message) (r : RVal) (gd : GoodDigest) :
    ∀ res, evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) r gd) = res →
    match res with
    | Sum.inl failedLayer =>
        (failedLayer = 3 → htLayerFails3 h skSeed gd.lf3.val) ∧
        (failedLayer = 2 → htLayerFails2 h skSeed gd.lf3.val gd.lf2.val)
    | Sum.inr sig =>
        (¬ htLayerFails3 h skSeed gd.lf3.val ∧ ¬ htLayerFails2 h skSeed gd.lf3.val gd.lf2.val) ∧
        (decodeHMsgTarget (fun lf3 => (authTopStrip ((canonL3Heap h skSeed).topSib lf3)).2) (h (wireHMsg r msg)) = some gd →
          l3SearchResult h skSeed ≠ .exhausted →
          evalWithAnswerFn h (verifyIdeal (pkRootOf (htRoot3Raw h skSeed)) msg sig) = true) := by
  intro res hres
  have hg := eval_signAttemptM_gen h skSeed msg r gd (canonL3Heap h skSeed) (frozenL3Node h skSeed)
    (canon_topHeapOK h skSeed) res hres
  rcases res with fl | sig
  · exact hg
  · obtain ⟨g1, g2⟩ := hg
    refine ⟨g1, fun hmsg hne => ?_⟩
    have hv := g2 hmsg (frozenHalves_agree h skSeed hne)
    rw [canonL3Heap_topLeft, canonL3Heap_topRight] at hv
    exact hv

private theorem htLeafAt_eq_htLeaf_sc (gd : GoodDigest) {l : Nat} (hl : l < 4) :
    gd.htLeafAt l = htLeaf l gd.posNat := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact (htLeaf_htPosToNat_0 gd.htPos).symm
  · exact (htLeaf_htPosToNat_1 gd.htPos).symm
  · exact (htLeaf_htPosToNat_2 gd.htPos).symm
  · exact (htLeaf_htPosToNat_3 gd.htPos).symm

/-- The four layers of one attempt read the top heap only through its leaf row: an attempt on
any heap with ordinary leaves fails exactly at a layer whose canonical input pair fails, and
succeeds only if no layer fails. -/
theorem signAttemptM_layers_gen (h : Hash) (seed : BitVec 128) (hp : L3Heap)
    (hleaf : ∀ i, i < 512 → (hp.level 0).getD i 0 = htTreeNode h seed 3 0 0 i)
    (r : RVal) (gd : GoodDigest) :
    ∀ res, evalWithAnswerFn h (signAttemptM seed hp r gd) = res →
    match res with
    | .inl fl => fl < D_LAYERS ∧ htLayerFailsAt h seed fl (htTree fl gd.posNat) (htLeaf fl gd.posNat)
        (htCanonCur h seed gd fl).1 (htCanonCur h seed gd fl).2
    | .inr _ => ∀ l, l < D_LAYERS → ¬ htLayerFailsAt h seed l (htTree l gd.posNat) (htLeaf l gd.posNat)
        (htCanonCur h seed gd l).1 (htCanonCur h seed gd l).2 := by
  intro res hres; subst hres
  have hbgsTop := (eval_bgsSignFtsM_spec h seed gd).1
  unfold signAttemptM; dsimp only
  rw [evalWithAnswerFn_bind]
  generalize evalWithAnswerFn h (bgsSignFtsM seed gd) = bgsRes at hbgsTop ⊢
  rcases bgsRes with ⟨⟨bgsL, bgsR⟩, step1G, bgsEdges, bgsMk⟩
  dsimp only at hbgsTop ⊢
  have hc0 : htCanonCur h seed gd 0 = (bgsL, bgsR) := hbgsTop.symm
  rw [evalWithAnswerFn_bind]
  generalize hs0 : evalWithAnswerFn h (signHtLayerM seed hp gd 0 bgsL bgsR) = res0
  have hl0 := eval_signHtLayerM_fail_gen h seed hp hleaf gd (by decide : 0 < 4) bgsL bgsR res0 hs0
  clear hs0
  cases res0 with
  | none =>
    rw [evalWithAnswerFn_pure]; dsimp only
    refine ⟨by decide, ?_⟩
    rw [hc0, ← htLeafAt_eq_htLeaf_sc gd (by decide : 0 < 4)]; exact hl0
  | some o0 =>
    rcases o0 with ⟨r0, a0, s0, c0, m0, l0, r0n⟩
    dsimp only at hl0
    have hn0 := hl0.1
    have hl0e := (hl0.2 (by decide)).1
    have hr0e := (hl0.2 (by decide)).2
    clear hl0
    have hc1 : htCanonCur h seed gd 1 = (l0, r0n) := by rw [hl0e, hr0e]; rfl
    rw [evalWithAnswerFn_bind]
    generalize hs1 : evalWithAnswerFn h (signHtLayerM seed hp gd 1 l0 r0n) = res1
    have hl1 := eval_signHtLayerM_fail_gen h seed hp hleaf gd (by decide : 1 < 4) l0 r0n res1 hs1
    clear hs1
    cases res1 with
    | none =>
      rw [evalWithAnswerFn_pure]; dsimp only
      refine ⟨by decide, ?_⟩
      rw [hc1, ← htLeafAt_eq_htLeaf_sc gd (by decide : 1 < 4)]; exact hl1
    | some o1 =>
      rcases o1 with ⟨r1, a1, s1, c1, m1, l1, r1n⟩
      dsimp only at hl1
      have hn1 := hl1.1
      have hl1e := (hl1.2 (by decide)).1
      have hr1e := (hl1.2 (by decide)).2
      clear hl1
      have hc2 : htCanonCur h seed gd 2 = (l1, r1n) := by rw [hl1e, hr1e]; rfl
      rw [evalWithAnswerFn_bind]
      generalize hs2 : evalWithAnswerFn h (signHtLayerM seed hp gd 2 l1 r1n) = res2
      have hl2 := eval_signHtLayerM_fail_gen h seed hp hleaf gd (by decide : 2 < 4) l1 r1n res2 hs2
      clear hs2
      cases res2 with
      | none =>
        rw [evalWithAnswerFn_pure]; dsimp only
        refine ⟨by decide, ?_⟩
        rw [hc2, ← htLeafAt_eq_htLeaf_sc gd (by decide : 2 < 4)]; exact hl2
      | some o2 =>
        rcases o2 with ⟨r2, a2, s2, c2, m2, l2, r2n⟩
        dsimp only at hl2
        have hn2 := hl2.1
        have hl2e := (hl2.2 (by decide)).1
        have hr2e := (hl2.2 (by decide)).2
        clear hl2
        have hc3 : htCanonCur h seed gd 3 = (l2, r2n) := by rw [hl2e, hr2e]; rfl
        rw [evalWithAnswerFn_bind]
        generalize hs3 : evalWithAnswerFn h (signHtLayerM seed hp gd 3 l2 r2n) = res3
        have hl3 := eval_signHtLayerM_fail_gen h seed hp hleaf gd (by decide : 3 < 4) l2 r2n res3 hs3
        clear hs3
        cases res3 with
        | none =>
          rw [evalWithAnswerFn_pure]; dsimp only
          refine ⟨by decide, ?_⟩
          rw [hc3, ← htLeafAt_eq_htLeaf_sc gd (by decide : 3 < 4)]; exact hl3
        | some o3 =>
          rcases o3 with ⟨r3, a3, s3, c3, m3, l3, r3n⟩
          dsimp only at hl3
          rw [evalWithAnswerFn_pure]; dsimp only
          intro l hl
          have hl4 : l < 4 := hl
          have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          · rw [hc0, ← htLeafAt_eq_htLeaf_sc gd (by decide : 0 < 4)]; exact hn0
          · rw [hc1, ← htLeafAt_eq_htLeaf_sc gd (by decide : 1 < 4)]; exact hn1
          · rw [hc2, ← htLeafAt_eq_htLeaf_sc gd (by decide : 2 < 4)]; exact hn2
          · rw [hc3, ← htLeafAt_eq_htLeaf_sc gd (by decide : 3 < 4)]; exact hl3.1

/-- For the security files: success of an attempt on any installed spine excludes every layer failure. -/
theorem signAttemptM_found_layers (h : Hash) (seed : BitVec 128) (w : L3Spine)
    (r : RVal) (gd : GoodDigest) {sig : CompactSig}
    (he : evalWithAnswerFn h (signAttemptM seed (frozenL3Heap h seed w) r gd) = .inr sig) :
    ∀ l, l < D_LAYERS → ¬ htLayerFailsAt h seed l (htTree l gd.posNat) (htLeaf l gd.posNat)
      (htCanonCur h seed gd l).1 (htCanonCur h seed gd l).2 :=
  signAttemptM_layers_gen h seed (frozenL3Heap h seed w) (frozen_leaf_any h seed w) r gd _ he

/-- For the security files: a rejected attempt on any installed spine names a failing layer. -/
theorem signAttemptM_failed_layer (h : Hash) (seed : BitVec 128) (w : L3Spine)
    (r : RVal) (gd : GoodDigest) {fl : Nat}
    (he : evalWithAnswerFn h (signAttemptM seed (frozenL3Heap h seed w) r gd) = .inl fl) :
    fl < D_LAYERS ∧ htLayerFailsAt h seed fl (htTree fl gd.posNat) (htLeaf fl gd.posNat)
      (htCanonCur h seed gd fl).1 (htCanonCur h seed gd fl).2 :=
  signAttemptM_layers_gen h seed (frozenL3Heap h seed w) (frozen_leaf_any h seed w) r gd _ he

/-! ### `MemoPR` Soundness, `queryTrace` Sublist Domination & `honest_correct` -/

def MemoSound (h : Hash) (skSeed : BitVec 128) (badL3 : List Nat) (badL2 : List (Nat × Nat)) : Prop :=
  (∀ lf3 ∈ badL3, htLayerFails3 h skSeed lf3) ∧
  (∀ p ∈ badL2, htLayerFails2 h skSeed p.1 p.2)

private theorem memoSound_empty (h : Hash) (skSeed : BitVec 128) : MemoSound h skSeed [] [] :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

def queryTrace (h : Hash) : {α : Type} → OracleComp HashSpec α → List Query
  | _, oa => OracleComp.construct (fun _ => []) (fun q _ k => q :: k (h q)) oa

@[simp] theorem queryTrace_pure (h : Hash) {α : Type} (a : α) :
    queryTrace h (pure a : OracleComp HashSpec α) = [] := rfl

theorem queryTrace_hQuery (h : Hash) (q : Query) :
    queryTrace h (hQuery q) = [q] := rfl

theorem queryTrace_bind (h : Hash) {α β : Type} (oa : OracleComp HashSpec α) (ob : α → OracleComp HashSpec β) :
    queryTrace h (oa >>= ob) = queryTrace h oa ++ queryTrace h (ob (evalWithAnswerFn h oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q :: queryTrace h (k (h q) >>= ob) =
      q :: (queryTrace h (k (h q)) ++ queryTrace h (ob (evalWithAnswerFn h (k (h q)))))
    rw [ih (h q)]

theorem compBlocks_eq_sum_queryTrace (h : Hash) {α : Type} (p : OracleComp HashSpec α) :
    compBlocks h p = ((queryTrace h p).map Query.blocks).sum := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q.blocks + compBlocks h (k (h q)) = q.blocks + ((queryTrace h (k (h q))).map Query.blocks).sum
    rw [ih (h q)]

private theorem sublist_sum_le : ∀ {l1 l2 : List Nat}, l1.Sublist l2 → l1.sum ≤ l2.sum
  | _, _, .slnil => le_rfl
  | _, _, .cons _ h => le_trans (sublist_sum_le h) (Nat.le_add_left _ _)
  | _, _, .cons_cons _ h => Nat.add_le_add_left (sublist_sum_le h) _

theorem eval_signTryLoopMemo_eq_plain (h : Hash) (skSeed : BitVec 128) (msg : Message) (r0 : RVal) :
    ∀ fuel trial rejCnt badL3 badL2, MemoSound h skSeed badL3 badL2 →
      evalWithAnswerFn h (signTryLoopMemo skSeed msg (canonL3Heap h skSeed) r0 fuel trial rejCnt badL3 badL2) = none ∨
      evalWithAnswerFn h (signTryLoopMemo skSeed msg (canonL3Heap h skSeed) r0 fuel trial rejCnt badL3 badL2) =
        evalWithAnswerFn h (signTryLoopPlain skSeed msg (canonL3Heap h skSeed) r0 fuel trial) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; exact Or.inr rfl
  | succ fuel ih =>
    intro trial rejCnt badL3 badL2 hm
    rw [signTryLoopMemo, signTryLoopPlain, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
      evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    dsimp only
    cases hd : decodeHMsgTarget (fun lf3 => (authTopStrip ((canonL3Heap h skSeed).topSib lf3)).2)
        (h (wireHMsg (rAt r0 trial) msg)) with
    | none => exact ih (trial + 1) rejCnt badL3 badL2 hm
    | some gd =>
      dsimp only
      by_cases hskip : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
      · rw [if_pos hskip, evalWithAnswerFn_bind]
        cases ha : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
        | inl _ => exact ih (trial + 1) rejCnt badL3 badL2 hm
        | inr sig =>
          have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ ha
          simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hskip
          rcases hskip with h3 | h2
          · exact absurd (hm.1 _ h3) hatt.1.1
          · exact absurd (hm.2 _ h2) hatt.1.2
      · rw [if_neg hskip, evalWithAnswerFn_bind, evalWithAnswerFn_bind]
        cases ha : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
        | inr sig => exact Or.inr rfl
        | inl fl =>
          have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ ha
          dsimp only
          by_cases hcap : rejCnt + 1 > REJ_CAP
          · left; simp [hcap]
          · rw [if_neg hcap]
            have hm' : MemoSound h skSeed
                (if fl = 3 then gd.lf3.val :: badL3 else badL3)
                (if fl = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2) := by
              constructor
              · intro lf3 hmem
                split_ifs at hmem with h3
                · rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact hatt.1 h3
                  · exact hm.1 _ hmem'
                · exact hm.1 _ hmem
              · intro p hmem
                split_ifs at hmem with h2
                · rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact hatt.2 h2
                  · exact hm.2 _ hmem'
                · exact hm.2 _ hmem
            exact ih (trial + 1) (rejCnt + 1) _ _ hm'

theorem queryTrace_signTryLoopMemo_sublist (h : Hash) (skSeed : BitVec 128) (msg : Message) (r0 : RVal) :
    ∀ fuel trial rejCnt badL3 badL2, MemoSound h skSeed badL3 badL2 →
      (queryTrace h (signTryLoopMemo skSeed msg (canonL3Heap h skSeed) r0 fuel trial rejCnt badL3 badL2)).Sublist
        (queryTrace h (signTryLoopPlain skSeed msg (canonL3Heap h skSeed) r0 fuel trial)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; exact List.Sublist.slnil
  | succ fuel ih =>
    intro trial rejCnt badL3 badL2 hm
    rw [signTryLoopMemo, signTryLoopPlain, queryTrace_bind, queryTrace_bind, queryTrace_hQuery,
      evalWithAnswerFn_hQuery]
    simp only [List.singleton_append]
    refine List.Sublist.cons_cons _ ?_
    cases hd : decodeHMsgTarget (fun lf3 => (authTopStrip ((canonL3Heap h skSeed).topSib lf3)).2)
        (h (wireHMsg (rAt r0 trial) msg)) with
    | none => exact ih (trial + 1) rejCnt badL3 badL2 hm
    | some gd =>
      dsimp only
      by_cases hskip : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
      · rw [if_pos hskip, queryTrace_bind]
        cases ha : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
        | inl _ =>
          exact (ih (trial + 1) rejCnt badL3 badL2 hm).trans (List.sublist_append_right _ _)
        | inr sig =>
          have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ ha
          simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hskip
          rcases hskip with h3 | h2
          · exact absurd (hm.1 _ h3) hatt.1.1
          · exact absurd (hm.2 _ h2) hatt.1.2
      · rw [if_neg hskip, queryTrace_bind, queryTrace_bind]
        refine (List.Sublist.refl _).append ?_
        cases ha : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
        | inr sig => exact List.Sublist.refl _
        | inl fl =>
          have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ ha
          dsimp only
          by_cases hcap : rejCnt + 1 > REJ_CAP
          · rw [if_pos hcap, queryTrace_pure]; exact List.nil_sublist _
          · rw [if_neg hcap]
            have hm' : MemoSound h skSeed
                (if fl = 3 then gd.lf3.val :: badL3 else badL3)
                (if fl = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2) := by
              constructor
              · intro lf3 hmem
                split_ifs at hmem with h3
                · rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact hatt.1 h3
                  · exact hm.1 _ hmem'
                · exact hm.1 _ hmem
              · intro p hmem
                split_ifs at hmem with h2
                · rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact hatt.2 h2
                  · exact hm.2 _ hmem'
                · exact hm.2 _ hmem
            exact ih (trial + 1) (rejCnt + 1) _ _ hm'

/-! ### The signing preamble on the canonical heap -/

/-- The preamble's branch: nothing reached on exhaustion, the reached run on success. -/
def onFound {α : Type} (r : PadResult L3Spine) (none' : α) (some' : α) : α :=
  match r with
  | .exhausted => none'
  | .found _ => some'

theorem onFound_exhausted {α : Type} (a b : α) : onFound .exhausted a b = a := rfl
theorem onFound_found {α : Type} (w : L3Spine) (a b : α) : onFound (.found w) a b = b := rfl

/-- Both signers: no signature on exhaustion; otherwise the run on the canonical frozen heap. -/
theorem eval_signingPreamble_canon (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    evalWithAnswerFn h (signingOutput <$> withSigningHeap sk msg run) =
      onFound (l3SearchResult h (skSeedOf sk)) none
        (evalWithAnswerFn h (run (canonL3Heap h (skSeedOf sk)) (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))))) := by
  rw [eval_signingPreamble_search]
  cases hR : l3SearchResult h (skSeedOf sk) with
  | exhausted => rfl
  | found w =>
    rw [onFound_found, canonL3Heap_of_found hR, ordinaryHeapEval_eq]
    rfl

private theorem compBlocks_signingFinish_found (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) (hp : L3Heap) (u : L3RootOutput false) :
    compBlocks h (signingFinish sk msg run (.found (hp, u))) =
      1 + compBlocks h (run hp (rOfAns (h (wirePrfMsg (skPrfOf sk) msg)))) := by
  show compBlocks h (hQuery (wirePrfMsg (skPrfOf sk) msg) >>= fun prfR =>
      run hp (rOfAns prfR) >>= fun result => pure (PadResult.found result)) = _
  rw [compBlocks_bind, compBlocks_hQuery, blocks_wirePrfMsg, evalWithAnswerFn_hQuery, compBlocks_bind,
    compBlocks_pure, Nat.add_zero]

private theorem compBlocks_signingFinish_exhausted (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    compBlocks h (signingFinish sk msg run .exhausted) = 0 := rfl

private theorem compBlocks_preamble_canon (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    compBlocks h (signingOutput <$> withSigningHeap sk msg run) =
      compBlocks h (buildL3HeapM (skSeedOf sk) false) +
        onFound (l3SearchResult h (skSeedOf sk)) 0
          (1 + compBlocks h (run (canonL3Heap h (skSeedOf sk)) (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))))) := by
  rw [map_eq_bind_pure_comp, compBlocks_bind, Function.comp_apply, compBlocks_pure, Nat.add_zero,
    withSigningHeap_eq, compBlocks_bind, eval_buildL3HeapM]
  cases hR : l3SearchResult h (skSeedOf sk) with
  | exhausted =>
    rw [eval_finishL3_exhausted, compBlocks_signingFinish_exhausted, onFound_exhausted]
  | found w =>
    rw [eval_finishL3_found, compBlocks_signingFinish_found, onFound_found, canonL3Heap_of_found hR,
      ordinaryHeapEval_eq]
    rfl

private theorem compBlocks_signIdealWithFuel_le_plain (h : Hash) (sk : SecretKey) (msg : Message) (fuel : Nat) :
    compBlocks h (signIdealWithFuel fuel sk msg) ≤ compBlocks h (signIdealPlainWithFuel fuel sk msg) := by
  unfold signIdealWithFuel signIdealPlainWithFuel
  rw [compBlocks_preamble_canon, compBlocks_preamble_canon]
  apply Nat.add_le_add_left
  cases l3SearchResult h (skSeedOf sk) with
  | exhausted => rw [onFound_exhausted, onFound_exhausted]
  | found w =>
    rw [onFound_found, onFound_found]
    apply Nat.add_le_add_left
    rw [compBlocks_eq_sum_queryTrace, compBlocks_eq_sum_queryTrace]
    exact sublist_sum_le ((queryTrace_signTryLoopMemo_sublist h (skSeedOf sk) msg
      (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0 0 [] []
      (memoSound_empty h (skSeedOf sk))).map Query.blocks)

theorem compBlocks_signIdeal_le_plain (h : Hash) (sk : SecretKey) (msg : Message) :
    compBlocks h (signIdeal sk msg) ≤ compBlocks h (signIdealPlain sk msg) :=
  compBlocks_signIdealWithFuel_le_plain h sk msg M_FTS

private theorem eval_signTryLoopPlain_verify (h : Hash) (skSeed : BitVec 128) (msg : Message) (r0 : RVal)
    (hne : l3SearchResult h skSeed ≠ .exhausted) :
    ∀ fuel trial sig,
      evalWithAnswerFn h (signTryLoopPlain skSeed msg (canonL3Heap h skSeed) r0 fuel trial) = some sig →
      evalWithAnswerFn h (verifyIdeal (pkRootOf (htRoot3Raw h skSeed)) msg sig) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ heq; simp [signTryLoopPlain] at heq
  | succ fuel ih =>
    intro trial sig heq
    rw [signTryLoopPlain, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    dsimp only at heq
    cases hd : decodeHMsgTarget (fun lf3 => (authTopStrip ((canonL3Heap h skSeed).topSib lf3)).2)
        (h (wireHMsg (rAt r0 trial) msg)) with
    | none => rw [hd] at heq; exact ih (trial + 1) sig heq
    | some gd =>
      rw [hd] at heq; dsimp only at heq
      rw [evalWithAnswerFn_bind] at heq
      cases ha : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
      | inl _ => rw [ha] at heq; dsimp only at heq; exact ih (trial + 1) sig heq
      | inr sig' =>
        have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ ha
        rw [ha] at heq; dsimp only at heq; rw [evalWithAnswerFn_pure] at heq
        have hsig : sig' = sig := Option.some.inj heq
        rw [← hsig]
        exact hatt.2 hd hne

private theorem eval_signIdealWithFuel_eq_plain (h : Hash) (sk : SecretKey) (msg : Message) (fuel : Nat) :
    evalWithAnswerFn h (signIdealWithFuel fuel sk msg) = none ∨
    evalWithAnswerFn h (signIdealWithFuel fuel sk msg) = evalWithAnswerFn h (signIdealPlainWithFuel fuel sk msg) := by
  unfold signIdealWithFuel signIdealPlainWithFuel
  rw [eval_signingPreamble_canon, eval_signingPreamble_canon]
  cases l3SearchResult h (skSeedOf sk) with
  | exhausted => exact Or.inl rfl
  | found w =>
    rw [onFound_found, onFound_found]
    exact eval_signTryLoopMemo_eq_plain h (skSeedOf sk) msg
      (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0 0 [] [] (memoSound_empty h (skSeedOf sk))

theorem eval_signIdeal_eq_plain (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (signIdeal sk msg) = none ∨
    evalWithAnswerFn h (signIdeal sk msg) = evalWithAnswerFn h (signIdealPlain sk msg) :=
  eval_signIdealWithFuel_eq_plain h sk msg M_FTS

/-- Exhaustion stops both signers before the salt, for any loop fuel. -/
theorem signIdealWithFuel_exhausted (h : Hash) (sk : SecretKey) (msg : Message) (fuel : Nat)
    (he : l3SearchResult h (skSeedOf sk) = .exhausted) :
    evalWithAnswerFn h (signIdealWithFuel fuel sk msg) = none ∧
      evalWithAnswerFn h (signIdealPlainWithFuel fuel sk msg) = none := by
  unfold signIdealWithFuel signIdealPlainWithFuel
  rw [eval_signingPreamble_canon, eval_signingPreamble_canon, he, onFound_exhausted, onFound_exhausted]
  exact ⟨rfl, rfl⟩

private theorem eval_signIdealPlainWithFuel_verify (h : Hash) (sk : SecretKey) (msg : Message)
    (fuel : Nat) (sig : CompactSig)
    (hpl : evalWithAnswerFn h (signIdealPlainWithFuel fuel sk msg) = some sig) :
    l3SearchResult h (skSeedOf sk) ≠ .exhausted ∧
      evalWithAnswerFn h (verifyIdeal (pkRootOf (htRoot3Raw h (skSeedOf sk))) msg sig) = true := by
  unfold signIdealPlainWithFuel at hpl
  rw [eval_signingPreamble_canon] at hpl
  cases hR : l3SearchResult h (skSeedOf sk) with
  | exhausted =>
    rw [hR, onFound_exhausted] at hpl
    cases hpl
  | found w =>
    rw [hR, onFound_found] at hpl
    have hne : l3SearchResult h (skSeedOf sk) ≠ .exhausted := by
      rw [hR]; intro hc; cases hc
    exact ⟨(fun hc => by cases hc), eval_signTryLoopPlain_verify h (skSeedOf sk) msg _ hne fuel 0 sig hpl⟩

/-- Honest correctness of the pilot: a signature returned by the signer is accepted under the key
returned by keygen, which then exists (both machines chose the same winner). -/
theorem honest_correct (h : Hash) (sk : SecretKey) (msg : Message) (sig : CompactSig)
    (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    ∃ pk : PublicKey, evalWithAnswerFn h (keygenIdeal sk) = some pk ∧
      evalWithAnswerFn h (verifyIdeal pk msg sig) = true := by
  have hpl : evalWithAnswerFn h (signIdealPlain sk msg) = some sig := by
    rcases eval_signIdeal_eq_plain h sk msg with h0 | he
    · rw [h0] at hs; cases hs
    · exact he.symm.trans hs
  obtain ⟨hne, hv⟩ := eval_signIdealPlainWithFuel_verify h sk msg M_FTS sig hpl
  refine ⟨pkRootOf (htRoot3Raw h (skSeedOf sk)), ?_, hv⟩
  rw [eval_keygenIdeal]
  cases hR : l3SearchResult h (skSeedOf sk) with
  | exhausted => exact absurd hR hne
  | found w => rfl

/-- The same, when the experiment already names the key keygen returned. -/
theorem honest_correct_of_keygen (h : Hash) (sk : SecretKey) (msg : Message) (pk : PublicKey)
    (sig : CompactSig) (hk : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    evalWithAnswerFn h (verifyIdeal pk msg sig) = true := by
  obtain ⟨pk', hk', hv⟩ := honest_correct h sk msg sig hs
  rw [hk] at hk'
  cases hk'
  exact hv


/-! ### The ordinary build's trace at the two spine joins (security and budget lanes)

Every query of the ordinary build that is a top-tree join is the join of the two ordinary
children at its own address; leaf queries are never top-tree joins. -/

/-- The security files' name for the fixed-oracle query list: the same function as `queryTrace`. -/
abbrev fixedQueries {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query := queryTrace h p

private theorem trace_bind_P (h : Hash) (P : Query → Prop) {α β : Type} (oa : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) (h1 : ∀ q ∈ queryTrace h oa, P q)
    (h2 : ∀ a, ∀ q ∈ queryTrace h (k a), P q) : ∀ q ∈ queryTrace h (oa >>= k), P q := by
  rw [queryTrace_bind]
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact h1 q hq
  · exact h2 _ q hq

private theorem trace_pure_P (h : Hash) (P : Query → Prop) {α : Type} (a : α) :
    ∀ q ∈ queryTrace h (pure a : OracleComp HashSpec α), P q := by
  intro q hq; rw [queryTrace_pure] at hq; cases hq

private theorem trace_query_P (h : Hash) (P : Query → Prop) (q0 : Query) (hq0 : P q0) :
    ∀ q ∈ queryTrace h (hQuery q0), P q := by
  intro q hq; rw [queryTrace_hQuery, List.mem_singleton] at hq; rw [hq]; exact hq0

/-- Not a join of the top tree (layer 3, tree 0) at any address. -/
private def NotTopJoin (q : Query) : Prop := ∀ i k (a b : Node), q ≠ wireH 3 0 i k a b

private theorem packHdr0_mod (t k l i j s m : Nat) :
    packHdr0 t k l i j s m =
      packHdr0 (t % 256) (k % 16) (l % 16) (i % 4096) (j % 32) (s % 128) (m % 2 ^ 24) := by
  simp only [packHdr0, Nat.mod_mod]

private theorem packHdr0_kind {t1 k1 l1 i1 j1 s1 m1 t2 k2 l2 i2 j2 s2 m2 : Nat}
    (he : packHdr0 t1 k1 l1 i1 j1 s1 m1 = packHdr0 t2 k2 l2 i2 j2 s2 m2) : k1 % 16 = k2 % 16 := by
  rw [packHdr0_mod t1, packHdr0_mod t2] at he
  exact (packHdr0_fields (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) he).2.1

private theorem notTop_wireF (l tr lf ch st : Nat) (nd : Node) : NotTopJoin (wireF l tr lf ch st nd) := by
  intro i k a b he
  have hw : packHdr0 TAG_CIRCUIT KIND_F_HT l lf ch st (hiMaskOf [nd]) =
      packHdr0 TAG_CIRCUIT KIND_H_HT 3 i k 0 (hiMaskOf [a, b]) := by
    have := congrArg (fun q : Query => unpackWord q.2 0) he
    simpa only [wireF, wireH, wireCircuit, query_word 1 (by decide) _ (by decide : 0 < 8 * 1),
      ite_true] using this
  exact absurd (packHdr0_kind hw) (by decide)

private theorem notTop_wireWotsLeaf (l tr lf : Nat) (es : List Node) : NotTopJoin (wireWotsLeaf l tr lf es) := by
  intro i k a b he
  have := congrArg Query.blocks he
  rw [blocks_wireWotsLeaf, blocks_wireH] at this
  exact absurd this (by decide)

private theorem notTop_wirePrfHt (l tr lf p : Nat) (sk : BitVec 128) : NotTopJoin (wirePrfHt l tr lf p sk) := by
  intro i k a b he
  have := congrArg queryTag he
  rw [wirePrfHt, queryTag_wirePrf, wireH, queryTag_wireCircuit] at this
  exact absurd this (by decide)

private theorem trace_htChainM (h : Hash) (layer tree lf ch : Nat) :
    ∀ steps start nd, ∀ q ∈ queryTrace h (htChainM layer tree lf ch start steps nd), NotTopJoin q := by
  intro steps
  induction steps with
  | zero => intro start nd; exact trace_pure_P h _ nd
  | succ steps ih =>
    intro start nd
    rw [htChainM]
    exact trace_bind_P h _ _ _ (trace_query_P h _ _ (notTop_wireF _ _ _ _ _ _)) (fun _ => ih _ _)

private theorem trace_htLeafOneChainM (h : Hash) (layer tree lf ch : Nat) (sd : Node) :
    ∀ q ∈ queryTrace h (htLeafOneChainM layer tree lf ch none sd), NotTopJoin q := by
  unfold htLeafOneChainM
  exact trace_bind_P h _ _ _ (trace_htChainM h _ _ _ _ _ _ _) (fun _ => trace_pure_P h _ _)

private theorem trace_htLeafPairsM (h : Hash) (skSeed : BitVec 128) (layer tree lf nPairs : Nat) :
    ∀ rem endsAcc midsAcc,
      ∀ q ∈ queryTrace h (htLeafPairsM skSeed layer tree lf nPairs none rem endsAcc midsAcc), NotTopJoin q := by
  intro rem
  induction rem with
  | zero => intro e m; exact trace_pure_P h _ _
  | succ rem ih =>
    intro endsAcc midsAcc
    rw [htLeafPairsM]
    refine trace_bind_P h _ _ _ (trace_query_P h _ _ (notTop_wirePrfHt _ _ _ _ _)) (fun prf => ?_)
    try dsimp only
    -- The do-block's two optional chains are nested `if`s with their continuations inside.
    repeat' first
      | exact ih _ _
      | exact trace_pure_P h _ _
      | exact trace_htLeafOneChainM h _ _ _ _ _
      | refine trace_bind_P h _ _ _ ?_ (fun _ => ?_)
      | (split <;> (try dsimp only))

private theorem trace_htLeafM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) :
    ∀ q ∈ queryTrace h (htLeafM skSeed layer tree lf none), NotTopJoin q := by
  unfold htLeafM
  refine trace_bind_P h _ _ _ (trace_htLeafPairsM h _ _ _ _ _ _ _ _) (fun x => ?_)
  obtain ⟨ends, mids⟩ := x
  exact trace_bind_P h _ _ _ (trace_query_P h _ _ (notTop_wireWotsLeaf _ _ _ _)) (fun _ => trace_pure_P h _ _)

private theorem trace_htPadLeafM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) :
    ∀ q ∈ queryTrace h (htPadLeafM skSeed layer tree lf), NotTopJoin q := by
  unfold htPadLeafM
  exact trace_bind_P h _ _ _ (trace_query_P h _ _ (notTop_wirePrfHt _ _ _ _ _))
    (fun _ => trace_query_P h _ _ (notTop_wireWotsLeaf _ _ _ _))

private theorem trace_buildL3LeavesM (h : Hash) (skSeed : BitVec 128) :
    ∀ rem acc, ∀ q ∈ queryTrace h (buildL3LeavesM skSeed rem acc), NotTopJoin q := by
  intro rem
  induction rem with
  | zero => intro acc; exact trace_pure_P h _ _
  | succ rem ih =>
    intro acc
    rw [buildL3LeavesM]
    dsimp only
    split_ifs
    · refine trace_bind_P h _ _ _ (trace_htLeafM h _ _ _ _) (fun x => ?_)
      first
        | exact ih _
        | exact trace_bind_P h _ _ _ (trace_pure_P h _ _) (fun _ => ih _)
    · exact trace_bind_P h _ _ _ (trace_htPadLeafM h _ _ _ _) (fun _ => ih _)

private theorem trace_htMerklePairL3M (h : Hash) (ht : Nat) :
    ∀ (xs : List Node) (idx : Nat) (acc : List Node),
      ∀ q ∈ queryTrace h (htMerklePairL3M ht idx xs acc),
        ∃ j, j < xs.length / 2 ∧ q = wireH 3 0 (idx + j) ht (xs.getD (2 * j) 0) (xs.getD (2 * j + 1) 0) := by
  intro xs
  induction xs using List.twoStepInduction with
  | nil => intro idx acc; exact trace_pure_P h _ _
  | singleton x => intro idx acc; exact trace_pure_P h _ _
  | cons_cons l r rest ih =>
    intro idx acc
    rw [htMerklePairL3M]
    refine trace_bind_P h _ _ _ ?_ (fun ans => ?_)
    · exact trace_query_P h _ _ ⟨0, by simp only [List.length_cons]; omega, rfl⟩
    · intro q hq
      obtain ⟨j, hj, hq⟩ := ih (idx + 1) _ q hq
      refine ⟨j + 1, by simp only [List.length_cons]; omega, ?_⟩
      rw [hq, show idx + 1 + j = idx + (j + 1) by omega, show 2 * (j + 1) = 2 * j + 2 by omega,
        show 2 * j + 2 + 1 = (2 * j + 1) + 2 by omega, getD_cons_cons_sc, getD_cons_cons_sc]

private theorem eval_merge_level (h : Hash) (skSeed : BitVec 128) {k : Nat} (hk : k < 8) :
    evalWithAnswerFn h (htMerklePairL3M k 0 (l3LevelList h skSeed k) []) = l3LevelList h skSeed (k + 1) := by
  rw [eval_htMerklePairL3M]
  have hlen : (l3LevelList h skSeed k).length / 2 = 2 ^ (9 - (k + 1)) := by
    simp only [l3LevelList, List.length_map, List.length_range]
    rw [show 9 - k = (9 - (k + 1)) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  simp only [List.reverse_nil, List.nil_append, hlen]
  unfold l3LevelList
  apply List.map_congr_left; intro j hj
  have hjLt := List.mem_range.mp hj
  have h2j0 : 2 * j < 2 ^ (9 - k) := by
    rw [show 9 - k = (9 - (k + 1)) + 1 by omega, pow_succ]; omega
  have h2j1 : 2 * j + 1 < 2 ^ (9 - k) := by
    rw [show 9 - k = (9 - (k + 1)) + 1 by omega, pow_succ]; omega
  rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_map, List.getElem?_range h2j0, List.getElem?_range h2j1]
  rfl

private theorem l3LevelList_getD (h : Hash) (skSeed : BitVec 128) {k i : Nat} (hi : i < 2 ^ (9 - k)) :
    (l3LevelList h skSeed k).getD i 0 = htTreeNode h skSeed 3 0 k i := by
  simp only [l3LevelList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

/-- Every join query of the ordinary levels is the honest join of the ordinary children. -/
private theorem trace_buildL3LevelsM (h : Hash) (skSeed : BitVec 128) :
    ∀ rem k acc, k + rem = 8 →
      ∀ q ∈ queryTrace h (buildL3LevelsM rem k (l3LevelList h skSeed k) acc),
        ∃ k' i, k' < 8 ∧ i < 2 ^ (8 - k') ∧
          q = wireH 3 0 i k' (htTreeNode h skSeed 3 0 k' (2 * i)) (htTreeNode h skSeed 3 0 k' (2 * i + 1)) := by
  intro rem
  induction rem with
  | zero => intro k acc _; exact trace_pure_P h _ _
  | succ rem ih =>
    intro k acc hk
    rw [buildL3LevelsM, queryTrace_bind, eval_merge_level h skSeed (by omega : k < 8)]
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, hj, hq⟩ := trace_htMerklePairL3M h k (l3LevelList h skSeed k) 0 [] q hq
      have hlen : (l3LevelList h skSeed k).length / 2 = 2 ^ (8 - k) := by
        simp only [l3LevelList, List.length_map, List.length_range]
        rw [show 9 - k = (8 - k) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      rw [hlen] at hj
      have h2j0 : 2 * j < 2 ^ (9 - k) := by
        rw [show 9 - k = (8 - k) + 1 by omega, pow_succ]; omega
      have h2j1 : 2 * j + 1 < 2 ^ (9 - k) := by
        rw [show 9 - k = (8 - k) + 1 by omega, pow_succ]; omega
      refine ⟨k, j, by omega, hj, ?_⟩
      rw [hq, Nat.zero_add, l3LevelList_getD h skSeed h2j0, l3LevelList_getD h skSeed h2j1]
    · exact ih (k + 1) _ (by omega) q hq

private theorem eval_leaves_level0 (h : Hash) (skSeed : BitVec 128) :
    evalWithAnswerFn h (buildL3LeavesM skSeed 512 []) = l3LevelList h skSeed 0 := by
  rw [eval_buildL3LeavesM h skSeed 512 [] le_rfl]
  unfold l3LevelList
  rw [show (2 ^ (9 - 0) : Nat) = 512 by decide]
  simp only [List.reverse_nil, List.nil_append, Nat.sub_self, Nat.zero_add]

private theorem trace_ordinary (h : Hash) (seed : BitVec 128) :
    ∀ q ∈ queryTrace h (ordinaryL3BuildM seed), NotTopJoin q ∨
      ∃ k' i, k' < 8 ∧ i < 2 ^ (8 - k') ∧
        q = wireH 3 0 i k' (htTreeNode h seed 3 0 k' (2 * i)) (htTreeNode h seed 3 0 k' (2 * i + 1)) := by
  unfold ordinaryL3BuildM
  rw [queryTrace_bind, queryTrace_bind, queryTrace_pure, List.append_nil, eval_leaves_level0]
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact Or.inl (trace_buildL3LeavesM h seed 512 [] q hq)
  · exact Or.inr (trace_buildL3LevelsM h seed 8 0 _ rfl q hq)

private theorem wireH_top_inj {i1 k1 i2 k2 : Nat} {a1 b1 a2 b2 : Node} (hi1 : i1 < 4096) (hi2 : i2 < 4096)
    (hk1 : k1 < 32) (hk2 : k2 < 32) (he : wireH 3 0 i1 k1 a1 b1 = wireH 3 0 i2 k2 a2 b2) :
    i1 = i2 ∧ k1 = k2 ∧ a1 = a2 ∧ b1 = b2 := by
  unfold wireH at he
  have hK : KIND_H_HT < 16 := by decide
  have hL : (3 : Nat) < 16 := by decide
  have hT0 : (0 : Nat) < 2 ^ 64 := by norm_num
  have hS : (0 : Nat) < 128 := by decide
  have hN : ([a1, b1] : List Node).length ≤ 24 := by simp
  have hB : 2 + 2 * ([a1, b1] : List Node).length ≤ 8 * 1 := by simp
  obtain ⟨-, -, -, -, hi, hk, -, hns⟩ :=
    wireCircuit_inj (ns1 := [a1, b1]) (ns2 := [a2, b2]) hK hK hL hL hT0 hT0 hi1 hi2 hk1 hk2 hS hS
      (by simp) hN hB he
  have h1 := List.cons.inj hns
  exact ⟨hi, hk, h1.1, (List.cons.inj h1.2).1⟩

private theorem pow_sub_lt_4096 {k i : Nat} (hi : i < 2 ^ (8 - k)) : i < 4096 :=
  lt_of_lt_of_le hi (le_trans (Nat.pow_le_pow_right (by decide) (by omega : 8 - k ≤ 8)) (by decide))

/-- For the budget files: in the ordinary build's trace, a join at the spine's two addresses has the
ordinary right child. These are the two ordinary rows, not a statement about the search. -/
theorem ordinaryL3_trace_sites (h : Hash) (seed : BitVec 128) :
    let hp := evalWithAnswerFn h (ordinaryL3BuildM seed)
    let tr := queryTrace h (ordinaryL3BuildM seed)
    (∀ x, wireH 3 0 3 6 ((hp.level 6).getD 6 0) x ∈ tr → x = (hp.level 6).getD 7 0) ∧
    (∀ x, wireH 3 0 1 7 ((hp.level 7).getD 2 0) x ∈ tr → x = (hp.level 7).getD 3 0) := by
  dsimp only
  rw [eval_ordinaryL3BuildM_heap,
    ordinaryL3Heap_level_getD h seed (k := 6) (idx := 6) (by decide) (by decide),
    ordinaryL3Heap_level_getD h seed (k := 6) (idx := 7) (by decide) (by decide),
    ordinaryL3Heap_level_getD h seed (k := 7) (idx := 2) (by decide) (by decide),
    ordinaryL3Heap_level_getD h seed (k := 7) (idx := 3) (by decide) (by decide)]
  constructor
  · intro x hx
    rcases trace_ordinary h seed _ hx with hn | ⟨k', i, hk', hi, he⟩
    · exact (hn 3 6 _ x rfl).elim
    · obtain ⟨hi3, hk6, -, hb⟩ := wireH_top_inj (by decide) (pow_sub_lt_4096 hi) (by decide) (by omega) he
      subst hi3; subst hk6
      exact hb
  · intro x hx
    rcases trace_ordinary h seed _ hx with hn | ⟨k', i, hk', hi, he⟩
    · exact (hn 1 7 _ x rfl).elim
    · obtain ⟨hi1, hk7, -, hb⟩ := wireH_top_inj (by decide) (pow_sub_lt_4096 hi) (by decide) (by omega) he
      subst hi1; subst hk7
      exact hb

/-- For the security files: the same two footprint facts, stated with `fixedQueries`. -/
theorem ordinaryL3_spine_queries (h : Hash) (seed : BitVec 128) :
    let hp := evalWithAnswerFn h (ordinaryL3BuildM seed)
    let qs := fixedQueries h (ordinaryL3BuildM seed)
    (∀ d, wireH 3 0 3 6 ((hp.level 6).getD 6 0) d ∈ qs → d = (hp.level 6).getD 7 0) ∧
    (∀ p, wireH 3 0 1 7 ((hp.level 7).getD 2 0) p ∈ qs → p = (hp.level 7).getD 3 0) :=
  ordinaryL3_trace_sites h seed

end ShrincsGolfCandidate.M167_2832.Scheme
