import ShrincsGolfCandidate.M167_2832.SchemeCorrectBgs
import Mathlib.Tactic.IrreducibleDef

/-! Ordinary tree semantics, stopped search observations, and the frozen authentication path.
The zero candidate reads the ordinary spine; its query list is empty. -/

namespace ShrincsGolfCandidate.M167_2832.Scheme

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode

/-! ### Small Helpers -/

theorem nat_xor_one_self_ne (n : Nat) : n ^^^ 1 ≠ n := by
  intro h
  have hb := congrArg (fun x => x.testBit 0) h
  simp only [Nat.testBit_xor, Nat.testBit_one_zero] at hb
  cases n.testBit 0 <;> simp at hb

theorem nat_xor_one_eq (n : Nat) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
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

theorem nat_xor_one_lt_even {n m : Nat} (heven : m % 2 = 0) (hn : n < m) : n ^^^ 1 < m := by
  rw [nat_xor_one_eq]; split_ifs <;> omega

theorem filterMap_eq_map_of_some {α β : Type} (l : List α) (f : α → Option β) (g : α → β)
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

theorem eval_htChainM (h : Hash) (layer tree lf ch : Nat) :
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

theorem htChainVal_add (h : Hash) (layer tree lf ch : Nat) :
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

theorem htChainVal_inChain (h : Hash) (layer tree lf ch : Nat) :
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

theorem htChainVal_inStep1 (h : Hash) (layer tree lf ch : Nat) :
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

theorem htTreeNode_inMerkle (h : Hash) (skSeed : BitVec 128) (layer tree : Nat) :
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


abbrev fixedQueries {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query := queryTrace h p

theorem fixedQueries_pure (h : Hash) {α : Type} (x : α) :
    fixedQueries h (pure x : OracleComp HashSpec α) = [] := queryTrace_pure h x

theorem fixedQueries_hQuery (h : Hash) (q : Query) :
    fixedQueries h (hQuery q) = [q] := queryTrace_hQuery h q

theorem fixedQueries_bind (h : Hash) {α β : Type} (p : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    fixedQueries h (p >>= f) = fixedQueries h p ++ fixedQueries h (f (evalWithAnswerFn h p)) :=
  queryTrace_bind h p f

/-- Explicit one-step equations. Never unfold the recursive search at the production cap. -/
theorem padNonzeroM_zero_eq (l u : Nat) (i : PadInputs l) (s : Nat) :
    padNonzeroM l u i 0 s = pure .exhausted := rfl

theorem padNonzeroM_succ_eq (l u : Nat) (i : PadInputs l) (n s : Nat) :
    padNonzeroM l u i (n+1) s = (do
      let p ← padPrefixM l u i s (padJoins l) le_rfl
      if padAgrees l i p then pure (.found ⟨s,p⟩) else padNonzeroM l u i n (s+1)) := rfl

theorem searchPadM_eq (l u : Nat) (i : PadInputs l) :
    searchPadM l u i = if padAgrees l i i.basePath then pure (.found ⟨0,i.basePath⟩)
      else padNonzeroM l u i (PAD_TRIALS-1) 1 := rfl

attribute [local irreducible] searchPadM padNonzeroM htTreeNode buildL3HeapM

def padLabel (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat) :
    (n : Nat) → n ≤ padJoins l → Node
  | 0, _ => i.basePath ⟨0, by omega⟩ ^^^ BitVec.ofNat 129 t
  | n+1, hn =>
    let k := padBase l+n
    merkleNodeOf (h (wireH l u (padIndex l k / 2) k (i.sibling ⟨n,hn⟩)
      (padLabel h l u i t n (by omega))))

def padTrialQuery (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat) (j : Fin (padJoins l)) : Query :=
  let k := padBase l+j.val
  wireH l u (padIndex l k / 2) k (i.sibling j) (padLabel h l u i t j.val (by omega))

def padPrefixQueries (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat) :
    (n : Nat) → n ≤ padJoins l → List Query
  | 0, _ => []
  | n+1, hn => padPrefixQueries h l u i t n (by omega) ++ [padTrialQuery h l u i t ⟨n,hn⟩]

def padPath (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat) :
    Fin (padJoins l + 1) → Node := fun j => padLabel h l u i t j.val (by omega)

def padCandidate (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat) : PadSpine l :=
  ⟨t, if t = 0 then i.basePath else padPath h l u i t⟩

private theorem padCandidate_zero (h : Hash) (l u : Nat) (i : PadInputs l) :
    padCandidate h l u i 0 = ⟨0, i.basePath⟩ := by
  unfold padCandidate
  rw [if_pos (rfl : (0 : Nat) = 0)]

private theorem padCandidate_path_nonzero (h : Hash) (l u : Nat) (i : PadInputs l)
    {t : Nat} (ht : t ≠ 0) : (padCandidate h l u i t).path = padPath h l u i t :=
  if_neg ht

theorem eval_padPrefixM (h : Hash) (l u : Nat) (i : PadInputs l) (t n : Nat) (hn : n ≤ padJoins l) :
    evalWithAnswerFn h (padPrefixM l u i t n hn) =
      fun j => padLabel h l u i t j.val (by omega) := by
  induction n with
  | zero =>
    rw [padPrefixM, evalWithAnswerFn_pure]
    funext j; obtain ⟨j,hj⟩ := j; obtain rfl : j = 0 := by omega
    rfl
  | succ n ih =>
    rw [padPrefixM, evalWithAnswerFn_bind, ih (by omega), evalWithAnswerFn_bind,
      evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    funext j
    split
    · rfl
    · obtain ⟨v,hv⟩ := j
      have he : v = n+1 := by dsimp only at *; omega
      subst v; rfl

private theorem eval_padPrefixM_full (h : Hash) (l u : Nat) (i : PadInputs l) (t : Nat) :
    evalWithAnswerFn h (padPrefixM l u i t (padJoins l) le_rfl) = padPath h l u i t :=
  eval_padPrefixM h l u i t (padJoins l) le_rfl

theorem fixedQueries_padPrefixM (h : Hash) (l u : Nat) (i : PadInputs l) (t n : Nat) (hn : n ≤ padJoins l) :
    fixedQueries h (padPrefixM l u i t n hn) = padPrefixQueries h l u i t n hn := by
  induction n with
  | zero => rw [padPrefixM, fixedQueries_pure, padPrefixQueries]
  | succ n ih =>
    conv_rhs => rw [padPrefixQueries]
    rw [padPrefixM, fixedQueries_bind, ih (by omega), eval_padPrefixM, fixedQueries_bind,
      fixedQueries_hQuery, fixedQueries_pure, List.append_nil]
    all_goals rfl

irreducible_def padSuffix (h : Hash) (l u : Nat) (i : PadInputs l) (n s : Nat) :
    PadResult (PadSpine l) := evalWithAnswerFn h (padNonzeroM l u i n s)

theorem eval_padNonzeroM (h : Hash) (l u : Nat) (i : PadInputs l) (n s : Nat) :
    evalWithAnswerFn h (padNonzeroM l u i n s) = padSuffix h l u i n s :=
  (padSuffix_def ..).symm

theorem padSuffix_zero (h : Hash) (l u : Nat) (i : PadInputs l) (s : Nat) :
    padSuffix h l u i 0 s = .exhausted := by
  rw [padSuffix_def, padNonzeroM_zero_eq, evalWithAnswerFn_pure]

theorem padSuffix_succ (h : Hash) (l u : Nat) (i : PadInputs l) (n s : Nat) :
    padSuffix h l u i (n+1) s =
      if padAgrees l i (padPath h l u i s) then .found ⟨s,padPath h l u i s⟩
      else padSuffix h l u i n (s+1) := by
  rw [padSuffix_def, padNonzeroM_succ_eq, evalWithAnswerFn_bind, eval_padPrefixM_full]
  by_cases ha : padAgrees l i (padPath h l u i s) = true
  · simp only [if_pos ha, evalWithAnswerFn_pure]
  · simp only [if_neg ha, eval_padNonzeroM]

def padPaid {l : Nat} : PadResult (PadSpine l) → Nat
  | .exhausted => PAD_TRIALS-1
  | .found w => w.tweak

def padCommit {α : Type} : PadResult α → Nat
  | .exhausted => 0
  | .found _ => 1

/-- Concatenation, in execution order, of the rows at start,...,start+n-1.
This is a list rather than a set, even for a constant oracle. -/
def padRows (h : Hash) (l u : Nat) (i : PadInputs l) : Nat → Nat → List Query
  | 0, _ => []
  | n+1, start => padPrefixQueries h l u i start (padJoins l) le_rfl ++ padRows h l u i n (start+1)

def suffixPaid {l : Nat} (n s : Nat) : PadResult (PadSpine l) → Nat
  | .exhausted => n
  | .found w => w.tweak + 1 - s

def PadFirst (h : Hash) (l u : Nat) (i : PadInputs l) (s n : Nat) :
    PadResult (PadSpine l) → Prop
  | .exhausted => ∀ j, s ≤ j → j < s+n → padAgrees l i (padCandidate h l u i j).path ≠ true
  | .found w => s ≤ w.tweak ∧ w.tweak < s+n ∧ w = padCandidate h l u i w.tweak ∧
      padAgrees l i w.path = true ∧
      ∀ j, s ≤ j → j < w.tweak → padAgrees l i (padCandidate h l u i j).path ≠ true

private theorem suffix_first (h : Hash) (l u : Nat) (i : PadInputs l) (n s : Nat) (hs : 0 < s) :
    PadFirst h l u i s n (padSuffix h l u i n s) := by
  induction n generalizing s with
  | zero => rw [padSuffix_zero]; intro j hj hj'; omega
  | succ n ih =>
    rw [padSuffix_succ]
    have hc := padCandidate_path_nonzero h l u i (t := s) (by omega)
    split <;> rename_i hit
    · exact ⟨le_rfl, by dsimp only; omega, congrArg (PadSpine.mk s) hc.symm, hit,
        fun j h1 h2 => by dsimp only at h2; omega⟩
    · have tail := ih (s+1) (by omega)
      revert tail
      cases padSuffix h l u i n (s+1) with
      | exhausted =>
        intro tail j lo hi
        rcases eq_or_lt_of_le lo with rfl | hj
        · rwa [hc]
        · exact tail j hj (by omega)
      | found w =>
        rintro ⟨lo,hi,hw,ha,hm⟩
        refine ⟨by omega, by omega, hw, ha, ?_⟩
        intro j hj hj'
        rcases eq_or_lt_of_le hj with rfl | hj
        · rwa [hc]
        · exact hm j hj hj'

private theorem suffix_trace (h : Hash) (l u : Nat) (i : PadInputs l) (n s : Nat) (hs : 0 < s) :
    fixedQueries h (padNonzeroM l u i n s) =
      padRows h l u i (suffixPaid n s (padSuffix h l u i n s)) s := by
  induction n generalizing s with
  | zero => simp only [padNonzeroM_zero_eq, fixedQueries_pure, padSuffix_zero, suffixPaid, padRows]
  | succ n ih =>
    rw [padNonzeroM_succ_eq, fixedQueries_bind, fixedQueries_padPrefixM, eval_padPrefixM_full, padSuffix_succ]
    by_cases hit : padAgrees l i (padPath h l u i s) = true
    · have paid : suffixPaid (n+1) s (.found ⟨s, padPath h l u i s⟩) = 1 := by
        change s + 1 - s = 1
        omega
      simp only [if_pos hit, fixedQueries_pure, paid, padRows]
    · simp only [if_neg hit, ih (s+1) (by omega)]
      have hfirst := suffix_first h l u i n (s+1) (by omega)
      revert hfirst
      cases padSuffix h l u i n (s+1) with
      | exhausted => intro _; rfl
      | found w =>
        intro hf
        have lo : s + 1 ≤ w.tweak := hf.1
        have he : suffixPaid (n+1) s (.found w) = suffixPaid n (s+1) (.found w)+1 := by
          change w.tweak + 1 - s = (w.tweak + 1 - (s + 1)) + 1
          omega
        exact (congrArg (fun count => padRows h l u i count s) he).symm

private theorem suffixPaid_one {l : Nat} (r : PadResult (PadSpine l)) :
    suffixPaid (PAD_TRIALS-1) 1 r = padPaid r := by
  cases r with
  | exhausted => rfl
  | found w => exact Nat.add_sub_cancel _ _

theorem fixedQueries_searchPadM (h : Hash) (l u : Nat) (i : PadInputs l) :
    fixedQueries h (searchPadM l u i) =
      padRows h l u i (padPaid (evalWithAnswerFn h (searchPadM l u i))) 1 := by
  rw [searchPadM_eq]
  split
  · simp only [fixedQueries_pure, evalWithAnswerFn_pure, padPaid, padRows]
  · rw [suffix_trace h l u i _ 1 (by decide), eval_padNonzeroM, suffixPaid_one]

def ordinaryPadInputs (h : Hash) (seed : BitVec 128) (l tree : Nat) : PadInputs l :=
  PadInputs.ofNodes l (htTreeNode h seed l tree)

irreducible_def padOutcome (h : Hash) (seed : BitVec 128) (l tree : Nat) : PadResult (PadSpine l) :=
  let i := ordinaryPadInputs h seed l tree
  if padEnabled l then evalWithAnswerFn h (searchPadM l tree i) else .found ⟨0,i.basePath⟩

theorem eval_searchPadM_ordinary (h : Hash) (seed : BitVec 128) (l u : Nat) (he : padEnabled l = true) :
    evalWithAnswerFn h (searchPadM l u (ordinaryPadInputs h seed l u)) = padOutcome h seed l u := by
  rw [padOutcome_def, if_pos he]

theorem padOutcome_disabled (h : Hash) (seed : BitVec 128) (l u : Nat) (he : padEnabled l = false) :
    padOutcome h seed l u = .found ⟨0,(ordinaryPadInputs h seed l u).basePath⟩ := by
  rw [padOutcome_def, if_neg (by rw [he]; decide)]

private theorem padTrials_pos_sc : 0 < PAD_TRIALS := by
  change 0 < 32768
  omega

private theorem padFirst_prepend_zero_sc (h : Hash) (l u : Nat) (i : PadInputs l)
    (n : Nat) (r : PadResult (PadSpine l)) (miss : padAgrees l i i.basePath ≠ true)
    (tail : PadFirst h l u i 1 n r) : PadFirst h l u i 0 (1+n) r := by
  have zeroMiss : padAgrees l i (padCandidate h l u i 0).path ≠ true := by
    rw [padCandidate_zero]
    exact miss
  cases r with
  | exhausted =>
    intro j _ hj
    cases j with
    | zero => exact zeroMiss
    | succ j => exact tail (j+1) (by omega) (by omega)
  | found w =>
    obtain ⟨_, hi, hw, ha, earlier⟩ := tail
    refine ⟨Nat.zero_le _, by omega, hw, ha, ?_⟩
    intro j _ hj
    cases j with
    | zero => exact zeroMiss
    | succ j => exact earlier (j+1) (by omega) hj

theorem padOutcome_spec (h : Hash) (seed : BitVec 128) (l u : Nat) (he : padEnabled l = true) :
    PadFirst h l u (ordinaryPadInputs h seed l u) 0 PAD_TRIALS (padOutcome h seed l u) := by
  let i := ordinaryPadInputs h seed l u
  rw [← eval_searchPadM_ordinary h seed l u he, searchPadM_eq]
  by_cases hit : padAgrees l i i.basePath = true
  · rw [if_pos hit, evalWithAnswerFn_pure]
    have upper : 0 < 0 + PAD_TRIALS := by rw [Nat.zero_add]; exact padTrials_pos_sc
    exact ⟨le_rfl, upper, (padCandidate_zero h l u i).symm, hit,
      fun _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
  · rw [if_neg hit, eval_padNonzeroM]
    have span : 1 + (PAD_TRIALS-1) = PAD_TRIALS := by have := padTrials_pos_sc; omega
    have tail := suffix_first h l u i (PAD_TRIALS-1) 1 (by decide)
    have allTrials := padFirst_prepend_zero_sc h l u i (PAD_TRIALS-1) _ hit tail
    rw [span] at allTrials
    exact allTrials

/-- Both inverses: the entire winning spine is prescribed, and exhaustion is equivalent to no hit. -/
theorem padOutcome_first (h : Hash) (seed : BitVec 128) (l u : Nat) (he : padEnabled l = true) :
    let i := ordinaryPadInputs h seed l u
    (∀ w, padOutcome h seed l u = .found w ↔ PadFirst h l u i 0 PAD_TRIALS (.found w)) ∧
    (padOutcome h seed l u = .exhausted ↔ PadFirst h l u i 0 PAD_TRIALS .exhausted) := by
  dsimp only
  have hf := padOutcome_spec h seed l u he
  revert hf
  cases padOutcome h seed l u with
  | exhausted =>
    intro hf
    constructor
    · intro w
      constructor
      · intro e; cases e
      · intro hw
        have hit := hw.2.2.2.1
        rw [congrArg PadSpine.path hw.2.2.1] at hit
        exact (hf _ hw.1 hw.2.1 hit).elim
    · exact ⟨fun _ => hf, fun _ => rfl⟩
  | found v =>
    intro hv
    constructor
    · intro w
      constructor
      · rintro ⟨⟩; exact hv
      · intro hw
        have hitv := hv.2.2.2.1
        have hitw := hw.2.2.2.1
        rw [congrArg PadSpine.path hv.2.2.1] at hitv
        rw [congrArg PadSpine.path hw.2.2.1] at hitw
        have eq : v.tweak = w.tweak := by
          rcases lt_trichotomy v.tweak w.tweak with lt | e | gt
          · exact (hw.2.2.2.2 _ hv.1 lt hitv).elim
          · exact e
          · exact (hv.2.2.2.2 _ hw.1 gt hitw).elim
        exact congrArg PadResult.found (hv.2.2.1.trans ((congrArg _ eq).trans hw.2.2.1.symm))
    · constructor
      · intro e; cases e
      · intro hm
        have hit := hv.2.2.2.1
        rw [congrArg PadSpine.path hv.2.2.1] at hit
        exact (hm _ hv.1 hv.2.1 hit).elim

def PadGood (h : Hash) (sk : SecretKey) : Prop :=
  ∀ gd : GoodDigest, ∀ l : Fin D_LAYERS, padEnabled l.val = true →
    ∃ w, padOutcome h (skSeedOf sk) l.val (htTree l.val gd.posNat) = .found w

theorem padOutcome_found {h : Hash} {s : BitVec 128} {l u : Nat} {w : PadSpine l}
    (en : padEnabled l = true) (hw : padOutcome h s l u = .found w) :
    PadFirst h l u (ordinaryPadInputs h s l u) 0 PAD_TRIALS (.found w) :=
  ((padOutcome_first h s l u en).1 w).mp hw

theorem padOutcome_exhausted {h : Hash} {s : BitVec 128} {l u : Nat}
    (en : padEnabled l = true) (hw : padOutcome h s l u = .exhausted) :
    ∀ t < PAD_TRIALS, padAgrees l (ordinaryPadInputs h s l u)
      (padCandidate h l u (ordinaryPadInputs h s l u) t).path ≠ true :=
  fun t ht => ((padOutcome_first h s l u en).2.mp hw) t (Nat.zero_le _) ht

def nodeForResult {l : Nat} (k j : Nat) (ordinary : Node) : PadResult (PadSpine l) → Node
  | .exhausted => ordinary
  | .found w => w.lookup k j ordinary

def frozenNode (h : Hash) (seed : BitVec 128) (l tree k j : Nat) : Node :=
  nodeForResult k j (htTreeNode h seed l tree k j) (padOutcome h seed l tree)

theorem frozenNode_found {h : Hash} {seed : BitVec 128} {l u : Nat} {w : PadSpine l}
    (hw : padOutcome h seed l u = .found w) (k j : Nat) :
    frozenNode h seed l u k j = w.lookup k j (htTreeNode h seed l u k j) := by
  rw [frozenNode, hw, nodeForResult]

theorem frozenNode_exhausted {h : Hash} {seed : BitVec 128} {l u : Nat}
    (he : padOutcome h seed l u = .exhausted) (k j : Nat) :
    frozenNode h seed l u k j = htTreeNode h seed l u k j := by
  rw [frozenNode, he, nodeForResult]

private theorem lookup_base (l : Nat) (N : Nat → Nat → Node) (k j : Nat) :
    (PadSpine.mk 0 (PadInputs.ofNodes l N).basePath).lookup k j (N k j) = N k j := by
  unfold PadSpine.lookup
  split
  · rename_i hk
    change N (padBase l + (k-padBase l)) (padIndex l (padBase l + (k-padBase l))) = N k j
    rw [show padBase l + (k-padBase l) = k by omega, ← hk.2.2]
  · rfl

theorem frozenNode_disabled (h : Hash) (seed : BitVec 128) (l u k j : Nat) (hd : padEnabled l = false) :
    frozenNode h seed l u k j = htTreeNode h seed l u k j := by
  rw [frozenNode_found (padOutcome_disabled h seed l u hd)]
  exact lookup_base _ _ _ _

theorem frozenNode_off (h : Hash) (seed : BitVec 128) (l u k j : Nat)
    (hoff : ¬ (padBase l ≤ k ∧ k-padBase l < padJoins l+1 ∧ j = padIndex l k)) :
    frozenNode h seed l u k j = htTreeNode h seed l u k j := by
  cases hw : padOutcome h seed l u with
  | exhausted => exact frozenNode_exhausted hw k j
  | found w => rw [frozenNode_found hw, PadSpine.lookup, dif_neg hoff]

theorem frozenNode_leaf (h : Hash) (seed : BitVec 128) (l u j : Nat) :
    frozenNode h seed l u 0 j = htTreeNode h seed l u 0 j := by
  apply frozenNode_off
  unfold padBase; split <;> omega

private theorem pad_geometry (l : Nat) :
    padBase l + padJoins l = htHeight l - 1 ∧ 0 < padBase l ∧ 2 ≤ htHeight l := by
  rcases l with _ | _ | _ | _ | l <;> simp [padBase,padJoins,htHeight]

private theorem padIndex_lt_width (l k : Nat) : padIndex l k < 2 ^ (htHeight l - k) := by
  unfold padIndex
  exact Nat.sub_lt (by positivity) (by decide : 0 < 1)

private theorem last_index_step (l k : Nat) (hk : k+1 < htHeight l) :
    padIndex l k = 2 * padIndex l (k+1) + 1 := by
  unfold padIndex
  rw [show htHeight l-k = htHeight l-(k+1)+1 by omega, pow_succ]
  have : 0 < 2^(htHeight l-(k+1)) := by positivity
  omega

private theorem padIndex_half_sc (l : Nat) : padIndex l (htHeight l - 1) = 1 := by
  have hg := pad_geometry l
  have depth : htHeight l - (htHeight l - 1) = 1 := by omega
  calc
    padIndex l (htHeight l - 1) = 2 ^ (1 : Nat) - 1 := by rw [padIndex, depth]
    _ = 1 := by decide

theorem frozenNode_left (h : Hash) (seed : BitVec 128) (l u : Nat) :
    frozenNode h seed l u (htHeight l-1) 0 = htTreeNode h seed l u (htHeight l-1) 0 := by
  apply frozenNode_off
  intro hk
  have hj := hk.2.2.trans (padIndex_half_sc l)
  omega

theorem frozenHalves_agree {h : Hash} {seed : BitVec 128} {l u : Nat} {w : PadSpine l}
    (en : padEnabled l = true) (hw : padOutcome h seed l u = .found w) :
    (frozenNode h seed l u (htHeight l-1) 0).toNat % padMod l =
    (frozenNode h seed l u (htHeight l-1) 1).toNat % padMod l := by
  have hg := pad_geometry l
  have hi := padIndex_half_sc l
  have hf := ((padOutcome_first h seed l u en).1 w).mp hw
  have htest := hf.2.2.2.1
  unfold padAgrees at htest
  have ha := beq_iff_eq.mp htest
  rw [frozenNode_left, frozenNode_found hw, PadSpine.lookup, dif_pos (by omega)]
  exact ha.symm.trans (congrArg (fun x : Node => x.toNat % padMod l)
    (congrArg w.path (Fin.ext (by dsimp only [Fin.last]; omega))))

private theorem tweak_inMerkle {d : Node} (hd : InMerkle d) {t : Nat} (ht : t < PAD_TRIALS) :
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
  have radix : MERKLE_RADIX / 32768 * 32768 = MERKLE_RADIX := by decide
  unfold InMerkle
  rw [BitVec.toNat_xor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht129]
  calc
    d.toNat ^^^ t < MERKLE_RADIX / 32768 * 32768 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 32768)).mp
      rw [hdiv]
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 32768)).mpr
      rw [radix]; exact hd
    _ = MERKLE_RADIX := radix


private theorem ordinaryPadLabel_inMerkle (h : Hash) (seed : BitVec 128) (l u t : Nat)
    (ht : t < PAD_TRIALS) (d : Nat) (hd : d ≤ padJoins l) :
    InMerkle (padLabel h l u (ordinaryPadInputs h seed l u) t d hd) := by
  cases d with
  | zero => exact tweak_inMerkle (htTreeNode_inMerkle ..) ht
  | succ d => exact inMerkle_merkleNodeOf _

theorem frozenNode_inMerkle (h : Hash) (seed : BitVec 128) (l u k j : Nat) :
    InMerkle (frozenNode h seed l u k j) := by
  cases en : padEnabled l with
  | false => rw [frozenNode_disabled _ _ _ _ _ _ en]; apply htTreeNode_inMerkle
  | true =>
    cases hw : padOutcome h seed l u with
    | exhausted => rw [frozenNode_exhausted hw]; apply htTreeNode_inMerkle
    | found w =>
      have hf := ((padOutcome_first h seed l u en).1 w).mp hw
      rw [frozenNode_found hw, PadSpine.lookup]
      split
      · rename_i hk
        rw [congrArg PadSpine.path hf.2.2.1]
        unfold padCandidate
        split
        · apply htTreeNode_inMerkle
        · exact ordinaryPadLabel_inMerkle h seed l u w.tweak hf.2.1 _ _
      · apply htTreeNode_inMerkle

private theorem padPath_step_sc (h : Hash) (l u : Nat) (i : PadInputs l) (t n : Nat)
    (hn : n < padJoins l) :
    padPath h l u i t ⟨n + 1, by omega⟩ =
      merkleNodeOf (h (wireH l u (padIndex l (padBase l + n) / 2) (padBase l + n)
        (i.sibling ⟨n, hn⟩) (padPath h l u i t ⟨n, by omega⟩))) := rfl

/-- Below the half roots, only the output label at the injected base is exempt from its
ordinary parent equation. No raw answer is assigned to the tweaked label. -/
theorem frozenNode_parent (h : Hash) (seed : BitVec 128) (l u k j : Nat)
    (hh : k+1 < htHeight l)
    (skip : padEnabled l = true → ¬ (k+1 = padBase l ∧ j = padIndex l (k+1))) :
    frozenNode h seed l u (k+1) j = merkleNodeOf (h (wireH l u j k
      (frozenNode h seed l u k (2*j)) (frozenNode h seed l u k (2*j+1)))) := by
  have hg := pad_geometry l
  have hj := last_index_step l k hh
  cases en : padEnabled l with
  | false =>
    rw [frozenNode_disabled _ _ _ _ _ _ en, frozenNode_disabled _ _ _ _ _ _ en,
      frozenNode_disabled _ _ _ _ _ _ en, htTreeNode_parent_sc]
  | true =>
    cases hw : padOutcome h seed l u with
    | exhausted =>
      rw [frozenNode_exhausted hw, frozenNode_exhausted hw, frozenNode_exhausted hw, htTreeNode_parent_sc]
    | found w =>
      have hf := ((padOutcome_first h seed l u en).1 w).mp hw
      have hskip := skip en
      rw [frozenNode_found hw, frozenNode_found hw, frozenNode_found hw]
      by_cases hz : w.tweak = 0
      · have he := hf.2.2.1
        rw [hz, padCandidate_zero] at he
        have baseLookup (d a : Nat) :
            w.lookup d a (htTreeNode h seed l u d a) = htTreeNode h seed l u d a := by
          rw [he]
          exact lookup_base l (htTreeNode h seed l u) d a
        rw [baseLookup (k+1) j, baseLookup k (2*j), baseLookup k (2*j+1),
          htTreeNode_parent_sc h seed l u k j]
      · by_cases on : padBase l ≤ k ∧ j = padIndex l (k+1)
        · have he : padBase l+(k-padBase l) = k := by omega
          have hi : k+1-padBase l = (k-padBase l)+1 := by omega
          have hn : k - padBase l < padJoins l := by omega
          have posEq : (⟨k+1-padBase l, by omega⟩ : Fin (padJoins l+1)) =
              ⟨(k-padBase l)+1, by omega⟩ := Fin.ext hi
          have parentAddr : padIndex l k / 2 = j := by omega
          have leftAddr : padIndex l k - 1 = 2*j := by omega
          have sibling : (ordinaryPadInputs h seed l u).sibling ⟨k - padBase l, hn⟩ =
              htTreeNode h seed l u k (2*j) := by
            change htTreeNode h seed l u (padBase l + (k - padBase l))
              (padIndex l (padBase l + (k - padBase l)) - 1) = _
            rw [he, leftAddr]
          have hp : w.path = padPath h l u (ordinaryPadInputs h seed l u) w.tweak :=
            (congrArg PadSpine.path hf.2.2.1).trans (padCandidate_path_nonzero h l u _ hz)
          have join := padPath_step_sc h l u (ordinaryPadInputs h seed l u) w.tweak (k - padBase l) hn
          rw [← hp, sibling, he, parentAddr] at join
          rw [PadSpine.lookup, dif_pos (by omega), PadSpine.lookup, dif_neg (by omega),
            PadSpine.lookup, dif_pos (by omega)]
          exact (congrArg w.path posEq).trans join
        · rw [PadSpine.lookup, dif_neg (by omega), PadSpine.lookup, dif_neg (by omega),
            PadSpine.lookup, dif_neg (by omega), htTreeNode_parent_sc]

def frozenAuth (h : Hash) (seed : BitVec 128) (l u lf n : Nat) : List Node :=
  (List.range n).map fun k => frozenNode h seed l u k ((lf / 2^k) ^^^ 1)

theorem frozenAuth_getD (h : Hash) (seed : BitVec 128) {l u lf n k : Nat} (hk : k < n) :
    (frozenAuth h seed l u lf n).getD k 0 = frozenNode h seed l u k ((lf / 2^k) ^^^ 1) := by
  simp only [frozenAuth, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]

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

section
attribute [local irreducible] htVerifyClimbM frozenNode merkleNodeOf wireH

/-- Normalize the initial height while the node function and the climb length are variables. -/
private theorem eval_htVerifyClimbM_from_leaf_sc (h : Hash) (l u lf : Nat) (T : Nat → Nat → Node)
    (rem : Nat) (auth : List Node) (lastRaw : BitVec 256)
    (ha : ∀ j < rem, auth.getD j 0 = T j ((lf / 2^j) ^^^ 1))
    (hj : ∀ j < rem, T (j+1) (lf / 2^(j+1)) = merkleNodeOf (h (wireH l u (lf / 2^(j+1)) j
      (T j (2*(lf / 2^(j+1)))) (T j (2*(lf / 2^(j+1))+1))))) :
    (evalWithAnswerFn h (htVerifyClimbM l u auth rem 0 lf (T 0 lf) lastRaw)).1 =
      T rem (lf / 2^rem) := by
  have walk := eval_htVerifyClimbM_T h l u lf T rem 0 auth lastRaw
  rw [pow_zero, Nat.div_one, Nat.zero_add rem] at walk
  apply walk
  · intro j hlt
    rw [Nat.zero_add j]
    exact ha j hlt
  · intro j hlt
    rw [Nat.zero_add j]
    exact hj j hlt

/-- A live leaf cannot descend through the injected base. This is the only place the live
prefix cutoff enters authentication; it is needed only on enabled layers. -/
private theorem live_outside_pad {l lf : Nat} (hl : l < 4) (hf : lf < htN l) (en : padEnabled l = true) :
    lf / 2^padBase l ≠ padIndex l (padBase l) := by
  interval_cases l <;> simp [padEnabled,searchedLayers,padIndex,padBase,htHeight,htN] at * <;> omega

theorem eval_frozenPath_of_getD (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 4)
    (u lf : Nat) (hf : lf < htN l) (auth : List Node)
    (ha : ∀ k < htHeight l-1, auth.getD k 0 = frozenNode h seed l u k ((lf / 2^k) ^^^ 1))
    (lastRaw : BitVec 256) :
    (evalWithAnswerFn h (htVerifyClimbM l u auth (htHeight l-1) 0 lf
      (htTreeNode h seed l u 0 lf) lastRaw)).1 =
      frozenNode h seed l u (htHeight l-1) (lf / 2^(htHeight l-1)) := by
  have step : ∀ k < htHeight l-1,
      frozenNode h seed l u (k+1) (lf/2^(k+1)) = merkleNodeOf (h (wireH l u (lf/2^(k+1)) k
        (frozenNode h seed l u k (2*(lf/2^(k+1)))) (frozenNode h seed l u k (2*(lf/2^(k+1))+1)))) := by
    intro k hk; apply frozenNode_parent _ _ _ _ _ _ (by omega)
    rintro en ⟨eq,he⟩
    rw [eq] at he; exact live_outside_pad hl hf en he
  rw [← frozenNode_leaf h seed l u lf]
  exact eval_htVerifyClimbM_from_leaf_sc h l u lf (frozenNode h seed l u) _ auth lastRaw ha step

end

theorem eval_frozenPath (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 4)
    (u lf : Nat) (hf : lf < htN l) (lastRaw : BitVec 256) :
    let k := htHeight l-1
    let auth := frozenAuth h seed l u lf (htHeight l)
    (∀ d < htHeight l, auth.getD d 0 = frozenNode h seed l u d ((lf/2^d) ^^^ 1)) ∧
    (evalWithAnswerFn h (htVerifyClimbM l u auth k 0 lf (htTreeNode h seed l u 0 lf) lastRaw)).1 =
      frozenNode h seed l u k (lf/2^k) := by
  refine ⟨fun d hd => frozenAuth_getD _ _ hd, ?_⟩
  exact eval_frozenPath_of_getD h seed hl u lf hf _ (fun d hd => frozenAuth_getD _ _ (by omega)) lastRaw

/-- The full (virtual for l<3) join is the raw physical query on the selected halves. -/
def frozenRootRaw (h : Hash) (seed : BitVec 128) (l u : Nat) : BitVec 256 :=
  h (wireH l u 0 (htHeight l-1) (frozenNode h seed l u (htHeight l-1) 0)
    (frozenNode h seed l u (htHeight l-1) 1))

def htRoot3Raw (h : Hash) (seed : BitVec 128) : BitVec 256 := frozenRootRaw h seed 3 0

def wantCapture (l d j : Nat) : Prop :=
  padEnabled l = true ∧ padBase l ≤ d ∧ d < htHeight l ∧
    (j = padIndex l d ∨ j = padIndex l d - 1)
instance (l d j : Nat) : Decidable (wantCapture l d j) := by unfold wantCapture; infer_instance

/-- Postorder keys in the aligned subtree (k,idx). The plan contains no oracle computation. -/
def capturePlan (l : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | k+1, idx => capturePlan l k (2*idx) ++ capturePlan l k (2*idx+1) ++
      (if wantCapture l (k+1) idx then [(k+1,idx)] else [])

theorem mem_capturePlan (l k idx d j : Nat) :
    (d,j) ∈ capturePlan l k idx ↔ wantCapture l d j ∧ d ≤ k ∧ j / 2^(k-d) = idx := by
  induction k generalizing idx with
  | zero =>
    simp only [capturePlan, List.not_mem_nil, false_iff]
    rintro ⟨hw,hd,_⟩
    have := hw.2.1; have := (pad_geometry l).2.1; omega
  | succ k ih =>
    rw [capturePlan, List.mem_append, List.mem_append, ih, ih]
    by_cases hd : d ≤ k
    · have hn : d ≠ k+1 := by omega
      have hj : j/2^(k+1-d) = (j/2^(k-d))/2 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ, show k+1-d = k-d+1 by omega]
      split <;> simp only [List.mem_singleton, Prod.mk.injEq, hn, false_and,
        List.not_mem_nil, or_false, hd, true_and, show d ≤ k+1 by omega, hj] <;>
        constructor <;> rintro h
      all_goals first
        | rcases h with ⟨hw,he⟩ | ⟨hw,he⟩ <;> exact ⟨hw,by omega⟩
        | obtain ⟨hw,he⟩ := h
          by_cases hh : j/2^(k-d) = 2*idx
          · exact Or.inl ⟨hw,hh⟩
          · exact Or.inr ⟨hw,by omega⟩
    · by_cases hs : d = k+1
      · subst d
        by_cases eq : j = idx
        · subst j; split <;> simp_all
        · split <;> simp_all
      · split <;> simp [hd, hs, show ¬d ≤ k+1 by omega]

private theorem nodup_cat_sc {α : Type} (ys : List α) (hy : ys.Nodup) :
    ∀ xs : List α, xs.Nodup → (∀ z ∈ xs, z ∉ ys) → (xs ++ ys).Nodup := by
  intro xs
  induction xs with
  | nil => intro _ _; exact hy
  | cons x xs ih =>
    intro hx sep
    have hrest := List.nodup_cons.mp hx
    apply List.nodup_cons.mpr
    refine ⟨fun hm => ?_, ih hrest.2 (fun z hz => sep z (List.mem_cons_of_mem _ hz))⟩
    exact (List.mem_append.mp hm).elim hrest.1 (sep x (List.mem_cons_self ..))

theorem capturePlan_nodup (l k idx : Nat) : (capturePlan l k idx).Nodup := by
  induction k generalizing idx with
  | zero => exact List.nodup_nil
  | succ k ih =>
    have branches := nodup_cat_sc _ (ih (2*idx+1)) _ (ih (2*idx)) (by
      rintro ⟨d,j⟩ hl hr
      have a := ((mem_capturePlan l k (2*idx) d j).mp hl).2.2
      have b := ((mem_capturePlan l k (2*idx+1) d j).mp hr).2.2
      omega)
    rw [capturePlan]
    try simp only [←List.append_assoc]
    split
    · apply nodup_cat_sc _ (by simp) _ branches
      intro z hz hlast
      obtain rfl : z = (k+1,idx) := List.mem_singleton.mp hlast
      rcases List.mem_append.mp hz with h | h
      · have hd := ((mem_capturePlan l k _ _ _).mp h).2.1; omega
      · have hd := ((mem_capturePlan l k _ _ _).mp h).2.1; omega
    · rwa [List.append_nil]

def capturedAt (N : Nat → Nat → Node) (keys : List (Nat × Nat)) : Captures :=
  keys.map fun key => (key,N key.1 key.2)

private theorem captured_lookup (N : Nat → Nat → Node) (keys : List (Nat × Nat))
    (d j : Nat) (hm : (d,j) ∈ keys) :
    (capturedAt N keys).lookup (d,j) = some (N d j) := by
  induction keys with
  | nil => cases hm
  | cons k ks ih =>
    change (match (d,j) == k with
      | true => some (N k.1 k.2)
      | false => (capturedAt N ks).lookup (d,j)) = some (N d j)
    by_cases he : (d,j) = k
    · subst k; rw [beq_self_eq_true]
    · have htail := (List.mem_cons.mp hm).resolve_left he
      have miss : ((d,j) == k) = false := beq_eq_false_iff_ne.mpr he
      rw [miss]
      exact ih htail

private theorem capture_leaf_obs {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    let cap := p >>= fun x => pure (x, ([] : Captures))
    evalWithAnswerFn h cap = (evalWithAnswerFn h p, []) ∧ fixedQueries h cap = fixedQueries h p := by
  dsimp only
  constructor
  · rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  · rw [fixedQueries_bind, fixedQueries_pure, List.append_nil]

private theorem capturedAt_append_sc (N : Nat → Nat → Node) (xs ys : List (Nat × Nat)) :
    capturedAt N (xs ++ ys) = capturedAt N xs ++ capturedAt N ys := by
  unfold capturedAt
  rw [List.map_append]

private theorem capturePadNode_values_sc (N : Nat → Nat → Node) (l k base : Nat) :
    capturePadNode l k base (N k (base / 2^k)) =
      capturedAt N (if wantCapture l k (base / 2^k) then [(k, base / 2^k)] else []) := by
  let j := base / 2^k
  change (if wantCapture l k j then [((k,j), N k j)] else []) =
    capturedAt N (if wantCapture l k j then [(k,j)] else [])
  by_cases hw : wantCapture l k j
  · simp only [if_pos hw, capturedAt, List.map_cons, List.map_nil]
  · simp only [if_neg hw, capturedAt, List.map_nil]

private theorem capturePlan_step_values_sc (N : Nat → Nat → Node) (l k base : Nat) :
    let j := base / 2^(k+1)
    capturedAt N (capturePlan l k (2*j)) ++ capturedAt N (capturePlan l k (2*j+1)) ++
      capturePadNode l (k+1) base (N (k+1) j) =
      capturedAt N (capturePlan l (k+1) j) := by
  dsimp only
  conv_rhs => rw [capturePlan]
  rw [capturePadNode_values_sc N l (k+1) base]
  simp only [capturedAt_append_sc]

/-- Capturing is observationally invisible: the ordinary output, including the saved chains,
and the original ordered query list are unchanged. Each captured value is at its physical key. -/
theorem eval_htSubtreeCapM_spec (h : Hash) (seed : BitVec 128) (l u lf : Nat)
    (v : WotsDigits) (hv : wotsValidX l v) (sib : Nat) (hne : lf ≠ sib) (hLf : lf < htN l)
    (k base : Nat) (hal : base % 2^k = 0) :
    let N := htTreeNode h seed l u
    let old := htSubtreeM seed l u lf v sib (N 0 sib) k base
    let cap := htSubtreeCapM seed l u lf v sib (N 0 sib) k base
    evalWithAnswerFn h cap = (evalWithAnswerFn h old, capturedAt N (capturePlan l k (base/2^k))) ∧
      fixedQueries h cap = fixedQueries h old := by
  dsimp only
  induction k generalizing base with
  | zero => exact capture_leaf_obs h _
  | succ k ih =>
    have hd := Nat.dvd_of_mod_eq_zero hal
    have hx : 2^k ∣ base := dvd_trans (by rw [pow_succ]; exact dvd_mul_right _ _) hd
    have ha := Nat.mod_eq_zero_of_dvd hx
    have hb := Nat.mod_eq_zero_of_dvd (dvd_add hx (dvd_refl (2^k)))
    have left := ih base ha
    have right := ih (base+2^k) hb
    have hIdx : base/2^k = 2*(base/2^(k+1)) := by
      obtain ⟨j,hj⟩ := hd
      rw [hj, Nat.mul_div_cancel_left _ (by positivity : 0 < 2^(k+1)),
        pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity : 0 < 2^k)]
    have hIdxR : (base+2^k)/2^k = 2*(base/2^(k+1))+1 := by
      rw [Nat.add_div_right _ (by positivity), hIdx]
    have xl := eval_htSubtreeM_spec h seed l u lf v hv sib hne hLf k base ha
    have xr := eval_htSubtreeM_spec h seed l u lf v hv sib hne hLf k (base+2^k) hb
    have parent := (htTreeNode_parent_sc h seed l u k (base / 2^(k+1))).symm
    have captures := capturePlan_step_values_sc (htTreeNode h seed l u) l k base
    rw [htSubtreeCapM, htSubtreeM]
    constructor
    · simp only [evalWithAnswerFn_bind, left.1, right.1, xl, xr, evalWithAnswerFn_hQuery]
      rw [hIdx, hIdxR, parent]
      by_cases inside : base ≤ lf ∧ lf < base + 2 * 2^k
      · by_cases inLeft : lf < base + 2^k
        · simp only [if_pos inside, if_pos inLeft, evalWithAnswerFn_pure, captures]
        · simp only [if_pos inside, if_neg inLeft, evalWithAnswerFn_pure, captures]
      · simp only [if_neg inside, evalWithAnswerFn_pure, captures]
    · simp only [fixedQueries_bind, left.2, right.2, left.1, right.1, xl, xr,
        fixedQueries_hQuery, evalWithAnswerFn_hQuery]
      by_cases inside : base ≤ lf ∧ lf < base + 2 * 2^k
      · by_cases inLeft : lf < base + 2^k
        · simp only [if_pos inside, if_pos inLeft, fixedQueries_pure]
        · simp only [if_pos inside, if_neg inLeft, fixedQueries_pure]
      · simp only [if_neg inside, fixedQueries_pure]

theorem captured_halves_inputs (h : Hash) (seed : BitVec 128) (l u : Nat) (en : padEnabled l = true) :
    let k := htHeight l-1
    let C := fun j => capturedAt (htTreeNode h seed l u) (capturePlan l k j)
    PadInputs.ofNodes l (fun d j => ((C 0 ++ C 1).lookup (d,j)).getD 0) = ordinaryPadInputs h seed l u := by
  dsimp only
  have hg := pad_geometry l
  let k := htHeight l-1
  have hi : padIndex l k = 1 := padIndex_half_sc l
  have get (d j : Nat) (hw : wantCapture l d j) :
      ((capturedAt (htTreeNode h seed l u) (capturePlan l k 0) ++
        capturedAt (htTreeNode h seed l u) (capturePlan l k 1)).lookup (d,j)).getD 0 =
        htTreeNode h seed l u d j := by
    have below := hw.2.2.1
    have hd : d ≤ k := by change d ≤ htHeight l - 1; omega
    have hj : j < 2^(htHeight l-d) := by
      have hpos : 0 < 2^(htHeight l-d) := by positivity
      rcases hw.2.2.2 with hj | hj <;> unfold padIndex at hj <;> omega
    have depth : k-d+1 = htHeight l-d := by change htHeight l-1-d+1 = htHeight l-d; omega
    have hq : j / 2^(k-d) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ', depth]
      exact hj
    have hm : (d,j) ∈ capturePlan l k 0 ++ capturePlan l k 1 := by
      rw [List.mem_append,mem_capturePlan,mem_capturePlan]
      have hle : j / 2^(k-d) ≤ 1 := Nat.le_of_lt_succ hq
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · exact Or.inl ⟨hw,hd,h0⟩
      · exact Or.inr ⟨hw,hd,h1⟩
    have found := captured_lookup (htTreeNode h seed l u) _ d j hm
    rw [capturedAt_append_sc] at found
    rw [found, Option.getD_some]
  unfold ordinaryPadInputs PadInputs.ofNodes
  refine congr (congr (congrArg (@PadInputs.mk l) ?_) ?_) ?_
  · apply get k 0
    exact ⟨en, by change padBase l ≤ htHeight l - 1; omega,
      by change htHeight l - 1 < htHeight l; omega, Or.inr (by omega)⟩
  · funext j
    have hj := j.isLt
    exact get (padBase l + j.val) (padIndex l (padBase l + j.val))
      ⟨en, by omega, by omega, Or.inl rfl⟩
  · funext j
    have hj := j.isLt
    exact get (padBase l + j.val) (padIndex l (padBase l + j.val) - 1)
      ⟨en, by omega, by omega, Or.inr rfl⟩


irreducible_def ordinaryHeapEval (h : Hash) (seed : BitVec 128) : L3Heap :=
  ⟨evalWithAnswerFn h (buildL3LevelsM 8 0 (evalWithAnswerFn h (buildL3LeavesM seed 512 []))
    [evalWithAnswerFn h (buildL3LeavesM seed 512 [])])⟩

theorem eval_ordinaryL3HeapM (h : Hash) (seed : BitVec 128) :
    evalWithAnswerFn h (ordinaryL3HeapM seed) = ordinaryHeapEval h seed := by
  rw [ordinaryHeapEval_def]
  unfold ordinaryL3HeapM
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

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

theorem eval_ordinaryL3HeapM_heap (h : Hash) (seed : BitVec 128) :
    evalWithAnswerFn h (ordinaryL3HeapM seed) = ordinaryL3Heap h seed := by
  rw [eval_ordinaryL3HeapM, ordinaryHeapEval_eq]

theorem mapIdx_getD_sc {α β : Type} (f : Nat → α → β) (xs : List α)
    (i : Nat) (hi : i < xs.length) (a : α) (b : β) :
    (xs.mapIdx f).getD i b = f i (xs.getD i a) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show i < (xs.mapIdx f).length by simpa using hi),
    Option.getD_some, List.getElem_mapIdx]


private theorem freeze_level_getD_sc (hp : L3Heap) (w : PadSpine 3) (k idx : Nat)
    (hk : k < hp.levels.length) (hi : idx < (hp.levels.getD k []).length) :
    ((hp.freeze w).level k).getD idx 0 = w.lookup k idx ((hp.levels.getD k []).getD idx 0) := by
  unfold L3Heap.level L3Heap.freeze
  rw [mapIdx_getD_sc _ _ k hk [] [], mapIdx_getD_sc _ _ idx hi 0 0]

def frozenL3Heap (h : Hash) (seed : BitVec 128) (w : PadSpine 3) : L3Heap :=
  (ordinaryL3Heap h seed).freeze w

theorem frozenL3Heap_level_getD (h : Hash) (seed : BitVec 128) (w : PadSpine 3)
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

def heapForResult (hp : L3Heap) : PadResult (PadSpine 3) → L3Heap
  | .exhausted => hp
  | .found w => hp.freeze w

def canonL3Heap (h : Hash) (seed : BitVec 128) : L3Heap :=
  heapForResult (ordinaryL3Heap h seed) (padOutcome h seed 3 0)

theorem canonL3Heap_of_found {h : Hash} {seed : BitVec 128} {w : PadSpine 3}
    (hw : padOutcome h seed 3 0 = .found w) : canonL3Heap h seed = frozenL3Heap h seed w := by
  rw [canonL3Heap,hw,heapForResult,frozenL3Heap]

theorem canonL3Heap_of_exhausted {h : Hash} {seed : BitVec 128}
    (hw : padOutcome h seed 3 0 = .exhausted) : canonL3Heap h seed = ordinaryL3Heap h seed := by
  rw [canonL3Heap,hw,heapForResult]

theorem canonL3Heap_level_getD (h : Hash) (seed : BitVec 128) {k idx : Nat}
    (hk : k ≤ 8) (hi : idx < 2^(9-k)) :
    ((canonL3Heap h seed).level k).getD idx 0 = frozenNode h seed 3 0 k idx := by
  cases hw : padOutcome h seed 3 0 with
  | exhausted => rw [canonL3Heap_of_exhausted hw, frozenNode_exhausted hw,ordinaryL3Heap_level_getD h seed hk hi]
  | found w => rw [canonL3Heap_of_found hw,frozenL3Heap_level_getD h seed w hk hi,frozenNode_found hw]

theorem canonL3Heap_topLeft (h : Hash) (seed : BitVec 128) :
    (canonL3Heap h seed).topLeft = frozenNode h seed 3 0 8 0 :=
  canonL3Heap_level_getD h seed (k := 8) (idx := 0) le_rfl (by decide)

theorem canonL3Heap_topRight (h : Hash) (seed : BitVec 128) :
    (canonL3Heap h seed).topRight = frozenNode h seed 3 0 8 1 :=
  canonL3Heap_level_getD h seed (k := 8) (idx := 1) le_rfl (by decide)

theorem canonL3Heap_topSib (h : Hash) (skSeed : BitVec 128) {lf3 : Nat} (hlf3 : lf3 < 512) :
    (canonL3Heap h skSeed).topSib lf3 = frozenNode h skSeed 3 0 8 ((lf3 / 2 ^ 8) ^^^ 1) := by
  unfold L3Heap.topSib
  rw [canonL3Heap_topLeft, canonL3Heap_topRight]
  have h01 : lf3 / 256 = 0 ∨ lf3 / 256 = 1 := by omega
  rcases h01 with h0 | h1
  · simp [h0]
  · simp [h1]

def heapInputs (hp : L3Heap) : PadInputs 3 :=
  PadInputs.ofNodes 3 fun k i => (hp.level k).getD i 0

theorem heapInputs_ordinary (h : Hash) (seed : BitVec 128) :
    heapInputs (ordinaryL3Heap h seed) = ordinaryPadInputs h seed 3 0 := by
  unfold heapInputs ordinaryPadInputs PadInputs.ofNodes
  refine congr (congr (congrArg (@PadInputs.mk 3) ?_) ?_) ?_
  · exact ordinaryL3Heap_level_getD h seed le_rfl (by decide)
  · funext j
    have hj : j.val < 3 := j.isLt
    have hk : 6 + j.val ≤ 8 := by omega
    exact ordinaryL3Heap_level_getD h seed hk (padIndex_lt_width 3 (padBase 3 + j.val))
  · funext j
    have hj : j.val < 2 := j.isLt
    have hk : 6 + j.val ≤ 8 := by omega
    have hi := padIndex_lt_width 3 (padBase 3 + j.val)
    exact ordinaryL3Heap_level_getD h seed hk (lt_of_le_of_lt (Nat.sub_le _ 1) hi)

def finishL3 (ordinary : L3Heap) (root : Bool) :
    PadResult (PadSpine 3) → OracleComp HashSpec (PadResult (L3Heap × L3RootOutput root))
  | .exhausted => pure .exhausted
  | .found w => do
      let hp := ordinary.freeze w
      let r ← l3RootM hp root
      pure (.found (hp, r))

theorem buildL3HeapM_eq (seed : BitVec 128) (root : Bool) :
    buildL3HeapM seed root = ordinaryL3HeapM seed >>= fun hp =>
      searchPadM 3 0 (heapInputs hp) >>= finishL3 hp root := by
  unfold buildL3HeapM
  apply congrArg (fun f => ordinaryL3HeapM seed >>= f)
  funext hp
  rw [if_pos (show padEnabled 3 = true by decide)]
  apply congrArg (fun f => searchPadM 3 0 (heapInputs hp) >>= f)
  funext r; cases r <;> rfl

theorem eval_buildL3HeapM (h : Hash) (s : BitVec 128) (root : Bool) :
    evalWithAnswerFn h (buildL3HeapM s root) =
      evalWithAnswerFn h (finishL3 (ordinaryL3Heap h s) root (padOutcome h s 3 0)) := by
  rw [buildL3HeapM_eq, evalWithAnswerFn_bind,eval_ordinaryL3HeapM_heap,evalWithAnswerFn_bind,
    heapInputs_ordinary,eval_searchPadM_ordinary h s 3 0 (by decide)]

theorem eval_finishL3_exhausted (h : Hash) (ordinary : L3Heap) (root : Bool) :
    evalWithAnswerFn h (finishL3 ordinary root .exhausted) = .exhausted := by
  simp only [finishL3, evalWithAnswerFn_pure]

theorem eval_finishL3_found (h : Hash) (ordinary : L3Heap) (root : Bool) (w : PadSpine 3) :
    evalWithAnswerFn h (finishL3 ordinary root (.found w)) =
      .found (ordinary.freeze w, evalWithAnswerFn h (l3RootM (ordinary.freeze w) root)) := by
  simp only [finishL3, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

def keyRootQueries (hp : L3Heap) (root : Bool) : PadResult (PadSpine 3) → List Query
  | .exhausted => []
  | .found w => if root then
      [wireH 3 0 0 8 (hp.freeze w).topLeft (hp.freeze w).topRight] else []

theorem fixedQueries_finishL3 (h : Hash) (hp : L3Heap) (root : Bool) (r : PadResult (PadSpine 3)) :
    fixedQueries h (finishL3 hp root r) = keyRootQueries hp root r := by
  cases r with
  | exhausted => exact fixedQueries_pure ..
  | found w =>
    rw [finishL3, fixedQueries_bind, fixedQueries_pure, List.append_nil]
    cases root with
    | false => exact fixedQueries_pure ..
    | true => exact fixedQueries_hQuery ..

theorem fixedQueries_buildL3HeapM (h : Hash) (s : BitVec 128) (root : Bool) :
    fixedQueries h (buildL3HeapM s root) = fixedQueries h (ordinaryL3HeapM s) ++
      (padRows h 3 0 (ordinaryPadInputs h s 3 0) (padPaid (padOutcome h s 3 0)) 1 ++
       keyRootQueries (ordinaryL3Heap h s) root (padOutcome h s 3 0)) := by
  rw [buildL3HeapM_eq,fixedQueries_bind,eval_ordinaryL3HeapM_heap,fixedQueries_bind,heapInputs_ordinary,
    fixedQueries_searchPadM,fixedQueries_finishL3,eval_searchPadM_ordinary h s 3 0 (by decide)]

def canonRootOutput (h : Hash) (seed : BitVec 128) : (b : Bool) → L3RootOutput b
  | false => ()
  | true => htRoot3Raw h seed

private theorem eval_canonL3RootM (h : Hash) (s : BitVec 128) (b : Bool) :
    evalWithAnswerFn h (l3RootM (canonL3Heap h s) b) = canonRootOutput h s b := by
  cases b with
  | false =>
    change evalWithAnswerFn h (pure () : OracleComp HashSpec Unit) = ()
    rw [evalWithAnswerFn_pure]
  | true =>
    change evalWithAnswerFn h (hQuery (wireH 3 0 0 8 (canonL3Heap h s).topLeft
      (canonL3Heap h s).topRight)) =
      h (wireH 3 0 0 8 (frozenNode h s 3 0 8 0) (frozenNode h s 3 0 8 1))
    exact (evalWithAnswerFn_hQuery h _).trans
      (congrArg₂ (fun x y => h (wireH 3 0 0 8 x y))
        (canonL3Heap_topLeft h s) (canonL3Heap_topRight h s))

theorem eval_buildL3HeapM_found {h : Hash} {s : BitVec 128} {w : PadSpine 3}
    (hw : padOutcome h s 3 0 = .found w) (b : Bool) :
    evalWithAnswerFn h (buildL3HeapM s b) = .found (canonL3Heap h s, canonRootOutput h s b) := by
  rw [eval_buildL3HeapM,hw,eval_finishL3_found]
  rw [show (ordinaryL3Heap h s).freeze w = canonL3Heap h s from (canonL3Heap_of_found hw).symm]
  exact congrArg (fun raw : L3RootOutput b => PadResult.found (canonL3Heap h s, raw))
    (eval_canonL3RootM h s b)

theorem eval_buildL3HeapM_exhausted {h : Hash} {s : BitVec 128}
    (he : padOutcome h s 3 0 = .exhausted) (b : Bool) :
    evalWithAnswerFn h (buildL3HeapM s b) = .exhausted := by
  rw [eval_buildL3HeapM,he,eval_finishL3_exhausted]

theorem eval_buildL3HeapM_spec (h : Hash) (seed : BitVec 128) (b : Bool) :
    evalWithAnswerFn h (buildL3HeapM seed b) =
      match padOutcome h seed 3 0 with
      | .exhausted => .exhausted
      | .found _ => .found (canonL3Heap h seed,canonRootOutput h seed b) := by
  cases hw : padOutcome h seed 3 0 with
  | exhausted => exact eval_buildL3HeapM_exhausted hw b
  | found w => exact eval_buildL3HeapM_found hw b

def keyOutput : PadResult (L3Heap × L3RootOutput true) → OracleComp HashSpec (Option PublicKey)
  | .exhausted => pure none
  | .found (_, raw) => pure (some (pkRootOf raw))

theorem keygenIdeal_eq (sk : SecretKey) :
    keygenIdeal sk = buildL3HeapM (skSeedOf sk) true >>= keyOutput := by
  unfold keygenIdeal
  congr 1

theorem eval_keyOutput_found (hp : L3Heap) (raw : L3RootOutput true) (h : Hash) :
    evalWithAnswerFn h (keyOutput (.found (hp, raw))) = some (pkRootOf raw) := rfl

theorem eval_keygenIdeal (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (keygenIdeal sk) = match padOutcome h (skSeedOf sk) 3 0 with
      | .exhausted => none
      | .found _ => some (pkRootOf (htRoot3Raw h (skSeedOf sk))) := by
  rw [keygenIdeal_eq,evalWithAnswerFn_bind]
  cases hw : padOutcome h (skSeedOf sk) 3 0 with
  | exhausted => rw [eval_buildL3HeapM_exhausted hw, keyOutput,evalWithAnswerFn_pure]
  | found w => rw [eval_buildL3HeapM_found hw,eval_keyOutput_found,canonRootOutput]

theorem eval_keygenIdeal_found {h : Hash} {sk : SecretKey} {w : PadSpine 3}
    (hw : padOutcome h (skSeedOf sk) 3 0 = .found w) :
    evalWithAnswerFn h (keygenIdeal sk) = some (pkRootOf (htRoot3Raw h (skSeedOf sk))) := by
  rw [eval_keygenIdeal,hw]

theorem eval_keygenIdeal_exhausted {h : Hash} {sk : SecretKey}
    (hw : padOutcome h (skSeedOf sk) 3 0 = .exhausted) : evalWithAnswerFn h (keygenIdeal sk) = none := by
  rw [eval_keygenIdeal,hw]

def signingFinish (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    PadResult (L3Heap × L3RootOutput false) → OracleComp HashSpec (Option CompactSig)
  | .exhausted => pure none
  | .found (hp,_) => hQuery (wirePrfMsg (skPrfOf sk) msg) >>= fun ans => run hp (rOfAns ans)

theorem withSigningHeap_eq (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    withSigningHeap sk msg run = buildL3HeapM (skSeedOf sk) false >>= signingFinish sk msg run := by
  unfold withSigningHeap
  congr 1
  all_goals (funext r; rcases r with _ | ⟨hp, u⟩ <;> rfl)

theorem eval_signing_found (h : Hash) (sk : SecretKey) (m : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) {w : PadSpine 3}
    (hw : padOutcome h (skSeedOf sk) 3 0 = .found w) :
    evalWithAnswerFn h (withSigningHeap sk m run) = evalWithAnswerFn h
      (run (canonL3Heap h (skSeedOf sk)) (rOfAns (h (wirePrfMsg (skPrfOf sk) m)))) := by
  rw [withSigningHeap_eq,evalWithAnswerFn_bind,eval_buildL3HeapM_found hw,signingFinish,
    evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]

theorem eval_signing_exhausted (h : Hash) (sk : SecretKey) (m : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig))
    (he : padOutcome h (skSeedOf sk) 3 0 = .exhausted) :
    evalWithAnswerFn h (withSigningHeap sk m run) = none := by
  rw [withSigningHeap_eq,evalWithAnswerFn_bind,eval_buildL3HeapM_exhausted he,signingFinish,evalWithAnswerFn_pure]

theorem eval_signMemoWithFuel_found (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat)
    {w : PadSpine 3} (hw : padOutcome h (skSeedOf sk) 3 0 = .found w) :
    evalWithAnswerFn h (signIdealWithFuel fuel sk m) = evalWithAnswerFn h
      (signTryLoopMemo (skSeedOf sk) m (canonL3Heap h (skSeedOf sk))
        (rOfAns (h (wirePrfMsg (skPrfOf sk) m))) fuel 0 0 [] []) :=
  eval_signing_found h sk m _ hw

theorem eval_signMemoWithFuel_exhausted (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat)
    (he : padOutcome h (skSeedOf sk) 3 0 = .exhausted) :
    evalWithAnswerFn h (signIdealWithFuel fuel sk m) = none := eval_signing_exhausted h sk m _ he

theorem eval_signPlainWithFuel_found (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat)
    {w : PadSpine 3} (hw : padOutcome h (skSeedOf sk) 3 0 = .found w) :
    evalWithAnswerFn h (signIdealPlainWithFuel fuel sk m) = evalWithAnswerFn h
      (signTryLoopPlain (skSeedOf sk) m (canonL3Heap h (skSeedOf sk))
        (rOfAns (h (wirePrfMsg (skPrfOf sk) m))) fuel 0) :=
  eval_signing_found h sk m _ hw

theorem eval_signPlainWithFuel_exhausted (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat)
    (he : padOutcome h (skSeedOf sk) 3 0 = .exhausted) :
    evalWithAnswerFn h (signIdealPlainWithFuel fuel sk m) = none := eval_signing_exhausted h sk m _ he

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
  intro q hq; rw [queryTrace_hQuery,List.mem_singleton] at hq; rwa [hq]

/-- These chain, leaf, and seed frames cannot be Merkle joins at any physical address. -/
private def NotHtJoin (q : Query) : Prop := ∀ tl tu i k (a b : Node), q ≠ wireH tl tu i k a b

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

private theorem notTop_wireF (l tr lf ch st : Nat) (nd : Node) : NotHtJoin (wireF l tr lf ch st nd) := by
  intro tl tu i k a b he
  have hw : packHdr0 TAG_CIRCUIT KIND_F_HT l lf ch st (hiMaskOf [nd]) =
      packHdr0 TAG_CIRCUIT KIND_H_HT tl i k 0 (hiMaskOf [a, b]) := by
    have := congrArg (fun q : Query => unpackWord q.2 0) he
    simpa only [wireF, wireH, wireCircuit, query_word 1 (by decide) _ (by decide : 0 < 8 * 1),
      ite_true] using this
  exact absurd (packHdr0_kind hw) (by decide)

private theorem notTop_wireWotsLeaf (l tr lf : Nat) (es : List Node) : NotHtJoin (wireWotsLeaf l tr lf es) := by
  intro tl tu i k a b he
  have := congrArg Query.blocks he
  rw [blocks_wireWotsLeaf, blocks_wireH] at this
  exact absurd this (by decide)

private theorem notTop_wirePrfHt (l tr lf p : Nat) (sk : BitVec 128) : NotHtJoin (wirePrfHt l tr lf p sk) := by
  intro tl tu i k a b he
  have := congrArg queryTag he
  rw [wirePrfHt, queryTag_wirePrf, wireH, queryTag_wireCircuit] at this
  exact absurd this (by decide)

private theorem trace_htChainM (h : Hash) (layer tree lf ch : Nat) :
    ∀ steps start nd, ∀ q ∈ queryTrace h (htChainM layer tree lf ch start steps nd), NotHtJoin q := by
  intro steps
  induction steps with
  | zero => intro start nd; exact trace_pure_P h _ nd
  | succ steps ih =>
    intro start nd
    rw [htChainM]
    exact trace_bind_P h _ _ _ (trace_query_P h _ _ (notTop_wireF _ _ _ _ _ _)) (fun _ => ih _ _)


private theorem trace_htLeafOneChainM (h : Hash) (layer tree lf ch : Nat) (ds : Option WotsDigits) (sd : Node) :
    ∀ q ∈ queryTrace h (htLeafOneChainM layer tree lf ch ds sd), NotHtJoin q := by
  unfold htLeafOneChainM
  cases ds <;> repeat' first
    | exact trace_pure_P h _ _
    | exact trace_htChainM h _ _ _ _ _ _ _
    | refine trace_bind_P h _ _ _ ?_ (fun _ => ?_)

private theorem trace_htLeafPairsM (h : Hash) (skSeed : BitVec 128) (layer tree lf nPairs : Nat) (ds : Option WotsDigits) :
    ∀ rem endsAcc midsAcc,
      ∀ q ∈ queryTrace h (htLeafPairsM skSeed layer tree lf nPairs ds rem endsAcc midsAcc), NotHtJoin q := by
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
      | exact trace_htLeafOneChainM h _ _ _ _ _ _
      | refine trace_bind_P h _ _ _ ?_ (fun _ => ?_)
      | (split <;> (try dsimp only))

private theorem trace_htLeafM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) (ds : Option WotsDigits) :
    ∀ q ∈ queryTrace h (htLeafM skSeed layer tree lf ds), NotHtJoin q := by
  unfold htLeafM
  refine trace_bind_P h _ _ _ (trace_htLeafPairsM h _ _ _ _ _ _ _ _ _) (fun x => ?_)
  obtain ⟨ends, mids⟩ := x
  exact trace_bind_P h _ _ _ (trace_query_P h _ _ (notTop_wireWotsLeaf _ _ _ _)) (fun _ => trace_pure_P h _ _)

private theorem trace_htPadLeafM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) :
    ∀ q ∈ queryTrace h (htPadLeafM skSeed layer tree lf), NotHtJoin q := by
  unfold htPadLeafM
  exact trace_bind_P h _ _ _ (trace_query_P h _ _ (notTop_wirePrfHt _ _ _ _ _))
    (fun _ => trace_query_P h _ _ (notTop_wireWotsLeaf _ _ _ _))

private theorem trace_buildL3LeavesM (h : Hash) (skSeed : BitVec 128) :
    ∀ rem acc, ∀ q ∈ queryTrace h (buildL3LeavesM skSeed rem acc), NotHtJoin q := by
  intro rem
  induction rem with
  | zero => intro acc; exact trace_pure_P h _ _
  | succ rem ih =>
    intro acc
    rw [buildL3LeavesM]
    dsimp only
    split_ifs
    · refine trace_bind_P h _ _ _ (trace_htLeafM h _ _ _ _ _) (fun x => ?_)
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
  exact (htTreeNode_parent_sc h skSeed 3 0 k j).symm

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
    ∀ q ∈ queryTrace h (ordinaryL3HeapM seed), NotHtJoin q ∨
      ∃ k' i, k' < 8 ∧ i < 2 ^ (8 - k') ∧
        q = wireH 3 0 i k' (htTreeNode h seed 3 0 k' (2 * i)) (htTreeNode h seed 3 0 k' (2 * i + 1)) := by
  unfold ordinaryL3HeapM
  rw [queryTrace_bind, queryTrace_bind, queryTrace_pure, List.append_nil, eval_leaves_level0]
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact Or.inl (trace_buildL3LeavesM h seed 512 [] q hq)
  · exact Or.inr (trace_buildL3LevelsM h seed 8 0 _ rfl q hq)

private theorem wireH_tree_mod (l u i k : Nat) (a b : Node) :
    wireH l u i k a b = wireH l (u%2^64) i k a b := by
  have eq : BitVec.ofNat 64 u = BitVec.ofNat 64 (u%2^64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,Nat.mod_mod]
  unfold wireH wireCircuit
  rw [eq]

private theorem wireH_site_inj {l u i1 k1 i2 k2 : Nat} (hl : l < 16) {a1 b1 a2 b2 : Node} (hi1 : i1 < 4096) (hi2 : i2 < 4096)
    (hk1 : k1 < 32) (hk2 : k2 < 32) (he : wireH l u i1 k1 a1 b1 = wireH l u i2 k2 a2 b2) :
    i1 = i2 ∧ k1 = k2 ∧ a1 = a2 ∧ b1 = b2 := by
  have bounded := (wireH_tree_mod l u i1 k1 a1 b1).symm.trans (he.trans (wireH_tree_mod l u i2 k2 a2 b2))
  unfold wireH at bounded
  have hu : u % 2^64 < 2^64 := Nat.mod_lt _ (by decide)
  have hK : KIND_H_HT < 16 := by decide
  have hS : (0 : Nat) < 128 := by decide
  have hN : ([a1, b1] : List Node).length ≤ 24 := by simp
  have hB : 2 + 2 * ([a1, b1] : List Node).length ≤ 8 * 1 := by simp
  obtain ⟨-, -, -, -, hi, hk, -, hns⟩ :=
    wireCircuit_inj (ns1 := [a1, b1]) (ns2 := [a2, b2]) hK hK hl hl hu hu hi1 hi2 hk1 hk2 hS hS
      (by simp) hN hB bounded
  have h1 := List.cons.inj hns
  exact ⟨hi, hk, h1.1, (List.cons.inj h1.2).1⟩
private theorem pow_sub_lt_4096 {k i : Nat} (hi : i < 2 ^ (8 - k)) : i < 4096 :=
  lt_of_lt_of_le hi (le_trans (Nat.pow_le_pow_right (by decide) (by omega : 8 - k ≤ 8)) (by decide))

theorem ordinaryL3_trace_sites (h : Hash) (seed : BitVec 128) {k j : Nat} (hk : k < 8) (hj : j < 2^(8-k))
    {a b : Node} (hq : wireH 3 0 j k a b ∈ fixedQueries h (ordinaryL3HeapM seed)) :
    a = htTreeNode h seed 3 0 k (2*j) ∧ b = htTreeNode h seed 3 0 k (2*j+1) := by
  rcases trace_ordinary h seed _ hq with hn | ⟨d,i,hd,hi,he⟩
  · exact (hn 3 0 j k a b rfl).elim
  · obtain ⟨rfl,rfl,ha,hb⟩ := wireH_site_inj (by decide)
      (pow_sub_lt_4096 hj) (pow_sub_lt_4096 hi) (by omega) (by omega) he
    exact ⟨ha,hb⟩

/-- Any join issued by an ordinary aligned lower subtree uses its ordinary children. -/
private theorem subtree_trace_sites (h : Hash) (seed : BitVec 128) (l u lf : Nat)
    (ds : WotsDigits) (hv : wotsValidX l ds) (sib : Nat) (hne : lf ≠ sib) (hf : lf < htN l)
    (k base : Nat) (hal : base % 2^k = 0) :
    ∀ q ∈ fixedQueries h (htSubtreeM seed l u lf ds sib (htTreeNode h seed l u 0 sib) k base),
      NotHtJoin q ∨ ∃ d i, d < k ∧ i < (base+2^k) / 2^(d+1) ∧
        q = wireH l u i d (htTreeNode h seed l u d (2*i)) (htTreeNode h seed l u d (2*i+1)) := by
  induction k generalizing base with
  | zero =>
    rw [htSubtreeM]
    split_ifs <;> intro q hq <;> left
    all_goals first
      | exact trace_pure_P h _ _ q hq
      | exact trace_bind_P h _ _ _ (trace_htLeafM h _ _ _ _ _) (fun _ => trace_pure_P h _ _) q hq
      | exact trace_bind_P h _ _ _ (trace_htPadLeafM h _ _ _ _) (fun _ => trace_pure_P h _ _) q hq
  | succ k ih =>
    have hd := Nat.dvd_of_mod_eq_zero hal
    have hx : 2^k ∣ base := dvd_trans (by rw [pow_succ]; exact dvd_mul_right _ _) hd
    have ha := Nat.mod_eq_zero_of_dvd hx
    have hb := Nat.mod_eq_zero_of_dvd (dvd_add hx (dvd_refl (2^k)))
    have xl := eval_htSubtreeM_spec h seed l u lf ds hv sib hne hf k base ha
    have xr := eval_htSubtreeM_spec h seed l u lf ds hv sib hne hf k (base+2^k) hb
    rw [htSubtreeM, fixedQueries_bind, xl, fixedQueries_bind, xr, fixedQueries_bind, fixedQueries_hQuery]
    intro q hq
    rcases List.mem_append.mp hq with hL | hq
    · rcases ih base ha q hL with hn | ⟨d,i,h1,h2,hq⟩
      · exact Or.inl hn
      · exact Or.inr ⟨d,i,by omega,lt_of_lt_of_le h2 (Nat.div_le_div_right (by rw [pow_succ]; omega)),hq⟩
    rcases List.mem_append.mp hq with hR | hq
    · rcases ih (base+2^k) hb q hR with hn | ⟨d,i,h1,h2,hq⟩
      · exact Or.inl hn
      · exact Or.inr ⟨d,i,by omega,by rwa [pow_succ,show base+2^k*2 = base+2^k+2^k by omega],hq⟩
    rcases List.mem_append.mp hq with hq | hq
    · obtain rfl := List.mem_singleton.mp hq
      have eq : base/2^k = 2*(base/2^(k+1)) := by
        obtain ⟨j,rfl⟩ := hd
        rw [Nat.mul_div_cancel_left _ (by positivity : 0 < 2^(k+1)),pow_succ,
          Nat.mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
      refine Or.inr ⟨k,base/2^(k+1),by omega,by rw [Nat.add_div_right _ (by positivity)]; omega,?_⟩
      rw [Nat.add_div_right _ (by positivity : 0 < 2^k),eq]
    · split_ifs at hq <;> rw [fixedQueries_pure] at hq <;> cases hq

/-- The ordinary-build footprint at a physical spine site, before trial one. The first
conjunct covers the upfront heap; the second accepts either half of an enabled lower walk. -/
theorem fixedQueries_ordinarySpine (h : Hash) (seed : BitVec 128) :
    (∀ (d : Fin (padJoins 3)) (a b : Node), let k := padBase 3+d.val
      let j := padIndex 3 k/2
      wireH 3 0 j k a b ∈ fixedQueries h (ordinaryL3HeapM seed) →
        a = htTreeNode h seed 3 0 k (2*j) ∧ b = htTreeNode h seed 3 0 k (2*j+1)) ∧
    (∀ (l u lf : Nat) (ds : WotsDigits) (d : Fin (padJoins l)) (base : Nat) (a b : Node),
      l < 3 → lf < htN l → wotsValidX l ds →
      let k := htHeight l-1
      let child := padBase l+d.val
      let j := padIndex l child/2
      let sib := lf ^^^ 1
      (base = 0 ∨ base = 2^k) →
      wireH l u j child a b ∈ fixedQueries h (htSubtreeCapM seed l u lf ds sib
        (htTreeNode h seed l u 0 sib) k base) →
      a = htTreeNode h seed l u child (2*j) ∧ b = htTreeNode h seed l u child (2*j+1)) := by
  constructor
  · intro d a b
    dsimp only
    intro hq
    let k := padBase 3 + d.val
    have hd : d.val < 2 := d.isLt
    have hk : k < 8 := by change 6 + d.val < 8; omega
    have hw := padIndex_lt_width 3 k
    have he : htHeight 3 - k = (8 - k) + 1 := by change 9 - k = (8 - k) + 1; omega
    rw [he, pow_succ] at hw
    have hi : padIndex 3 k / 2 < 2 ^ (8 - k) :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hw
    exact ordinaryL3_trace_sites h seed hk hi hq
  · intro l u lf ds d base a b hl hf hv
    dsimp only
    intro hbase hq
    have hn := (nat_xor_one_self_ne lf).symm
    have hb : base % 2^(htHeight l-1) = 0 := by rcases hbase with rfl | rfl <;> simp
    rw [(eval_htSubtreeCapM_spec h seed l u lf ds hv _ hn hf _ base hb).2] at hq
    rcases subtree_trace_sites h seed l u lf ds hv _ hn hf _ base hb _ hq with no | ⟨k,i,hk,hi,eq⟩
    · exact (no _ _ _ _ a b rfl).elim
    · have ht : htHeight l ≤ 10 := by interval_cases l <;> decide
      have hb' : base+2^(htHeight l-1) ≤ 1024 := by
        rcases hbase with rfl | rfl <;> interval_cases l <;> decide
      have hidx := Nat.div_le_self (base+2^(htHeight l-1)) (2^(k+1))
      have geom := pad_geometry l
      have hd := d.isLt
      have hj : padIndex l (padBase l+d.val)/2 < 4096 := by
        unfold padIndex
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : htHeight l-(padBase l+d.val) ≤ 10)
        omega
      obtain ⟨ei,ek,ha,hb⟩ := wireH_site_inj (by omega) hj (by omega) (by omega) (by omega) eq
      rw [← ei,← ek] at ha hb
      exact ⟨ha,hb⟩

end ShrincsGolfCandidate.M167_2832.Scheme
