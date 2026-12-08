import ShrincsGolfCandidate.M167_2832.Scheme

/-!
# `M167_2832` Ideal BGS-CC FTS Correctness & Canonicality (`SchemeCorrectBgs.lean`)

Proves for every oracle `h : Hash`, `skSeed : BitVec 128`, and `gd : GoodDigest`:
1. `bgsSignFtsM skSeed gd` produces canonical merged root halves `(bgsL, bgsR)` depending ONLY on
   `(h, skSeed, gd.posNat)` (independent of `gd.leaves`, `gd.uInit`, `gd.rk*`), along with
   `step1Guard` (`InStep1`), `bgsEdges` (length `46`, all `InChain`), and `bgsMerkle` (length `4`,
   all `InMerkle`).
2. `bgsVerifyFtsM gd p` on any `ParsedSig` carrying `(step1Guard, bgsEdges, bgsMerkle)` reproduces
   the EXACT same `(bgsL, bgsR)`.
-/

namespace ShrincsGolfCandidate.M167_2832.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open scoped BigOperators

/-! ### Reusable Arithmetic, List & Domain Helpers -/

private theorem getD_cons_cons {α : Type} (a b : α) (xs : List α) (n : Nat) (d : α) :
    (a :: b :: xs).getD (n + 2) d = xs.getD n d := rfl

theorem list_range_succ_zero (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) :=
  List.range_succ_eq_map

theorem nat_xor_one (n : Nat) :
    n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor]
  by_cases h0 : n % 2 = 0
  · rw [if_pos h0]
    cases k with
    | zero =>
      simp only [Nat.testBit_zero, show (n + 1) % 2 = 1 by omega, decide_true, Bool.xor_true,
        show (1 : Nat) % 2 = 1 by decide]
      simp [h0]
    | succ k =>
      have h1k : (1 : Nat).testBit (k + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by have := Nat.one_le_pow k 2 (by decide); rw [pow_succ]; omega)
        simp [this]
      rw [h1k, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, show (n + 1) / 2 = n / 2 by omega]
  · rw [if_neg h0]
    cases k with
    | zero =>
      simp only [Nat.testBit_zero, show (n - 1) % 2 = 0 by omega, show (1 : Nat) % 2 = 1 by decide,
        decide_true, Bool.xor_true]
      have : n % 2 = 1 := by omega
      simp [this]
    | succ k =>
      have h1k : (1 : Nat).testBit (k + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by have := Nat.one_le_pow k 2 (by decide); rw [pow_succ]; omega)
        simp [this]
      rw [h1k, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, show (n - 1) / 2 = n / 2 by omega]

theorem nat_xor_one_lt_two_mul {n m : Nat} (h : n < 2 * m) : n ^^^ 1 < 2 * m := by
  rw [nat_xor_one]; split_ifs <;> omega

theorem seedNode_inChain (x : BitVec 128) : InChain (seedNode x) := by
  unfold InChain seedNode CHAIN_RADIX HI_A LO_C
  rw [BitVec.toNat_setWidth]
  have hx : x.toNat < 2 ^ 128 := x.isLt
  rw [Nat.mod_eq_of_lt (lt_trans hx (by decide))]
  exact lt_trans hx (by decide)

theorem inStep1_of_inChain {nd : Node} (h : InChain nd) : InStep1 nd := by
  unfold InStep1 InChain STEP1_RADIX CHAIN_RADIX HI_1 HI_A LO_C at *
  exact lt_trans h (by decide)

theorem seedNode_inStep1 (x : BitVec 128) : InStep1 (seedNode x) :=
  inStep1_of_inChain (seedNode_inChain x)

theorem bgsGuardRed_inStep1 (ri depth st : Nat) (a : BitVec 256) :
    InStep1 (bgsGuardRed ri depth st a) := by
  unfold bgsGuardRed; split_ifs
  · exact inStep1_step1NodeOf a
  · exact inStep1_of_inChain (inChain_chainNodeOf a)

theorem bgsGuardRed_inChain_of_ne {ri depth st : Nat} (hne : ¬ (ri = 11 ∧ depth = 2 ∧ st = 0))
    (a : BitVec 256) : InChain (bgsGuardRed ri depth st a) := by
  unfold bgsGuardRed; rw [if_neg hne]; exact inChain_chainNodeOf a

/-! ### Deterministic Guard Chain Evaluation & Canonicality -/

def bgsGuardVal (h : Hash) (pos ri owner depth nodeIdx : Nat) : Nat → Nat → Node → Node
  | _, 0, nd => nd
  | start, steps + 1, nd =>
      bgsGuardVal h pos ri owner depth nodeIdx (start + 1) steps
        (bgsGuardRed ri depth start (h (wireBgsGuard pos ri owner depth nodeIdx start nd)))

theorem eval_bgsGuardChainM (h : Hash) (pos ri owner depth nodeIdx : Nat) :
    ∀ steps start nd,
      evalWithAnswerFn h (bgsGuardChainM pos ri owner depth nodeIdx start steps nd) =
        bgsGuardVal h pos ri owner depth nodeIdx start steps nd := by
  intro steps
  induction steps with
  | zero => intro start nd; rfl
  | succ steps ih =>
    intro start nd
    rw [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ih]; rfl

theorem bgsGuardVal_add (h : Hash) (pos ri owner depth nodeIdx : Nat) :
    ∀ s1 s2 start nd,
      bgsGuardVal h pos ri owner depth nodeIdx (start + s1) s2
        (bgsGuardVal h pos ri owner depth nodeIdx start s1 nd) =
      bgsGuardVal h pos ri owner depth nodeIdx start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [bgsGuardVal]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [bgsGuardVal]
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) _

theorem bgsGuardVal_inStep1 (h : Hash) (pos ri owner depth nodeIdx : Nat) :
    ∀ steps start nd, InStep1 nd →
      InStep1 (bgsGuardVal h pos ri owner depth nodeIdx start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _ hnd; exact hnd
  | succ steps ih =>
    intro start nd _
    exact ih (start + 1) _ (bgsGuardRed_inStep1 _ _ _ _)

theorem bgsGuardVal_inChain (h : Hash) (pos ri owner depth nodeIdx : Nat)
    (hne : ¬ (ri = 11 ∧ depth = 2)) :
    ∀ steps start nd, InChain nd →
      InChain (bgsGuardVal h pos ri owner depth nodeIdx start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _ hnd; exact hnd
  | succ steps ih =>
    intro start nd _
    exact ih (start + 1) _ (bgsGuardRed_inChain_of_ne (fun hc => hne ⟨hc.1, hc.2.1⟩) _)

theorem bgsGuardVal_end_inChain (h : Hash) (pos ri owner depth nodeIdx : Nat) :
    ∀ steps start nd, 1 ≤ steps → 1 ≤ start + steps - 1 →
      InChain (bgsGuardVal h pos ri owner depth nodeIdx start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _ h1; omega
  | succ steps ih =>
    intro start nd _ hge
    cases steps with
    | zero =>
      simp only [bgsGuardVal]
      exact bgsGuardRed_inChain_of_ne (fun hc => by omega) _
    | succ s' =>
      exact ih (start + 1) _ (by omega) (by omega)

theorem eval_bgsGuardWithSave (h : Hash) (pos ri owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hsave : ∀ v, saveE = some v → v ≤ cap) :
    let res := evalWithAnswerFn h (bgsGuardWithSave pos ri owner depth nodeIdx cap saveE nd)
    res.1 = bgsGuardVal h pos ri owner depth nodeIdx 0 cap nd ∧
    (saveE = none → res.2 = none) ∧
    (∀ v, saveE = some v → res.2 = some (bgsGuardVal h pos ri owner depth nodeIdx 0 (cap - v) nd)) := by
  cases saveE with
  | none =>
    simp [bgsGuardWithSave, eval_bgsGuardChainM]
  | some v =>
    have hv : v ≤ cap := hsave v rfl
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_bgsGuardChainM,
      reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
    have hadd := bgsGuardVal_add h pos ri owner depth nodeIdx (cap - v) v 0 nd
    rw [Nat.zero_add, Nat.sub_add_cancel hv] at hadd
    exact ⟨hadd, trivial⟩

/-! ### Canonical Pure BGS Owner & Round Definitions -/

def bgsR11Seed (h : Hash) (skSeed : BitVec 128) (pos owner lf : Nat) : Node :=
  let prf := h (wireBgsPrf pos 11 owner (lf / 2) skSeed)
  if lf % 2 = 0 then seedNode (prf.extractLsb' 0 128) else seedNode (prf.extractLsb' 128 128)

def bgsR11Leaf (h : Hash) (skSeed : BitVec 128) (pos owner lf : Nat) : Node :=
  bgsGuardVal h pos 11 owner 2 lf 0 (capL 2) (bgsR11Seed h skSeed pos owner lf)

def bgsOwnerLayer (h : Hash) (pos ri owner L : Nat) (leaves : List Node) : Nat → List Node
  | 0 => leaves
  | k + 1 =>
      let prev := bgsOwnerLayer h pos ri owner L leaves k
      let d := L - 1 - k
      let cap := bgsRoundCap ri d
      let guarded := prev.zipIdx.map fun (nd, j) => bgsGuardVal h pos ri owner d j 0 cap nd
      (List.range (prev.length / 2)).map fun p =>
        let mh := h (wireBgsNode pos ri owner d p (guarded.getD (2 * p) 0) (guarded.getD (2 * p + 1) 0))
        if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh

private theorem bgsOwnerLayer_zero (h : Hash) (pos ri owner L : Nat) (leaves : List Node) :
    bgsOwnerLayer h pos ri owner L leaves 0 = leaves := rfl

private theorem eval_bgsRound11LeavesM (h : Hash) (skSeed : BitVec 128) (pos owner : Nat)
    (activeLeaf : Option Nat) (d2 : Nat) (hd2 : d2 ≤ capL 2) :
    ∀ rem acc sv, rem ≤ 2 →
      let res := evalWithAnswerFn h (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv)
      res.1 = acc.reverse ++ ((List.range (2 * rem)).map fun j =>
          bgsR11Leaf h skSeed pos owner (2 * (2 - rem) + j)) ∧
      res.2 =
        match activeLeaf with
        | some lf =>
          if 2 * (2 - rem) ≤ lf ∧ lf < 4 then
            some (bgsGuardVal h pos 11 owner 2 lf 0 (capL 2 - d2) (bgsR11Seed h skSeed pos owner lf))
          else sv
        | none => sv := by
  intro rem
  induction rem with
  | zero =>
    intro acc sv _
    simp only [bgsRound11LeavesM, evalWithAnswerFn_pure, Nat.mul_zero, List.range_zero, List.map_nil,
      List.append_nil, true_and]
    cases activeLeaf <;> simp
  | succ rem ih =>
    intro acc sv hrem
    rw [bgsRound11LeavesM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    dsimp only
    let p := 2 - (rem + 1)
    let prf := h (wireBgsPrf pos 11 owner p skSeed)
    let s0 := seedNode (prf.extractLsb' 0 128)
    let s1 := seedNode (prf.extractLsb' 128 128)
    let save0 := if activeLeaf = some (2 * p) then some d2 else none
    let save1 := if activeLeaf = some (2 * p + 1) then some d2 else none
    have hs0 := eval_bgsGuardWithSave h pos 11 owner 2 (2 * p) (capL 2) save0 s0
      (fun v hv => by dsimp only [save0] at hv; split_ifs at hv; cases hv; exact hd2)
    have hs1 := eval_bgsGuardWithSave h pos 11 owner 2 (2 * p + 1) (capL 2) save1 s1
      (fun v hv => by dsimp only [save1] at hv; split_ifs at hv; cases hv; exact hd2)
    have hp0 : bgsR11Seed h skSeed pos owner (2 * p) = s0 := by
      unfold bgsR11Seed
      have hdiv : (2 * p) / 2 = p := by omega
      have hmod : (2 * p) % 2 = 0 := by omega
      rw [hdiv, hmod]; rfl
    have hp1 : bgsR11Seed h skSeed pos owner (2 * p + 1) = s1 := by
      unfold bgsR11Seed
      have hdiv : (2 * p + 1) / 2 = p := by omega
      have hmod : (2 * p + 1) % 2 = 1 := by omega
      rw [hdiv, hmod]; rfl
    rw [evalWithAnswerFn_bind]
    cases hg0 : evalWithAnswerFn h (bgsGuardWithSave pos 11 owner 2 (2 * p) (capL 2) save0 s0) with
    | mk e0 g0 =>
      dsimp only at hs0; rw [hg0] at hs0; dsimp only at hs0 ⊢
      rw [evalWithAnswerFn_bind]
      cases hg1 : evalWithAnswerFn h (bgsGuardWithSave pos 11 owner 2 (2 * p + 1) (capL 2) save1 s1) with
      | mk e1 g1 =>
        dsimp only at hs1; rw [hg1] at hs1; dsimp only at hs1 ⊢
        have hrec := ih (e1 :: e0 :: acc) (g1.orElse (fun _ => g0.orElse (fun _ => sv))) (by omega)
        constructor
        · rw [hrec.1, hs0.1, hs1.1, ← hp0, ← hp1]
          simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
          congr 1
          rw [show 2 * (rem + 1) = 2 * rem + 1 + 1 by omega, list_range_succ_zero, list_range_succ_zero]
          simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
          refine congrArg₂ List.cons rfl (congrArg₂ List.cons rfl ?_)
          apply List.map_congr_left; intro j _
          congr 1; omega
        · rw [hrec.2]
          cases activeLeaf with
          | none =>
            have h0 : g0 = none := hs0.2.1 (by simp [save0])
            have h1 : g1 = none := hs1.2.1 (by simp [save1])
            rw [h1, h0]; rfl
          | some lf =>
            dsimp only
            by_cases hhi : 2 * (2 - rem) ≤ lf ∧ lf < 4
            · rw [if_pos hhi, if_pos (by omega)]
            · rw [if_neg hhi]
              by_cases heq1 : lf = 2 * p + 1
              · subst heq1
                rw [if_pos (by omega)]
                have h1 := hs1.2.2 d2 (by simp [save1])
                rw [h1, ← hp1]; rfl
              · by_cases heq0 : lf = 2 * p
                · subst heq0
                  rw [if_pos (by omega)]
                  have h1 : g1 = none := hs1.2.1 (by simp only [save1]; rw [if_neg (by intro hc; have := Option.some.inj hc; omega)])
                  have h0 := hs0.2.2 d2 (by simp [save0])
                  rw [h1, h0, ← hp0]; rfl
                · rw [if_neg (by omega)]
                  have h1 : g1 = none := hs1.2.1 (by simp only [save1]; rw [if_neg (by intro hc; cases hc; exact heq1 rfl)])
                  have h0 : g0 = none := hs0.2.1 (by simp only [save0]; rw [if_neg (by intro hc; cases hc; exact heq0 rfl)])
                  rw [h1, h0]; rfl

private theorem eval_bgsRoundGLLeavesM (h : Hash) (pos ri owner : Nat) (nextRoots : List Node) :
    ∀ rem acc, rem ≤ 16 →
      evalWithAnswerFn h (bgsRoundGLLeavesM pos ri owner nextRoots rem acc) =
        acc.reverse ++ (List.range rem).map fun j =>
          let lf := (16 - rem) + j
          chainNodeOf (h (wireBgsLeafGL pos ri owner lf (nextRoots.getD ((owner % 16) * 16 + lf) 0))) := by
  intro rem
  induction rem with
  | zero => intro acc _; simp [bgsRoundGLLeavesM]
  | succ rem ih =>
    intro acc hrem
    rw [bgsRoundGLLeavesM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ih _ (by omega)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [list_range_succ_zero, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ ?_
    · simp only [Nat.add_zero]
    · apply List.map_congr_left; intro j _
      dsimp only [Function.comp_def]
      rw [show 16 - rem + j = 16 - (rem + 1) + (j + 1) by omega]

private theorem eval_bgsEdgeGuardListM (h : Hash) (pos ri owner d cap : Nat)
    (sibPos : Option Nat) (ed : Nat) (hed : ed ≤ cap) :
    ∀ (xs : List Node) (j : Nat) (acc : List Node) (sv : Option Node),
      let res := evalWithAnswerFn h (bgsEdgeGuardListM pos ri owner d cap sibPos ed j xs acc sv)
      res.1 = acc.reverse ++ (xs.zipIdx j).map (fun (nd, idx) => bgsGuardVal h pos ri owner d idx 0 cap nd) ∧
      res.2 =
        match sibPos with
        | some s =>
          if j ≤ s ∧ s < j + xs.length then
            some (bgsGuardVal h pos ri owner d s 0 (cap - ed) (xs.getD (s - j) 0))
          else sv
        | none => sv := by
  intro xs
  induction xs with
  | nil =>
    intro j acc sv
    simp only [bgsEdgeGuardListM, evalWithAnswerFn_pure, List.zipIdx_nil, List.map_nil,
      List.append_nil, List.length_nil, true_and]
    cases sibPos <;> simp
  | cons nd rest ih =>
    intro j acc sv
    rw [bgsEdgeGuardListM, evalWithAnswerFn_bind]
    let saveE := if sibPos = some j then some ed else none
    have hs := eval_bgsGuardWithSave h pos ri owner d j cap saveE nd
      (fun v hv => by dsimp only [saveE] at hv; split_ifs at hv; cases hv; exact hed)
    cases hg : evalWithAnswerFn h (bgsGuardWithSave pos ri owner d j cap saveE nd) with
    | mk e mid =>
      dsimp only at hs; rw [hg] at hs; simp only [] at hs ⊢
      have hrec := ih (j + 1) (e :: acc) (mid.orElse (fun _ => sv))
      constructor
      · rw [hrec.1, hs.1]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.zipIdx_cons, List.map_cons]
      · rw [hrec.2]
        cases sibPos with
        | none =>
          have h0 : mid = none := hs.2.1 (by simp [saveE])
          rw [h0]; rfl
        | some s =>
          dsimp only
          by_cases hhi : j + 1 ≤ s ∧ s < j + 1 + rest.length
          · rw [if_pos hhi, if_pos (by simp only [List.length_cons]; omega)]
            have hsub : s - j = (s - (j + 1)) + 1 := by omega
            rw [hsub]; rfl
          · rw [if_neg hhi]
            by_cases heq : s = j
            · subst heq
              rw [if_pos (by simp only [List.length_cons]; omega), Nat.sub_self]
              have h0 := hs.2.2 ed (by simp [saveE])
              rw [h0]; rfl
            · rw [if_neg (by simp only [List.length_cons]; omega)]
              have h0 : mid = none := hs.2.1 (by simp only [saveE]; rw [if_neg (by intro hc; cases hc; exact heq rfl)])
              rw [h0]; rfl

private theorem eval_bgsNodeMergeListM (h : Hash) (pos ri owner d : Nat) :
    ∀ (xs : List Node) (p : Nat) (acc : List Node),
      evalWithAnswerFn h (bgsNodeMergeListM pos ri owner d p xs acc) =
        acc.reverse ++ (List.range (xs.length / 2)).map fun j =>
          let mh := h (wireBgsNode pos ri owner d (p + j) (xs.getD (2 * j) 0) (xs.getD (2 * j + 1) 0))
          if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh := by
  intro xs
  induction xs using List.twoStepInduction with
  | nil => intro p acc; simp [bgsNodeMergeListM]
  | singleton x => intro p acc; simp [bgsNodeMergeListM]
  | cons_cons l r rest ih =>
    intro p acc
    rw [bgsNodeMergeListM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    congr 1
    rw [show (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 by omega, list_range_succ_zero, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ ?_
    · rfl
    · apply List.map_congr_left; intro j _
      dsimp only [Function.comp_def]
      rw [show p + 1 + j = p + (j + 1) by omega,
        show 2 * (j + 1) = (2 * j) + 2 by omega,
        show (2 * j + 2) + 1 = (2 * j + 1) + 2 by omega,
        getD_cons_cons, getD_cons_cons]

private theorem bgsOwnerLayer_len (h : Hash) (pos ri owner L : Nat) (leaves : List Node)
    (hlen : leaves.length = 2 ^ L) :
    ∀ k ≤ L, (bgsOwnerLayer h pos ri owner L leaves k).length = 2 ^ (L - k) := by
  intro k
  induction k with
  | zero => intro _; simpa [bgsOwnerLayer] using hlen
  | succ k ih =>
    intro hk
    simp only [bgsOwnerLayer, List.length_map, List.length_range, ih (by omega)]
    rw [show L - k = (L - (k + 1)) + 1 by omega, pow_succ]
    omega

private theorem bgsOwnerLayer_inChain (h : Hash) (pos ri owner L : Nat) (leaves : List Node)
    (hL : ∀ x ∈ leaves, InChain x) :
    ∀ k, (ri ≠ 0 ∨ k < L) → ∀ x ∈ bgsOwnerLayer h pos ri owner L leaves k, InChain x := by
  intro k
  induction k with
  | zero => intro _ x hx; exact hL x hx
  | succ k _ =>
    intro hor x hx
    simp only [bgsOwnerLayer, List.mem_map] at hx
    rcases hx with ⟨p, _, rfl⟩
    have hne : ¬ (ri = 0 ∧ L - 1 - k = 0) := by omega
    rw [if_neg hne]
    exact inChain_chainNodeOf _

private theorem bgsOwnerLayer_top_inMerkle (h : Hash) (pos owner L : Nat) (leaves : List Node)
    (hLpos : 1 ≤ L) :
    ∀ x ∈ bgsOwnerLayer h pos 0 owner L leaves L, InMerkle x := by
  intro x hx
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0) with ⟨L', rfl⟩
  simp only [bgsOwnerLayer, List.mem_map] at hx
  rcases hx with ⟨p, _, rfl⟩
  simp only [true_and, show L' + 1 - 1 - L' = 0 by omega, ↓reduceIte]
  exact inMerkle_merkleNodeOf _

private theorem eval_bgsClimbOwnerM (h : Hash) (pos ri owner L : Nat)
    (leaves : List Node) (hlen : leaves.length = 2 ^ L)
    (activeLeaf : Option Nat) (digs : List Nat)
    (hdigs : ∀ d < L, digs.getD d 0 ≤ bgsRoundCap ri d) :
    ∀ rem k edges, k + rem = L →
      let res := evalWithAnswerFn h
        (bgsClimbOwnerM pos ri owner L activeLeaf digs rem k (bgsOwnerLayer h pos ri owner L leaves k) edges)
      res.1 = bgsOwnerLayer h pos ri owner L leaves L ∧
      res.2 = ((List.range rem).map fun d =>
        match activeLeaf with
        | some al =>
          let kk := L - 1 - d
          let s := (al / 2 ^ kk) ^^^ 1
          if s < 2 ^ (L - kk) then
            bgsGuardVal h pos ri owner d s 0 (bgsRoundCap ri d - digs.getD d 0)
              ((bgsOwnerLayer h pos ri owner L leaves kk).getD s 0)
          else 0
        | none => 0) ++ edges := by
  intro rem
  induction rem with
  | zero =>
    intro k edges hk
    have hkeq : k = L := by omega
    subst hkeq
    simp [bgsClimbOwnerM]
  | succ rem ih =>
    intro k edges hk
    have hdLt : L - 1 - k < L := by omega
    have hed : digs.getD (L - 1 - k) 0 ≤ bgsRoundCap ri (L - 1 - k) := hdigs _ hdLt
    rw [bgsClimbOwnerM, evalWithAnswerFn_bind]
    have hg := eval_bgsEdgeGuardListM h pos ri owner (L - 1 - k) (bgsRoundCap ri (L - 1 - k))
      (activeLeaf.map (fun al => (al / 2 ^ k) ^^^ 1)) (digs.getD (L - 1 - k) 0) hed
      (bgsOwnerLayer h pos ri owner L leaves k) 0 [] none
    cases heg : evalWithAnswerFn h (bgsEdgeGuardListM pos ri owner (L - 1 - k) (bgsRoundCap ri (L - 1 - k))
        (activeLeaf.map (fun al => (al / 2 ^ k) ^^^ 1)) (digs.getD (L - 1 - k) 0) 0
        (bgsOwnerLayer h pos ri owner L leaves k) [] none) with
    | mk edgeOut saved =>
      dsimp only at hg; rw [heg] at hg; simp only [] at hg ⊢
      rw [evalWithAnswerFn_bind]
      have hm := eval_bgsNodeMergeListM h pos ri owner (L - 1 - k) edgeOut 0 []
      have hnxtEq : evalWithAnswerFn h (bgsNodeMergeListM pos ri owner (L - 1 - k) 0 edgeOut []) =
          bgsOwnerLayer h pos ri owner L leaves (k + 1) := by
        rw [hm, hg.1]
        conv_rhs => unfold bgsOwnerLayer
        simp only [List.reverse_nil, List.nil_append, List.length_map, List.length_zipIdx]
        apply List.map_congr_left; intro j _; rw [Nat.zero_add]
      rw [hnxtEq]
      have hrec := ih (k + 1) (saved.getD 0 :: edges) (by omega)
      constructor
      · exact hrec.1
      · rw [hrec.2, hg.2]
        have hlenk := bgsOwnerLayer_len h pos ri owner L leaves hlen k (by omega)
        rw [List.range_succ, List.map_append, List.append_assoc]
        congr 1
        simp only [List.map_singleton, List.singleton_append]
        congr 1
        have hremEq : L - 1 - rem = k := by omega
        have hdEq : L - 1 - k = rem := by omega
        cases activeLeaf with
        | none => rfl
        | some al =>
          simp only [Option.map_some, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero, hlenk]
          rw [hremEq, hdEq]
          split_ifs <;> rfl

/-! ### Owner Verification Matches Owner Build -/

theorem eval_bgsVerifyOwnerClimbM (h : Hash) (pos ri owner L : Nat)
    (leaves : List Node) (hlen : leaves.length = 2 ^ L)
    (al : Nat) (hal : al < 2 ^ L) (eds : List Node) (ds : List Nat)
    (hds : ∀ d < L, ds.getD d 0 ≤ bgsRoundCap ri d)
    (heds : ∀ d < L, eds.getD d 0 =
      bgsGuardVal h pos ri owner d ((al / 2 ^ (L - 1 - d)) ^^^ 1) 0 (bgsRoundCap ri d - ds.getD d 0)
        ((bgsOwnerLayer h pos ri owner L leaves (L - 1 - d)).getD ((al / 2 ^ (L - 1 - d)) ^^^ 1) 0)) :
    ∀ rem k, k + rem = L →
      evalWithAnswerFn h (bgsVerifyOwnerClimbM pos ri owner L eds ds rem k (al / 2 ^ k)
        ((bgsOwnerLayer h pos ri owner L leaves k).getD (al / 2 ^ k) 0)) =
      (bgsOwnerLayer h pos ri owner L leaves L).getD 0 0 := by
  intro rem
  induction rem with
  | zero =>
    intro k hk
    have hkeq : k = L := by omega
    subst k
    have hdiv : al / 2 ^ L = 0 := Nat.div_eq_of_lt hal
    rw [hdiv]; rfl
  | succ rem ih =>
    intro k hk
    have hdLt : L - 1 - k < L := by omega
    have hsub : L - 1 - (L - 1 - k) = k := by omega
    have hed : ds.getD (L - 1 - k) 0 ≤ bgsRoundCap ri (L - 1 - k) := hds _ hdLt
    rw [bgsVerifyOwnerClimbM, evalWithAnswerFn_bind, eval_bgsGuardChainM,
      evalWithAnswerFn_bind, eval_bgsGuardChainM,
      evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hgSib : bgsGuardVal h pos ri owner (L - 1 - k) ((al / 2 ^ k) ^^^ 1)
        (bgsRoundCap ri (L - 1 - k) - ds.getD (L - 1 - k) 0) (ds.getD (L - 1 - k) 0)
        (eds.getD (L - 1 - k) 0) =
        bgsGuardVal h pos ri owner (L - 1 - k) ((al / 2 ^ k) ^^^ 1) 0 (bgsRoundCap ri (L - 1 - k))
          ((bgsOwnerLayer h pos ri owner L leaves k).getD ((al / 2 ^ k) ^^^ 1) 0) := by
      rw [heds _ hdLt, hsub]
      have hadd := bgsGuardVal_add h pos ri owner (L - 1 - k) ((al / 2 ^ k) ^^^ 1)
        (bgsRoundCap ri (L - 1 - k) - ds.getD (L - 1 - k) 0) (ds.getD (L - 1 - k) 0) 0
        ((bgsOwnerLayer h pos ri owner L leaves k).getD ((al / 2 ^ k) ^^^ 1) 0)
      rw [Nat.zero_add, Nat.sub_add_cancel hed] at hadd
      exact hadd
    rw [hgSib]
    have hdivStep : (al / 2 ^ k) / 2 = al / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hlenk := bgsOwnerLayer_len h pos ri owner L leaves hlen k (by omega)
    have hpowSplit : 2 ^ (L - k) = 2 ^ (L - (k + 1)) * 2 := by
      rw [← pow_succ, show L - (k + 1) + 1 = L - k by omega]
    have hpLt : al / 2 ^ (k + 1) < (bgsOwnerLayer h pos ri owner L leaves k).length / 2 := by
      rw [hlenk, hpowSplit, Nat.mul_div_left _ (by decide : 0 < 2)]
      rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (k + 1)), ← pow_add,
        show L - (k + 1) + (k + 1) = L by omega]; exact hal
    have hpairEq : (if (al / 2 ^ k) % 2 = 0 then
        bgsGuardVal h pos ri owner (L - 1 - k) (al / 2 ^ k) 0 (bgsRoundCap ri (L - 1 - k))
          ((bgsOwnerLayer h pos ri owner L leaves k).getD (al / 2 ^ k) 0)
        else
        bgsGuardVal h pos ri owner (L - 1 - k) ((al / 2 ^ k) ^^^ 1) 0 (bgsRoundCap ri (L - 1 - k))
          ((bgsOwnerLayer h pos ri owner L leaves k).getD ((al / 2 ^ k) ^^^ 1) 0)) =
        bgsGuardVal h pos ri owner (L - 1 - k) (2 * ((al / 2 ^ k) / 2)) 0 (bgsRoundCap ri (L - 1 - k))
          ((bgsOwnerLayer h pos ri owner L leaves k).getD (2 * ((al / 2 ^ k) / 2)) 0) ∧
        (if (al / 2 ^ k) % 2 = 0 then
        bgsGuardVal h pos ri owner (L - 1 - k) ((al / 2 ^ k) ^^^ 1) 0 (bgsRoundCap ri (L - 1 - k))
          ((bgsOwnerLayer h pos ri owner L leaves k).getD ((al / 2 ^ k) ^^^ 1) 0)
        else
        bgsGuardVal h pos ri owner (L - 1 - k) (al / 2 ^ k) 0 (bgsRoundCap ri (L - 1 - k))
          ((bgsOwnerLayer h pos ri owner L leaves k).getD (al / 2 ^ k) 0)) =
        bgsGuardVal h pos ri owner (L - 1 - k) (2 * ((al / 2 ^ k) / 2) + 1) 0 (bgsRoundCap ri (L - 1 - k))
          ((bgsOwnerLayer h pos ri owner L leaves k).getD (2 * ((al / 2 ^ k) / 2) + 1) 0) := by
      set idx := al / 2 ^ k
      by_cases h0 : idx % 2 = 0
      · rw [if_pos h0, if_pos h0, nat_xor_one, if_pos h0, show 2 * (idx / 2) = idx by omega]
        exact ⟨rfl, rfl⟩
      · have hodd1 : 2 * (idx / 2) = idx - 1 := by omega
        have hodd2 : idx - 1 + 1 = idx := by omega
        rw [if_neg h0, if_neg h0, nat_xor_one, if_neg h0, hodd1, hodd2]
        exact ⟨rfl, rfl⟩
    rw [hpairEq.1, hpairEq.2, hdivStep]
    have hnxt : (if ri = 0 ∧ L - 1 - k = 0 then
          merkleNodeOf (h (wireBgsNode pos ri owner (L - 1 - k) (al / 2 ^ (k + 1))
            (bgsGuardVal h pos ri owner (L - 1 - k) (2 * (al / 2 ^ (k + 1))) 0 (bgsRoundCap ri (L - 1 - k))
              ((bgsOwnerLayer h pos ri owner L leaves k).getD (2 * (al / 2 ^ (k + 1))) 0))
            (bgsGuardVal h pos ri owner (L - 1 - k) (2 * (al / 2 ^ (k + 1)) + 1) 0 (bgsRoundCap ri (L - 1 - k))
              ((bgsOwnerLayer h pos ri owner L leaves k).getD (2 * (al / 2 ^ (k + 1)) + 1) 0))))
        else chainNodeOf (h (wireBgsNode pos ri owner (L - 1 - k) (al / 2 ^ (k + 1))
            (bgsGuardVal h pos ri owner (L - 1 - k) (2 * (al / 2 ^ (k + 1))) 0 (bgsRoundCap ri (L - 1 - k))
              ((bgsOwnerLayer h pos ri owner L leaves k).getD (2 * (al / 2 ^ (k + 1))) 0))
            (bgsGuardVal h pos ri owner (L - 1 - k) (2 * (al / 2 ^ (k + 1)) + 1) 0 (bgsRoundCap ri (L - 1 - k))
              ((bgsOwnerLayer h pos ri owner L leaves k).getD (2 * (al / 2 ^ (k + 1)) + 1) 0))))) =
        (bgsOwnerLayer h pos ri owner L leaves (k + 1)).getD (al / 2 ^ (k + 1)) 0 := by
      conv_rhs => unfold bgsOwnerLayer; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hpLt]
      simp only [Option.map_some, Option.getD_some]
      have h2p0 : 2 * (al / 2 ^ (k + 1)) < (bgsOwnerLayer h pos ri owner L leaves k).length := by
        have hmul := Nat.mul_div_le (bgsOwnerLayer h pos ri owner L leaves k).length 2
        omega
      have h2p1 : 2 * (al / 2 ^ (k + 1)) + 1 < (bgsOwnerLayer h pos ri owner L leaves k).length := by
        have hmul := Nat.mul_div_le (bgsOwnerLayer h pos ri owner L leaves k).length 2
        omega
      have hgd : ∀ m (hm : m < (bgsOwnerLayer h pos ri owner L leaves k).length),
          ((bgsOwnerLayer h pos ri owner L leaves k).zipIdx.map fun (nd, j) =>
            bgsGuardVal h pos ri owner (L - 1 - k) j 0 (bgsRoundCap ri (L - 1 - k)) nd).getD m 0 =
          bgsGuardVal h pos ri owner (L - 1 - k) m 0 (bgsRoundCap ri (L - 1 - k))
            ((bgsOwnerLayer h pos ri owner L leaves k).getD m 0) := by
        intro m hm
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
        simp
      rw [hgd _ h2p0, hgd _ h2p1]
    rw [hnxt]
    exact ih (k + 1) (by omega)

/-! ### Canonical Round Roots & Full BGS-CC FTS Theorem -/

def bgsRoundRoots (h : Hash) (skSeed : BitVec 128) (pos : Nat) : Nat → List Node
  | 0 => (List.range 256).map fun ow =>
      let leaves := (List.range 4).map fun lf => bgsR11Leaf h skSeed pos ow lf
      (bgsOwnerLayer h pos 11 ow 2 leaves 2).getD 0 0
  | step + 1 =>
      let ri := 10 - step
      let nOw := if ri = 0 then 16 else 256
      let prev := bgsRoundRoots h skSeed pos step
      (List.range nOw).map fun ow =>
        let leaves := (List.range 16).map fun lf =>
          chainNodeOf (h (wireBgsLeafGL pos ri ow lf (prev.getD ((ow % 16) * 16 + lf) 0)))
        (bgsOwnerLayer h pos ri ow 4 leaves 4).getD 0 0

/-- Canonical Merkle level `k` (`k = 0..3`) of the 16 top-level BGS owner roots. -/
def bgsTopLevel (h : Hash) (skSeed : BitVec 128) (pos : Nat) : Nat → List Node
  | 0 => bgsRoundRoots h skSeed pos 11
  | k + 1 =>
      let prev := bgsTopLevel h skSeed pos k
      (List.range (prev.length / 2)).map fun p =>
        merkleNodeOf (h (wireBgsMerkle pos k p (prev.getD (2 * p) 0) (prev.getD (2 * p + 1) 0)))

def bgsTopPair (h : Hash) (skSeed : BitVec 128) (pos : Nat) : Node × Node :=
  let top2 := bgsTopLevel h skSeed pos 3
  (top2.getD 0 0, top2.getD 1 0)

theorem bgsRoundRoots_len (h : Hash) (skSeed : BitVec 128) (pos : Nat) {s : Nat} (hs : s ≤ 11) :
    (bgsRoundRoots h skSeed pos s).length = if s = 11 then 16 else 256 := by
  cases s with
  | zero => simp [bgsRoundRoots]
  | succ s =>
    simp only [bgsRoundRoots, List.length_map, List.length_range]
    split_ifs <;> omega

theorem bgsTopLevel_len (h : Hash) (skSeed : BitVec 128) (pos : Nat) :
    ∀ k ≤ 3, (bgsTopLevel h skSeed pos k).length = 2 ^ (4 - k) := by
  intro k
  induction k with
  | zero => intro _; simp [bgsTopLevel, bgsRoundRoots_len h skSeed pos le_rfl]
  | succ k ih =>
    intro hk
    simp only [bgsTopLevel, List.length_map, List.length_range, ih (by omega)]
    rw [show 4 - k = (4 - (k + 1)) + 1 by omega, pow_succ]; omega

private theorem bgsTopLevel_inMerkle (h : Hash) (skSeed : BitVec 128) (pos : Nat) :
    ∀ k ≤ 3, ∀ x ∈ bgsTopLevel h skSeed pos k, InMerkle x := by
  intro k
  induction k with
  | zero =>
    intro _ x hx
    simp only [bgsTopLevel, bgsRoundRoots, List.mem_map] at hx
    rcases hx with ⟨ow, _, rfl⟩
    let lvs := (List.range 16).map fun lf =>
      chainNodeOf (h (wireBgsLeafGL pos 0 ow lf ((bgsRoundRoots h skSeed pos 10).getD ((ow % 16) * 16 + lf) 0)))
    have hlen : (bgsOwnerLayer h pos 0 ow 4 lvs 4).length = 1 :=
      bgsOwnerLayer_len h pos 0 ow 4 lvs (by simp [lvs]) 4 le_rfl
    have hmem : (bgsOwnerLayer h pos 0 ow 4 lvs 4).getD 0 0 ∈ bgsOwnerLayer h pos 0 ow 4 lvs 4 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    exact bgsOwnerLayer_top_inMerkle h pos ow 4 lvs (by decide) _ hmem
  | succ k _ =>
    intro _ x hx
    simp only [bgsTopLevel, List.mem_map] at hx
    rcases hx with ⟨p, _, rfl⟩
    exact inMerkle_merkleNodeOf _

private theorem eval_bgsMerklePairM (h : Hash) (pos k : Nat) :
    ∀ (xs : List Node) (p : Nat) (acc : List Node),
      evalWithAnswerFn h (bgsMerklePairM pos k p xs acc) =
        acc.reverse ++ (List.range (xs.length / 2)).map fun j =>
          merkleNodeOf (h (wireBgsMerkle pos k (p + j) (xs.getD (2 * j) 0) (xs.getD (2 * j + 1) 0))) := by
  intro xs
  induction xs using List.twoStepInduction with
  | nil => intro p acc; simp [bgsMerklePairM]
  | singleton x => intro p acc; simp [bgsMerklePairM]
  | cons_cons l r rest ih =>
    intro p acc
    rw [bgsMerklePairM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    congr 1
    rw [show (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 by omega, list_range_succ_zero, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ ?_
    · rfl
    · apply List.map_congr_left; intro j _
      dsimp only [Function.comp_def]
      rw [show p + 1 + j = p + (j + 1) by omega,
        show 2 * (j + 1) = (2 * j) + 2 by omega,
        show (2 * j + 2) + 1 = (2 * j + 1) + 2 by omega,
        getD_cons_cons, getD_cons_cons]

private theorem eval_bgsMerkleReduceM (h : Hash) (skSeed : BitVec 128) (pos u : Nat) :
    ∀ rem k auth, k + rem = 3 →
      let res := evalWithAnswerFn h (bgsMerkleReduceM pos rem k (u / 2 ^ k) (bgsTopLevel h skSeed pos k) auth)
      res.1 = bgsTopLevel h skSeed pos 3 ∧
      res.2 = auth.reverse ++ (List.range rem).map fun j =>
        (bgsTopLevel h skSeed pos (k + j)).getD ((u / 2 ^ (k + j)) ^^^ 1) 0 := by
  intro rem
  induction rem with
  | zero =>
    intro k auth hk
    have hkeq : k = 3 := by omega
    subst hkeq
    simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro k auth hk
    rw [bgsMerkleReduceM, evalWithAnswerFn_bind, eval_bgsMerklePairM]
    have hnxt : ([] : List Node).reverse ++ (List.range ((bgsTopLevel h skSeed pos k).length / 2)).map (fun j =>
        merkleNodeOf (h (wireBgsMerkle pos k (0 + j)
          ((bgsTopLevel h skSeed pos k).getD (2 * j) 0)
          ((bgsTopLevel h skSeed pos k).getD (2 * j + 1) 0)))) =
        bgsTopLevel h skSeed pos (k + 1) := by
      conv_rhs => unfold bgsTopLevel
      simp only [List.reverse_nil, List.nil_append]
      apply List.map_congr_left; intro j _; rw [Nat.zero_add]
    rw [hnxt, show (u / 2 ^ k) / 2 = u / 2 ^ (k + 1) by rw [Nat.div_div_eq_div_mul, pow_succ]]
    have hrec := ih (k + 1) ((bgsTopLevel h skSeed pos k).getD ((u / 2 ^ k) ^^^ 1) 0 :: auth) (by omega)
    constructor
    · exact hrec.1
    · rw [hrec.2]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      rw [list_range_succ_zero, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (by simp) ?_
      apply List.map_congr_left; intro j _
      dsimp only [Function.comp_def]
      rw [show k + 1 + j = k + (j + 1) by omega]

private theorem eval_bgsVerifyMerkleM (h : Hash) (skSeed : BitVec 128) (pos u : Nat) (hu : u < 16) :
    ∀ rem k auth, k + rem = 3 → auth.length = rem →
      (∀ j < rem, auth.getD j 0 = (bgsTopLevel h skSeed pos (k + j)).getD ((u / 2 ^ (k + j)) ^^^ 1) 0) →
      evalWithAnswerFn h (bgsVerifyMerkleM pos k (u / 2 ^ k) auth
        ((bgsTopLevel h skSeed pos k).getD (u / 2 ^ k) 0)) =
      (bgsTopLevel h skSeed pos 3).getD (u / 8) 0 := by
  intro rem
  induction rem with
  | zero =>
    intro k auth hk hlen _
    have hkeq : k = 3 := by omega
    subst hkeq
    cases auth with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro k auth hk hlen hauth
    cases auth with
    | nil => simp at hlen
    | cons sib rest =>
      rw [bgsVerifyMerkleM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have hsib : sib = (bgsTopLevel h skSeed pos k).getD ((u / 2 ^ k) ^^^ 1) 0 := by
        simpa using hauth 0 (by omega)
      rw [hsib]
      have hdivStep : (u / 2 ^ k) / 2 = u / 2 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have hlenk := bgsTopLevel_len h skSeed pos k (by omega)
      have hpowSplit : 2 ^ (4 - k) = 2 ^ (4 - (k + 1)) * 2 := by
        rw [← pow_succ, show 4 - (k + 1) + 1 = 4 - k by omega]
      have hpLt : u / 2 ^ (k + 1) < (bgsTopLevel h skSeed pos k).length / 2 := by
        rw [hlenk, hpowSplit, Nat.mul_div_left _ (by decide : 0 < 2)]
        rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (k + 1)), ← pow_add,
          show 4 - (k + 1) + (k + 1) = 4 by omega]; exact hu
      have hstep : merkleNodeOf (h (wireBgsMerkle pos k ((u / 2 ^ k) / 2)
          (if (u / 2 ^ k) % 2 = 0 then (bgsTopLevel h skSeed pos k).getD (u / 2 ^ k) 0
           else (bgsTopLevel h skSeed pos k).getD ((u / 2 ^ k) ^^^ 1) 0)
          (if (u / 2 ^ k) % 2 = 0 then (bgsTopLevel h skSeed pos k).getD ((u / 2 ^ k) ^^^ 1) 0
           else (bgsTopLevel h skSeed pos k).getD (u / 2 ^ k) 0))) =
          (bgsTopLevel h skSeed pos (k + 1)).getD (u / 2 ^ (k + 1)) 0 := by
        set idx := u / 2 ^ k
        have hdivIdx : idx / 2 = u / 2 ^ (k + 1) := hdivStep
        conv_rhs => rw [bgsTopLevel, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hpLt]
        simp only [Option.map_some, Option.getD_some]
        rw [hdivIdx]
        by_cases h0 : idx % 2 = 0
        · have h2e : 2 * (u / 2 ^ (k + 1)) = idx := by rw [← hdivIdx]; omega
          rw [if_pos h0, if_pos h0, nat_xor_one, if_pos h0, h2e]
        · have h2o : 2 * (u / 2 ^ (k + 1)) = idx - 1 := by rw [← hdivIdx]; omega
          rw [if_neg h0, if_neg h0, nat_xor_one, if_neg h0, h2o, show idx - 1 + 1 = idx by omega]
      rw [hstep, hdivStep]
      exact ih (k + 1) rest (by omega) (by simp at hlen; omega) (fun j hj => by
        have h := hauth (j + 1) (by omega)
        rw [show k + (j + 1) = k + 1 + j by omega] at h; exact h)

/-! ### Round-Level Owner-List Evaluation & Main `bgsSignFtsM` / `bgsVerifyFtsM` Theorem -/

theorem gd_roundDigits_le (gd : GoodDigest) (ri : Nat) :
    ∀ d < bgsRoundL ri, (gd.roundDigits ri).getD d 0 ≤ bgsRoundCap ri d := by
  intro d hd
  by_cases h0 : ri = 0
  · subst h0; have hd4 : d < 4 := hd
    exact BgsCode.r0Digit_le gd.rk0 ⟨d, hd4⟩
  · by_cases h11 : ri = 11
    · subst h11; have hd2 : d < 2 := hd
      exact BgsCode.rLDigit_le gd.rk11 ⟨d, by omega⟩
    · have hd4 : d < 4 := by unfold bgsRoundL at hd; simp [h11] at hd; exact hd
      unfold GoodDigest.roundDigits bgsRoundCap
      simp only [h0, h11, ↓reduceIte]
      by_cases hr : ri - 1 < 10
      · rw [dif_pos hr]; exact BgsCode.rMDigit_le (gd.rkM ⟨ri - 1, hr⟩) ⟨d, hd4⟩
      · rw [dif_neg hr]; simp

theorem gd_round11_d2_le (gd : GoodDigest) :
    (gd.roundDigits 11).getD 2 0 ≤ capL 2 :=
  BgsCode.rLDigit_le gd.rk11 ⟨2, by decide⟩

def bgsRoundLeavesOf (h : Hash) (skSeed : BitVec 128) (pos ri ow : Nat) : List Node :=
  if ri = 11 then (List.range 4).map fun lf => bgsR11Leaf h skSeed pos ow lf
  else (List.range 16).map fun lf =>
    chainNodeOf (h (wireBgsLeafGL pos ri ow lf ((bgsRoundRoots h skSeed pos (11 - ri - 1)).getD ((ow % 16) * 16 + lf) 0)))

private theorem bgsRoundLeavesOf_len (h : Hash) (skSeed : BitVec 128) (pos ri ow : Nat) :
    (bgsRoundLeavesOf h skSeed pos ri ow).length = 2 ^ bgsRoundL ri := by
  unfold bgsRoundLeavesOf bgsRoundL; split_ifs <;> simp

private theorem bgsRoundLeavesOf_inChain (h : Hash) (skSeed : BitVec 128) (pos ri ow : Nat) :
    ∀ x ∈ bgsRoundLeavesOf h skSeed pos ri ow, InChain x := by
  unfold bgsRoundLeavesOf; split_ifs with h11
  · intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨lf, _, rfl⟩
    exact bgsGuardVal_end_inChain h pos 11 ow 2 lf (capL 2) 0 _ (by decide) (by decide)
  · intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨lf, _, rfl⟩
    exact inChain_chainNodeOf _

private theorem eval_bgsBuildOwnerM_11 (h : Hash) (skSeed : BitVec 128) (pos ow : Nat)
    (activeLeaf : Option Nat) (digs : List Nat)
    (hd2 : digs.getD 2 0 ≤ capL 2) (hdigs : ∀ d < 2, digs.getD d 0 ≤ bgsRoundCap 11 d) :
    let res := evalWithAnswerFn h (bgsBuildOwnerM skSeed pos 11 ow [] activeLeaf digs)
    let leaves := bgsRoundLeavesOf h skSeed pos 11 ow
    res.1 = (bgsOwnerLayer h pos 11 ow 2 leaves 2).getD 0 0 ∧
    res.2.1 = (match activeLeaf with
      | some lf => if lf < 4 then some (bgsGuardVal h pos 11 ow 2 lf 0 (capL 2 - digs.getD 2 0) (bgsR11Seed h skSeed pos ow lf)) else none
      | none => none) ∧
    res.2.2 = (List.range 2).map (fun d =>
      match activeLeaf with
      | some al =>
        let kk := 1 - d
        let s := (al / 2 ^ kk) ^^^ 1
        if s < 2 ^ (2 - kk) then
          bgsGuardVal h pos 11 ow d s 0 (bgsRoundCap 11 d - digs.getD d 0)
            ((bgsOwnerLayer h pos 11 ow 2 leaves kk).getD s 0)
        else 0
      | none => 0) := by
  unfold bgsBuildOwnerM; dsimp only
  have hL11 : bgsRoundL 11 = 2 := rfl
  rw [hL11, if_pos rfl, evalWithAnswerFn_bind]
  have hlv := eval_bgsRound11LeavesM h skSeed pos ow activeLeaf (digs.getD 2 0) hd2 2 [] none le_rfl
  cases hl : evalWithAnswerFn h (bgsRound11LeavesM skSeed pos ow activeLeaf (digs.getD 2 0) 2 [] none) with
  | mk cur outGuard =>
    dsimp only at hlv; rw [hl] at hlv; simp only [] at hlv ⊢
    have hcur : cur = bgsRoundLeavesOf h skSeed pos 11 ow := by
      rw [hlv.1]; simp [bgsRoundLeavesOf]
    rw [hcur, evalWithAnswerFn_bind]
    have hcl := eval_bgsClimbOwnerM h pos 11 ow 2 (bgsRoundLeavesOf h skSeed pos 11 ow)
      (bgsRoundLeavesOf_len h skSeed pos 11 ow) activeLeaf digs hdigs 2 0 [] rfl
    dsimp only at hcl
    rw [bgsOwnerLayer_zero] at hcl
    cases hc : evalWithAnswerFn h (bgsClimbOwnerM pos 11 ow 2 activeLeaf digs 2 0
        (bgsRoundLeavesOf h skSeed pos 11 ow) []) with
    | mk top outEdges =>
      rw [hc] at hcl; simp only [] at hcl ⊢
      rw [evalWithAnswerFn_pure]
      refine ⟨by rw [hcl.1], ?_, by simpa using hcl.2⟩
      rw [hlv.2]
      cases activeLeaf <;> simp

private theorem eval_bgsBuildOwnerM_gl (h : Hash) (skSeed : BitVec 128) (pos ri ow : Nat)
    (hri : ri < 11) (activeLeaf : Option Nat) (digs : List Nat)
    (hdigs : ∀ d < 4, digs.getD d 0 ≤ bgsRoundCap ri d) :
    let prev := bgsRoundRoots h skSeed pos (11 - ri - 1)
    let res := evalWithAnswerFn h (bgsBuildOwnerM skSeed pos ri ow prev activeLeaf digs)
    let leaves := bgsRoundLeavesOf h skSeed pos ri ow
    res.1 = (bgsOwnerLayer h pos ri ow 4 leaves 4).getD 0 0 ∧
    res.2.1 = none ∧
    res.2.2 = (List.range 4).map (fun d =>
      match activeLeaf with
      | some al =>
        let kk := 3 - d
        let s := (al / 2 ^ kk) ^^^ 1
        if s < 2 ^ (4 - kk) then
          bgsGuardVal h pos ri ow d s 0 (bgsRoundCap ri d - digs.getD d 0)
            ((bgsOwnerLayer h pos ri ow 4 leaves kk).getD s 0)
        else 0
      | none => 0) := by
  have hne11 : ri ≠ 11 := by omega
  have hL : bgsRoundL ri = 4 := by unfold bgsRoundL; simp [hne11]
  unfold bgsBuildOwnerM; dsimp only
  rw [hL, if_neg hne11, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  have hlv := eval_bgsRoundGLLeavesM h pos ri ow (bgsRoundRoots h skSeed pos (11 - ri - 1)) 16 [] le_rfl
  have hcur : evalWithAnswerFn h (bgsRoundGLLeavesM pos ri ow (bgsRoundRoots h skSeed pos (11 - ri - 1)) 16 []) =
      bgsRoundLeavesOf h skSeed pos ri ow := by
    rw [hlv]
    simp only [List.reverse_nil, List.nil_append]
    unfold bgsRoundLeavesOf; rw [if_neg hne11]
    apply List.map_congr_left; intro j _
    rw [Nat.sub_self, Nat.zero_add]
  rw [hcur]
  simp only []
  rw [evalWithAnswerFn_bind]
  have hcl := eval_bgsClimbOwnerM h pos ri ow 4 (bgsRoundLeavesOf h skSeed pos ri ow)
    (by rw [bgsRoundLeavesOf_len, hL]) activeLeaf digs hdigs 4 0 [] rfl
  dsimp only at hcl
  rw [bgsOwnerLayer_zero] at hcl
  cases hc : evalWithAnswerFn h (bgsClimbOwnerM pos ri ow 4 activeLeaf digs 4 0
      (bgsRoundLeavesOf h skSeed pos ri ow) []) with
  | mk top outEdges =>
    rw [hc] at hcl; simp only [] at hcl ⊢
    rw [evalWithAnswerFn_pure]
    exact ⟨by rw [hcl.1], rfl, by simpa only [List.append_nil] using hcl.2⟩

private theorem eval_bgsBuildRoundOwnersM_11 (h : Hash) (skSeed : BitVec 128) (pos openOw targetLf : Nat)
    (hop : openOw < 256) (hlf : targetLf < 4) (digs : List Nat)
    (hd2 : digs.getD 2 0 ≤ capL 2) (hdigs : ∀ d < 2, digs.getD d 0 ≤ bgsRoundCap 11 d) :
    ∀ rem roots gdAcc edsAcc, rem ≤ 256 →
      let res := evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed pos 11 256 openOw targetLf [] digs rem roots gdAcc edsAcc)
      res.1 = roots.reverse ++ (List.range rem).map (fun j =>
        let ow := (256 - rem) + j
        (bgsOwnerLayer h pos 11 ow 2 (bgsRoundLeavesOf h skSeed pos 11 ow) 2).getD 0 0) ∧
      res.2.1 = (if 256 - rem ≤ openOw then
        some (bgsGuardVal h pos 11 openOw 2 targetLf 0 (capL 2 - digs.getD 2 0) (bgsR11Seed h skSeed pos openOw targetLf))
        else gdAcc) ∧
      res.2.2 = (if 256 - rem ≤ openOw then
        (List.range 2).map (fun d =>
          let kk := 1 - d
          let s := (targetLf / 2 ^ kk) ^^^ 1
          if s < 2 ^ (2 - kk) then
            bgsGuardVal h pos 11 openOw d s 0 (bgsRoundCap 11 d - digs.getD d 0)
              ((bgsOwnerLayer h pos 11 openOw 2 (bgsRoundLeavesOf h skSeed pos 11 openOw) kk).getD s 0)
          else 0)
        else edsAcc) := by
  intro rem
  induction rem with
  | zero =>
    intro roots gdAcc edsAcc _
    simp only [bgsBuildRoundOwnersM, evalWithAnswerFn_pure, List.range_zero, List.map_nil,
      List.append_nil, Nat.sub_zero, show ¬ (256 ≤ openOw) by omega, ↓reduceIte, and_self]
  | succ rem ih =>
    intro roots gdAcc edsAcc hrem
    rw [bgsBuildRoundOwnersM, evalWithAnswerFn_bind]
    let ow := 256 - (rem + 1)
    let act := if ow = openOw then some targetLf else none
    have ho := eval_bgsBuildOwnerM_11 h skSeed pos ow act digs hd2 hdigs
    cases hb : evalWithAnswerFn h (bgsBuildOwnerM skSeed pos 11 ow [] act digs) with
    | mk rt pr =>
      rcases pr with ⟨owGd, owEds⟩
      dsimp only at ho; rw [hb] at ho; simp only [] at ho ⊢
      have hrec := ih (rt :: roots) (if ow = openOw then owGd else gdAcc) (if ow = openOw then owEds else edsAcc) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [hrec.1, ho.1]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        congr 1
        rw [list_range_succ_zero, List.map_cons, List.map_map]
        refine congrArg₂ List.cons (by simp [ow]) ?_
        apply List.map_congr_left; intro j _
        dsimp only [Function.comp_def]; rw [show 256 - rem + j = 256 - (rem + 1) + (j + 1) by omega]
      · rw [hrec.2.1]
        by_cases hhi : 256 - rem ≤ openOw
        · rw [if_pos hhi, if_pos (by omega)]
        · rw [if_neg hhi]
          by_cases heq : ow = openOw
          · rw [if_pos heq, if_pos (by dsimp only [ow] at heq; omega), ho.2.1]
            simp only [act, heq, ↓reduceIte, hlf]
          · rw [if_neg heq, if_neg (by dsimp only [ow] at heq; omega)]
      · rw [hrec.2.2]
        by_cases hhi : 256 - rem ≤ openOw
        · rw [if_pos hhi, if_pos (by omega)]
        · rw [if_neg hhi]
          by_cases heq : ow = openOw
          · rw [if_pos heq, if_pos (by dsimp only [ow] at heq; omega), ho.2.2]
            simp only [act, heq, ↓reduceIte]
          · rw [if_neg heq, if_neg (by dsimp only [ow] at heq; omega)]

private theorem eval_bgsBuildRoundOwnersM_gl (h : Hash) (skSeed : BitVec 128)
    (pos ri nOw openOw targetLf : Nat) (hri : ri < 11) (hop : openOw < nOw)
    (digs : List Nat) (hdigs : ∀ d < 4, digs.getD d 0 ≤ bgsRoundCap ri d) :
    ∀ rem roots gdAcc edsAcc, rem ≤ nOw →
      let prev := bgsRoundRoots h skSeed pos (11 - ri - 1)
      let res := evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed pos ri nOw openOw targetLf prev digs rem roots gdAcc edsAcc)
      res.1 = roots.reverse ++ (List.range rem).map (fun j =>
        let ow := (nOw - rem) + j
        (bgsOwnerLayer h pos ri ow 4 (bgsRoundLeavesOf h skSeed pos ri ow) 4).getD 0 0) ∧
      res.2.2 = (if nOw - rem ≤ openOw then
        (List.range 4).map (fun d =>
          let kk := 3 - d
          let s := (targetLf / 2 ^ kk) ^^^ 1
          if s < 2 ^ (4 - kk) then
            bgsGuardVal h pos ri openOw d s 0 (bgsRoundCap ri d - digs.getD d 0)
              ((bgsOwnerLayer h pos ri openOw 4 (bgsRoundLeavesOf h skSeed pos ri openOw) kk).getD s 0)
          else 0)
        else edsAcc) := by
  intro rem
  induction rem with
  | zero =>
    intro roots gdAcc edsAcc _
    simp only [bgsBuildRoundOwnersM, evalWithAnswerFn_pure, List.range_zero, List.map_nil,
      List.append_nil, Nat.sub_zero, show ¬ (nOw ≤ openOw) by omega, ↓reduceIte, and_self]
  | succ rem ih =>
    intro roots gdAcc edsAcc hrem
    dsimp only
    rw [bgsBuildRoundOwnersM, evalWithAnswerFn_bind]
    let ow := nOw - (rem + 1)
    let act := if ow = openOw then some targetLf else none
    have ho := eval_bgsBuildOwnerM_gl h skSeed pos ri ow hri act digs hdigs
    cases hb : evalWithAnswerFn h (bgsBuildOwnerM skSeed pos ri ow (bgsRoundRoots h skSeed pos (11 - ri - 1)) act digs) with
    | mk rt pr =>
      rcases pr with ⟨owGd, owEds⟩
      dsimp only at ho; rw [hb] at ho; simp only [] at ho ⊢
      have hrec := ih (rt :: roots) (if ow = openOw then owGd else gdAcc) (if ow = openOw then owEds else edsAcc) (by omega)
      constructor
      · rw [hrec.1, ho.1]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        congr 1
        rw [list_range_succ_zero, List.map_cons, List.map_map]
        refine congrArg₂ List.cons (by simp [ow]) ?_
        apply List.map_congr_left; intro j _
        dsimp only [Function.comp_def]; rw [show nOw - rem + j = nOw - (rem + 1) + (j + 1) by omega]
      · rw [hrec.2]
        by_cases hhi : nOw - rem ≤ openOw
        · rw [if_pos hhi, if_pos (by omega)]
        · rw [if_neg hhi]
          by_cases heq : ow = openOw
          · rw [if_pos heq, if_pos (by dsimp only [ow] at heq; omega), ho.2.2]
            simp only [act, heq, ↓reduceIte]
          · rw [if_neg heq, if_neg (by dsimp only [ow] at heq; omega)]

/-- Canonical per-round BGS edge list of length `bgsRoundL ri` (`4` for `ri < 11`, `2` for `ri = 11`). -/
def bgsCanonEdges (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) (ri : Nat) : List Node :=
  let L := bgsRoundL ri
  let ow := gd.owner ri
  let lf := gd.leaf ri
  let ds := gd.roundDigits ri
  (List.range L).map fun d =>
    let kk := L - 1 - d
    let s := (lf / 2 ^ kk) ^^^ 1
    if s < 2 ^ (L - kk) then
      bgsGuardVal h gd.posNat ri ow d s 0 (bgsRoundCap ri d - ds.getD d 0)
        ((bgsOwnerLayer h gd.posNat ri ow L (bgsRoundLeavesOf h skSeed gd.posNat ri ow) kk).getD s 0)
    else 0

private theorem bgsCanonEdges_len (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) (ri : Nat) :
    (bgsCanonEdges h skSeed gd ri).length = bgsRoundL ri := by
  simp [bgsCanonEdges]

private theorem bgsCanonEdges_inChain (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) (ri : Nat) :
    ∀ x ∈ bgsCanonEdges h skSeed gd ri, InChain x := by
  intro x hx
  unfold bgsCanonEdges at hx
  simp only [List.mem_map, List.mem_range] at hx
  rcases hx with ⟨d, hd, rfl⟩
  split_ifs with hs
  · have hne : ¬ (ri = 11 ∧ d = 2) := by
      unfold bgsRoundL at hd; split_ifs at hd <;> omega
    apply bgsGuardVal_inChain h _ _ _ _ _ hne
    have hlenk := bgsOwnerLayer_len h gd.posNat ri (gd.owner ri) (bgsRoundL ri)
      (bgsRoundLeavesOf h skSeed gd.posNat ri (gd.owner ri))
      (bgsRoundLeavesOf_len h skSeed gd.posNat ri (gd.owner ri)) (bgsRoundL ri - 1 - d) (by omega)
    have hmem : (bgsOwnerLayer h gd.posNat ri (gd.owner ri) (bgsRoundL ri)
        (bgsRoundLeavesOf h skSeed gd.posNat ri (gd.owner ri)) (bgsRoundL ri - 1 - d)).getD
          ((gd.leaf ri / 2 ^ (bgsRoundL ri - 1 - d)) ^^^ 1) 0 ∈
        bgsOwnerLayer h gd.posNat ri (gd.owner ri) (bgsRoundL ri)
          (bgsRoundLeavesOf h skSeed gd.posNat ri (gd.owner ri)) (bgsRoundL ri - 1 - d) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    exact bgsOwnerLayer_inChain h gd.posNat ri (gd.owner ri) (bgsRoundL ri)
      (bgsRoundLeavesOf h skSeed gd.posNat ri (gd.owner ri))
      (bgsRoundLeavesOf_inChain h skSeed gd.posNat ri (gd.owner ri))
      (bgsRoundL ri - 1 - d) (Or.inr (by unfold bgsRoundL at hd ⊢; split_ifs at hd ⊢ <;> omega)) _ hmem
  · unfold InChain CHAIN_RADIX HI_A LO_C; decide

theorem gd_owner_lt (gd : GoodDigest) (ri : Nat) :
    gd.owner ri < if ri = 0 then 16 else 256 := by
  unfold GoodDigest.owner
  cases ri with
  | zero => exact gd.uInit.isLt
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, bgsOwnerOf]
    split_ifs with hr
    · have hl := (gd.leaves0 ⟨r, hr⟩).isLt; unfold BGS_U at hl
      have hmod : bgsOwnerOf gd.uInit gd.leaves0 r % 16 < 16 := Nat.mod_lt _ (by decide)
      omega
    · decide

theorem gd_leaf_lt (gd : GoodDigest) (ri : Nat) :
    gd.leaf ri < 2 ^ bgsRoundL ri := by
  unfold GoodDigest.leaf bgsRoundL
  by_cases h11 : ri = 11
  · subst h11; simp only [show ¬ ((11 : Nat) < 11) by decide, ↓reduceDIte, ↓reduceIte]
    exact gd.leaf11.isLt
  · simp only [h11, ↓reduceIte]
    by_cases hr : ri < 11
    · rw [dif_pos hr]; have := (gd.leaves0 ⟨ri, hr⟩).isLt; unfold BGS_U at this; omega
    · rw [dif_neg hr]; decide

theorem gd_owner_succ (gd : GoodDigest) {ri : Nat} (hri : ri < 11) :
    (gd.owner ri % 16) * 16 + gd.leaf ri = gd.owner (ri + 1) := by
  unfold GoodDigest.owner GoodDigest.leaf
  conv_rhs => unfold bgsOwnerOf
  rw [dif_pos hri, dif_pos hri]

private theorem eval_bgsBuildMiddleRoundsM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem edgesAcc, rem ≤ 10 →
      let res := evalWithAnswerFn h
        (bgsBuildMiddleRoundsM skSeed gd rem (bgsRoundRoots h skSeed gd.posNat (10 - rem)) edgesAcc)
      res.1 = bgsRoundRoots h skSeed gd.posNat 10 ∧
      res.2 = ((List.range rem).flatMap fun j => bgsCanonEdges h skSeed gd (j + 1)) ++ edgesAcc := by
  intro rem
  induction rem with
  | zero => intro edgesAcc _; simp [bgsBuildMiddleRoundsM]
  | succ rem ih =>
    intro edgesAcc hrem
    have hriLt : rem + 1 < 11 := by omega
    have hop : gd.owner (rem + 1) < 256 := by simpa using gd_owner_lt gd (rem + 1)
    have hdigs : ∀ d < 4, (gd.roundDigits (rem + 1)).getD d 0 ≤ bgsRoundCap (rem + 1) d := by
      intro d hd; exact gd_roundDigits_le gd (rem + 1) d (by unfold bgsRoundL; simp [show rem + 1 ≠ 11 by omega]; exact hd)
    rw [bgsBuildMiddleRoundsM, evalWithAnswerFn_bind]
    have hstepEq : 11 - (rem + 1) - 1 = 10 - (rem + 1) := by omega
    have hro := eval_bgsBuildRoundOwnersM_gl h skSeed gd.posNat (rem + 1) 256
      (gd.owner (rem + 1)) (gd.leaf (rem + 1)) hriLt hop (gd.roundDigits (rem + 1)) hdigs 256 [] none [] le_rfl
    rw [hstepEq] at hro
    cases hbo : evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed gd.posNat (rem + 1) 256
        (gd.owner (rem + 1)) (gd.leaf (rem + 1)) (bgsRoundRoots h skSeed gd.posNat (10 - (rem + 1)))
        (gd.roundDigits (rem + 1)) 256 [] none []) with
    | mk curRoots pr =>
      rcases pr with ⟨_, eds⟩
      dsimp only at hro; rw [hbo] at hro; simp only [] at hro ⊢
      have hrootsEq : curRoots = bgsRoundRoots h skSeed gd.posNat (10 - rem) := by
        rw [hro.1]
        have hidx : 10 - rem = (10 - (rem + 1)) + 1 := by omega
        rw [hidx]; simp only [bgsRoundRoots, List.reverse_nil, List.nil_append, Nat.sub_self, Nat.zero_add]
        have h10 : 10 - (10 - (rem + 1)) = rem + 1 := by omega
        rw [h10, if_neg (by omega : rem + 1 ≠ 0)]
        apply List.map_congr_left; intro ow _
        unfold bgsRoundLeavesOf; rw [if_neg (by omega : rem + 1 ≠ 11), hstepEq]
      have hedsEq : eds = bgsCanonEdges h skSeed gd (rem + 1) := by
        rw [hro.2]; simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte]
        unfold bgsCanonEdges bgsRoundL; simp [show rem + 1 ≠ 11 by omega]
      rw [hrootsEq, hedsEq]
      have hrec := ih (bgsCanonEdges h skSeed gd (rem + 1) ++ edgesAcc) (by omega)
      constructor
      · exact hrec.1
      · rw [hrec.2, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

private theorem bgsCanonEdges_slice (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest)
    (p : ParsedSig) (hch : sliceChains p 0 46 = (List.range 12).flatMap fun r => bgsCanonEdges h skSeed gd r)
    (ri : Nat) (hri : ri ≤ 11) :
    sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri) = bgsCanonEdges h skSeed gd ri := by
  have hflat : ∀ n : Nat,
      ((List.range n).flatMap fun r => bgsCanonEdges h skSeed gd r).length =
        ((List.range n).map fun r => bgsRoundL r).sum := by
    intro n
    rw [List.length_flatMap, List.map_congr_left (fun r _ => bgsCanonEdges_len h skSeed gd r)]
  have hoff : ((List.range ri).flatMap fun r => bgsCanonEdges h skSeed gd r).length = bgsRoundEdgeOff ri := by
    rw [hflat ri]
    have hnum : ∀ r ≤ 11, ((List.range r).map fun j => bgsRoundL j).sum = bgsRoundEdgeOff r := by
      intro r hr; interval_cases r <;> decide
    exact hnum ri hri
  have hsplit : (List.range 12) =
      List.range ri ++ [ri] ++ (List.range (11 - ri)).map (fun j => ri + 1 + j) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    simp only [List.getElem_range]
    by_cases h1 : i < ri
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_range]
    · by_cases h2 : i = ri
      · subst h2
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_range, List.length_singleton, List.getElem_map, List.getElem_range]
        omega
  have hget : ∀ k < bgsRoundL ri,
      (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)).getD k 0 =
      (bgsCanonEdges h skSeed gd ri).getD k 0 := by
    intro k hk
    have hlt46 : bgsRoundEdgeOff ri + k < 46 := by
      unfold bgsRoundEdgeOff; unfold bgsRoundL at hk; split_ifs at hk ⊢ <;> omega
    have h1 : (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)).getD k 0 =
        (sliceChains p 0 46).getD (bgsRoundEdgeOff ri + k) 0 := by
      simp only [sliceChains, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hk, List.getElem?_range hlt46, Option.map_some, Option.getD_some,
        Nat.zero_add]
    rw [h1, hch, hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hoff]; omega), hoff,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [bgsCanonEdges_len]; exact hk),
      ← List.getD_eq_getElem?_getD]
  apply List.ext_getElem (by simp only [sliceChains, List.length_map, List.length_range, bgsCanonEdges_len])
  intro k hk1 hk2
  have hkL : k < bgsRoundL ri := by simp only [sliceChains, List.length_map, List.length_range] at hk1; exact hk1
  have hg := hget k hkL
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2,
    Option.getD_some] using hg

private theorem eval_bgsVerifyFtsM_of_canon (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) (p : ParsedSig)
    (hs1 : p.step1 ⟨0, by decide⟩ =
      bgsGuardVal h gd.posNat 11 (gd.owner 11) 2 (gd.leaf 11) 0 (capL 2 - (gd.roundDigits 11).getD 2 0)
        (bgsR11Seed h skSeed gd.posNat (gd.owner 11) (gd.leaf 11)))
    (hch : sliceChains p 0 46 = (List.range 12).flatMap fun r => bgsCanonEdges h skSeed gd r)
    (hmkP : sliceMerkle p 0 4 =
      ((List.range 3).map fun j => (bgsTopLevel h skSeed gd.posNat (0 + j)).getD ((gd.uInit.val / 2 ^ (0 + j)) ^^^ 1) 0) ++
        [(bgsTopLevel h skSeed gd.posNat 3).getD ((gd.uInit.val / 2 ^ 3) ^^^ 1) 0]) :
    evalWithAnswerFn h (bgsVerifyFtsM gd p) = bgsTopPair h skSeed gd.posNat := by
  have hround : ∀ ri ≤ 11, ∀ childRoot,
      (ri < 11 → childRoot = (bgsRoundRoots h skSeed gd.posNat (11 - ri - 1)).getD (gd.owner (ri + 1)) 0) →
      evalWithAnswerFn h (bgsVerifyRoundM gd p ri childRoot) =
        (bgsRoundRoots h skSeed gd.posNat (11 - ri)).getD (gd.owner ri) 0 := by
    intro ri hri childRoot hchild
    simp only [bgsVerifyRoundM]
    have hstepLeaf : evalWithAnswerFn h
        (if ri = 11 then do
          let leafNd ← bgsGuardChainM gd.posNat 11 (gd.owner ri) 2 (gd.leaf ri)
            (capL 2 - (gd.roundDigits ri).getD 2 0) ((gd.roundDigits ri).getD 2 0) (p.step1 ⟨0, by decide⟩)
          bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
            (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) (bgsRoundL ri) 0 (gd.leaf ri) leafNd
        else do
          let ans ← hQuery (wireBgsLeafGL gd.posNat ri (gd.owner ri) (gd.leaf ri) childRoot)
          let leafNd ← pure (chainNodeOf ans)
          bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
            (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) (bgsRoundL ri) 0 (gd.leaf ri) leafNd) =
        evalWithAnswerFn h (bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
          (bgsCanonEdges h skSeed gd ri) (gd.roundDigits ri) (bgsRoundL ri) 0 (gd.leaf ri)
          ((bgsOwnerLayer h gd.posNat ri (gd.owner ri) (bgsRoundL ri)
            (bgsRoundLeavesOf h skSeed gd.posNat ri (gd.owner ri)) 0).getD (gd.leaf ri) 0)) := by
      by_cases h11 : ri = 11
      · subst h11
        rw [if_pos rfl, evalWithAnswerFn_bind, eval_bgsGuardChainM, hs1,
          bgsCanonEdges_slice h skSeed gd p hch 11 le_rfl]
        have hadd := bgsGuardVal_add h gd.posNat 11 (gd.owner 11) 2 (gd.leaf 11)
          (capL 2 - (gd.roundDigits 11).getD 2 0) ((gd.roundDigits 11).getD 2 0) 0
          (bgsR11Seed h skSeed gd.posNat (gd.owner 11) (gd.leaf 11))
        rw [Nat.zero_add, Nat.sub_add_cancel (gd_round11_d2_le gd)] at hadd
        rw [hadd, bgsOwnerLayer_zero]
        congr 2
        conv_rhs =>
          rw [bgsRoundLeavesOf, if_pos rfl, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by simpa [bgsRoundL] using gd_leaf_lt gd 11)]
        rfl
      · rw [if_neg h11, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind,
          evalWithAnswerFn_pure, hchild (by omega), ← gd_owner_succ gd (by omega),
          bgsCanonEdges_slice h skSeed gd p hch ri hri, bgsOwnerLayer_zero]
        congr 2
        conv_rhs =>
          rw [bgsRoundLeavesOf, if_neg h11, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by simpa [bgsRoundL, h11] using gd_leaf_lt gd ri)]
        rfl
    rw [hstepLeaf]
    have hclimb := eval_bgsVerifyOwnerClimbM h gd.posNat ri (gd.owner ri) (bgsRoundL ri)
      (bgsRoundLeavesOf h skSeed gd.posNat ri (gd.owner ri))
      (bgsRoundLeavesOf_len h skSeed gd.posNat ri (gd.owner ri))
      (gd.leaf ri) (gd_leaf_lt gd ri) (bgsCanonEdges h skSeed gd ri) (gd.roundDigits ri)
      (gd_roundDigits_le gd ri) (fun d hd => by
        unfold bgsCanonEdges
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd]
        simp only [Option.map_some, Option.getD_some]
        have hlt : gd.leaf ri / 2 ^ (bgsRoundL ri - 1 - d) < 2 * 2 ^ d := by
          rw [← pow_succ', show d + 1 = bgsRoundL ri - (bgsRoundL ri - 1 - d) by omega,
            Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (bgsRoundL ri - 1 - d)), ← pow_add,
            show bgsRoundL ri - (bgsRoundL ri - 1 - d) + (bgsRoundL ri - 1 - d) = bgsRoundL ri by omega]
          exact gd_leaf_lt gd ri
        have hsLt : (gd.leaf ri / 2 ^ (bgsRoundL ri - 1 - d)) ^^^ 1 < 2 ^ (bgsRoundL ri - (bgsRoundL ri - 1 - d)) := by
          have := nat_xor_one_lt_two_mul hlt
          rwa [← pow_succ', show d + 1 = bgsRoundL ri - (bgsRoundL ri - 1 - d) by omega] at this
        rw [if_pos hsLt]) (bgsRoundL ri) 0 (Nat.zero_add _)
    simp only [pow_zero, Nat.div_one] at hclimb
    rw [hclimb]
    by_cases h11 : ri = 11
    · subst h11
      have hop : gd.owner 11 < 256 := by simpa using gd_owner_lt gd 11
      simp only [Nat.sub_self, bgsRoundRoots, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hop, Option.map_some, Option.getD_some, bgsRoundL, ↓reduceIte, bgsRoundLeavesOf]
    · have hsub1 : 11 - ri = (10 - ri) + 1 := by omega
      have hop := gd_owner_lt gd ri
      rw [hsub1]
      simp only [bgsRoundRoots, show 10 - (10 - ri) = ri by omega, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hop, Option.map_some, Option.getD_some]
      unfold bgsRoundL bgsRoundLeavesOf
      simp only [h11, ↓reduceIte]
      rw [show 11 - ri - 1 = 10 - ri by omega, show 10 - (10 - ri) = ri by omega]
  have hrounds : ∀ rem cur, rem ≤ 12 →
      (rem < 12 → cur = (bgsRoundRoots h skSeed gd.posNat (11 - rem)).getD (gd.owner rem) 0) →
      evalWithAnswerFn h (bgsVerifyRoundsM gd p rem cur) =
        (bgsRoundRoots h skSeed gd.posNat 11).getD gd.uInit.val 0 := by
    intro rem
    induction rem with
    | zero =>
      intro cur _ hcur
      rw [bgsVerifyRoundsM, evalWithAnswerFn_pure, hcur (by decide), Nat.sub_zero]
      rfl
    | succ rem ih =>
      intro cur hrem hcur
      rw [bgsVerifyRoundsM, evalWithAnswerFn_bind]
      rw [hround rem (by omega) cur (fun hlt => by
        rw [show 11 - rem - 1 = 11 - (rem + 1) by omega]; exact hcur (by omega))]
      exact ih _ (by omega) (fun _ => rfl)
  unfold bgsVerifyFtsM
  rw [evalWithAnswerFn_bind, hrounds 12 0 le_rfl (fun h => by omega), evalWithAnswerFn_bind]
  have hmkAuth : ∀ j < 3, (sliceMerkle p 0 3).getD j 0 =
      (bgsTopLevel h skSeed gd.posNat (0 + j)).getD ((gd.uInit.val / 2 ^ (0 + j)) ^^^ 1) 0 := by
    intro j hj
    have h1 : (sliceMerkle p 0 3).getD j 0 = (sliceMerkle p 0 4).getD j 0 := by
      simp only [sliceMerkle, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj, List.getElem?_range (by omega : j < 4), Option.map_some, Option.getD_some]
    rw [h1, hmkP, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp only [List.length_map, List.length_range]; exact hj),
      List.getElem?_map, List.getElem?_range hj]
    rfl
  have htopSib : p.merkle ⟨BGS_U_LOG - 1, by decide⟩ =
      (bgsTopLevel h skSeed gd.posNat 3).getD ((gd.uInit.val / 2 ^ 3) ^^^ 1) 0 := by
    have h3 : (sliceMerkle p 0 4).getD 3 0 = p.merkle ⟨BGS_U_LOG - 1, by decide⟩ := by
      simp only [sliceMerkle, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by decide : 3 < 4), Option.map_some, Option.getD_some,
        Nat.zero_add, show (3 : Nat) < N_MERKLE_UNCARRY by decide, ↓reduceDIte, BGS_U_LOG]
    rw [← h3, hmkP, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp only [List.length_map, List.length_range]; decide)]
    simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem?_singleton,
      ↓reduceIte, Option.getD_some]
  have hmEv := eval_bgsVerifyMerkleM h skSeed gd.posNat gd.uInit.val gd.uInit.isLt 3 0
    (sliceMerkle p 0 3) rfl (by simp only [sliceMerkle, List.length_map, List.length_range]) hmkAuth
  simp only [pow_zero, Nat.div_one] at hmEv
  have hsm3 : sliceMerkle p 0 (BGS_U_LOG - 1) = sliceMerkle p 0 3 := rfl
  have htop0 : bgsRoundRoots h skSeed gd.posNat 11 = bgsTopLevel h skSeed gd.posNat 0 := rfl
  rw [hsm3, htop0, hmEv, evalWithAnswerFn_pure, htopSib]
  unfold bgsTopPair
  have hu := gd.uInit.isLt; unfold BGS_U at hu
  have h01 : gd.uInit.val / 8 = 0 ∨ gd.uInit.val / 8 = 1 := by omega
  rcases h01 with h0 | h1
  · simp only [BGS_U_LOG, show (4 : Nat) - 1 = 3 by decide, show (2 : Nat) ^ 3 = 8 by decide, h0,
      show (0 : Nat) % 2 = 0 by decide, show (0 : Nat) ^^^ 1 = 1 by decide, ↓reduceIte]
  · simp only [BGS_U_LOG, show (4 : Nat) - 1 = 3 by decide, show (2 : Nat) ^ 3 = 8 by decide, h1,
      show (1 : Nat) % 2 ≠ 0 by decide, show (1 : Nat) ^^^ 1 = 0 by decide, ↓reduceIte]

private theorem eval_bgsSign_r11 (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed gd.posNat 11 256
        (gd.owner 11) (gd.leaf 11) [] (gd.roundDigits 11) 256 [] none []) =
      (bgsRoundRoots h skSeed gd.posNat 0,
       some (bgsGuardVal h gd.posNat 11 (gd.owner 11) 2 (gd.leaf 11) 0
         (capL 2 - (gd.roundDigits 11).getD 2 0) (bgsR11Seed h skSeed gd.posNat (gd.owner 11) (gd.leaf 11))),
       bgsCanonEdges h skSeed gd 11) := by
  have hr11 := eval_bgsBuildRoundOwnersM_11 h skSeed gd.posNat (gd.owner 11) (gd.leaf 11)
    (by simpa using gd_owner_lt gd 11) (by simpa [bgsRoundL] using gd_leaf_lt gd 11)
    (gd.roundDigits 11) (gd_round11_d2_le gd) (gd_roundDigits_le gd 11) 256 [] none [] le_rfl
  dsimp only at hr11
  apply Prod.ext
  · rw [hr11.1]
    conv_rhs => unfold bgsRoundRoots
    simp only [List.reverse_nil, List.nil_append, Nat.sub_self, Nat.zero_add, bgsRoundLeavesOf, ↓reduceIte]
  · apply Prod.ext
    · rw [hr11.2.1]; simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte]
    · rw [hr11.2.2]; simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte, bgsCanonEdges, bgsRoundL]

private theorem eval_bgsSign_mid (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    evalWithAnswerFn h (bgsBuildMiddleRoundsM skSeed gd 10
        (bgsRoundRoots h skSeed gd.posNat 0) (bgsCanonEdges h skSeed gd 11)) =
      (bgsRoundRoots h skSeed gd.posNat 10,
       ((List.range 10).flatMap fun j => bgsCanonEdges h skSeed gd (j + 1)) ++ bgsCanonEdges h skSeed gd 11) := by
  have hmid := eval_bgsBuildMiddleRoundsM h skSeed gd 10 (bgsCanonEdges h skSeed gd 11) le_rfl
  dsimp only at hmid
  exact Prod.ext hmid.1 hmid.2

private theorem eval_bgsSign_r0 (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    ∃ g0, evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed gd.posNat 0 16
        gd.uInit.val (gd.leaf 0) (bgsRoundRoots h skSeed gd.posNat 10) (gd.roundDigits 0) 16 [] none []) =
      (bgsTopLevel h skSeed gd.posNat 0, g0, bgsCanonEdges h skSeed gd 0) := by
  have hr0 := eval_bgsBuildRoundOwnersM_gl h skSeed gd.posNat 0 16
    gd.uInit.val (gd.leaf 0) (by decide) gd.uInit.isLt (gd.roundDigits 0)
    (gd_roundDigits_le gd 0) 16 [] none [] le_rfl
  dsimp only at hr0
  rw [show (11 - 0 - 1 : Nat) = 10 by decide] at hr0
  refine ⟨_, Prod.ext ?_ (Prod.ext rfl ?_)⟩
  · rw [hr0.1]
    conv_rhs => rw [bgsTopLevel, bgsRoundRoots]
    simp only [List.reverse_nil, List.nil_append, Nat.sub_self, Nat.zero_add, ↓reduceIte]
    apply List.map_congr_left; intro ow _
    unfold bgsRoundLeavesOf
    rw [if_neg (by decide : (0 : Nat) ≠ 11), show (11 - 0 - 1 : Nat) = 10 by decide]
  · rw [hr0.2]
    simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte, bgsCanonEdges, bgsRoundL,
      GoodDigest.owner, bgsOwnerOf, show (0 : Nat) ≠ 11 by decide]

private theorem eval_bgsSign_mk (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    evalWithAnswerFn h (bgsMerkleReduceM gd.posNat 3 0 gd.uInit.val
        (bgsTopLevel h skSeed gd.posNat 0) []) =
      (bgsTopLevel h skSeed gd.posNat 3,
       (List.range 3).map fun j => (bgsTopLevel h skSeed gd.posNat (0 + j)).getD ((gd.uInit.val / 2 ^ (0 + j)) ^^^ 1) 0) := by
  have hmk := eval_bgsMerkleReduceM h skSeed gd.posNat gd.uInit.val 3 0 [] rfl
  simp only [pow_zero, Nat.div_one, List.reverse_nil, List.nil_append] at hmk
  exact Prod.ext hmk.1 hmk.2

private theorem flatMap_range12 {α : Type} (f : Nat → List α) :
    f 0 ++ (((List.range 10).flatMap fun j => f (j + 1)) ++ f 11) =
      (List.range 12).flatMap f := by
  have h12 : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  have h10 : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  rw [h12, h10]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem eval_bgsSignFtsM_eq (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    evalWithAnswerFn h (bgsSignFtsM skSeed gd) =
      (bgsTopPair h skSeed gd.posNat,
       bgsGuardVal h gd.posNat 11 (gd.owner 11) 2 (gd.leaf 11) 0 (capL 2 - (gd.roundDigits 11).getD 2 0)
         (bgsR11Seed h skSeed gd.posNat (gd.owner 11) (gd.leaf 11)),
       (List.range 12).flatMap (fun ri => bgsCanonEdges h skSeed gd ri),
       ((List.range 3).map fun j => (bgsTopLevel h skSeed gd.posNat (0 + j)).getD ((gd.uInit.val / 2 ^ (0 + j)) ^^^ 1) 0) ++
         [(bgsTopLevel h skSeed gd.posNat 3).getD ((gd.uInit.val / 2 ^ 3) ^^^ 1) 0]) := by
  unfold bgsSignFtsM
  rw [evalWithAnswerFn_bind, eval_bgsSign_r11]; dsimp only
  rw [evalWithAnswerFn_bind, eval_bgsSign_mid]; dsimp only
  obtain ⟨g0, hg0⟩ := eval_bgsSign_r0 h skSeed gd
  rw [evalWithAnswerFn_bind, hg0]; dsimp only
  rw [evalWithAnswerFn_bind, show BGS_U_LOG - 1 = 3 by decide, eval_bgsSign_mk]; dsimp only
  rw [evalWithAnswerFn_pure, flatMap_range12 (fun ri => bgsCanonEdges h skSeed gd ri)]
  unfold bgsTopPair
  rfl

theorem eval_bgsSignFtsM_spec (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    let res := evalWithAnswerFn h (bgsSignFtsM skSeed gd)
    res.1 = bgsTopPair h skSeed gd.posNat ∧
    InStep1 res.2.1 ∧
    res.2.2.1.length = 46 ∧
    (∀ e ∈ res.2.2.1, InChain e) ∧
    res.2.2.2.length = 4 ∧
    (∀ m ∈ res.2.2.2, InMerkle m) ∧
    (∀ p : ParsedSig,
      p.step1 ⟨0, by decide⟩ = res.2.1 →
      sliceChains p 0 46 = res.2.2.1 →
      sliceMerkle p 0 4 = res.2.2.2 →
      evalWithAnswerFn h (bgsVerifyFtsM gd p) = bgsTopPair h skSeed gd.posNat) := by
  dsimp only
  rw [eval_bgsSignFtsM_eq]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply bgsGuardVal_inStep1
    unfold bgsR11Seed; split_ifs <;> exact seedNode_inStep1 _
  · have hsum : ((List.range 12).flatMap fun ri => bgsCanonEdges h skSeed gd ri).length =
        ((List.range 12).map fun ri => bgsRoundL ri).sum := by
      rw [List.length_flatMap, List.map_congr_left (fun ri _ => bgsCanonEdges_len h skSeed gd ri)]
    rw [hsum]; decide
  · intro e he
    rw [List.mem_flatMap] at he
    rcases he with ⟨ri, _, he⟩
    exact bgsCanonEdges_inChain h skSeed gd ri e he
  · simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
  · intro m hm
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hm
    rcases hm with ⟨j, hj, rfl⟩ | rfl
    · have hlen := bgsTopLevel_len h skSeed gd.posNat (0 + j) (by omega)
      have hlt : gd.uInit.val / 2 ^ (0 + j) < 2 * 2 ^ (3 - j) := by
        rw [← pow_succ', show 3 - j + 1 = 4 - (0 + j) by omega,
          Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (0 + j)), ← pow_add,
          show 4 - (0 + j) + (0 + j) = 4 by omega]
        exact gd.uInit.isLt
      have hidx : (gd.uInit.val / 2 ^ (0 + j)) ^^^ 1 < 2 ^ (4 - (0 + j)) := by
        have := nat_xor_one_lt_two_mul hlt
        rwa [← pow_succ', show 3 - j + 1 = 4 - (0 + j) by omega] at this
      have hmem : (bgsTopLevel h skSeed gd.posNat (0 + j)).getD ((gd.uInit.val / 2 ^ (0 + j)) ^^^ 1) 0 ∈
          bgsTopLevel h skSeed gd.posNat (0 + j) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem _
      exact bgsTopLevel_inMerkle h skSeed gd.posNat (0 + j) (by omega) _ hmem
    · have hlen := bgsTopLevel_len h skSeed gd.posNat 3 le_rfl
      have hidx : (gd.uInit.val / 2 ^ 3) ^^^ 1 < 2 := by
        have hu := gd.uInit.isLt; unfold BGS_U at hu
        exact nat_xor_one_lt_two_mul (m := 1) (by omega)
      have hmem : (bgsTopLevel h skSeed gd.posNat 3).getD ((gd.uInit.val / 2 ^ 3) ^^^ 1) 0 ∈
          bgsTopLevel h skSeed gd.posNat 3 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem _
      exact bgsTopLevel_inMerkle h skSeed gd.posNat 3 le_rfl _ hmem
  · intro p hs1 hch hmkP
    exact eval_bgsVerifyFtsM_of_canon h skSeed gd p hs1 hch hmkP

/-- A slice that contains no shortened slot survives normalization unchanged. -/
theorem sliceMerkle_normalize_of (p : ParsedSig) (off len : Nat)
    (hn : ∀ (j : Fin N_MERKLE_UNCARRY), off ≤ j.val → j.val < off+len → ¬shortMerkle j) :
    sliceMerkle (normalizeOpening p) off len = sliceMerkle p off len := by
  unfold sliceMerkle
  apply List.map_congr_left; intro j hj
  have hj' : j < len := List.mem_range.mp hj
  split <;> rename_i hi
  · have hlo : off ≤ off + j := Nat.le_add_right off j
    have hlt : off + j < off + len := Nat.add_lt_add_left hj' off
    have hkeep : ¬shortMerkle ⟨off + j, hi⟩ := hn ⟨off + j, hi⟩ hlo hlt
    exact if_neg hkeep
  · rfl

/-- BGS sees the four unmodified Merkle slots of the full opening. -/
theorem sliceMerkle_normalize_bgs (p : ParsedSig) :
    sliceMerkle (normalizeOpening p) 0 4 = sliceMerkle p 0 4 := by
  apply sliceMerkle_normalize_of
  intro j _ hj hshort
  change j.val < 4 at hj
  change 15 * (134 + j.val) ∈ searchedLayers.map wideHoleFor at hshort
  obtain ⟨l, _, heq⟩ := List.mem_map.mp hshort
  unfold wideHoleFor at heq
  split at heq <;> omega

end ShrincsGolfCandidate.M167_2832.Scheme
