import ShrincsGolfCandidate.M167_2832.SchemePadFacts

/-! Strict signing correctness and the memo/plain comparison. -/

namespace ShrincsGolfCandidate.M167_2832.Scheme

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode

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

def htCanonCur (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) : Nat → Node × Node
  | 0 => bgsTopPair h skSeed gd.posNat
  | ly + 1 =>
      (frozenNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 0,
       frozenNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 1)

def htCanonAuth0 (h : Hash) (skSeed : BitVec 128) (ly tree lf : Nat) : Node :=
  htTreeNode h skSeed ly tree 0 (lf ^^^ 1)

def htWotsProgram (ly tree lf : Nat) (curL curR a0 : Node) : OracleComp HashSpec (Option (Nat × WotsDigits)) :=
  searchLoop (fun ctr => wireHWots ly tree lf ctr curL curR)
    (decodeHWotsTarget ly (auth0Strip ly a0).2) (htMaxCtr ly) 0

irreducible_def htWotsOutcome (h : Hash) (seed : BitVec 128) (ly tree lf : Nat) (x y : Node) :
    Option (Nat × WotsDigits) := evalWithAnswerFn h
      (htWotsProgram ly tree lf x y (htCanonAuth0 h seed ly tree lf))

theorem eval_htWotsProgram (h : Hash) (seed : BitVec 128) (ly tree lf : Nat) (x y : Node) :
    evalWithAnswerFn h (htWotsProgram ly tree lf x y (htCanonAuth0 h seed ly tree lf)) =
      htWotsOutcome h seed ly tree lf x y := (htWotsOutcome_def ..).symm

def htLayerFailsAt (h : Hash) (skSeed : BitVec 128) (ly tree lf : Nat) (curL curR : Node) : Prop :=
  htWotsOutcome h skSeed ly tree lf curL curR = none

def htLayerFails3 (h : Hash) (skSeed : BitVec 128) (lf3 : Nat) : Prop :=
  htLayerFailsAt h skSeed 3 0 lf3
    (frozenNode h skSeed 2 lf3 8 0) (frozenNode h skSeed 2 lf3 8 1)

def htLayerFails2 (h : Hash) (skSeed : BitVec 128) (lf3 lf2 : Nat) : Prop :=
  htLayerFailsAt h skSeed 2 lf3 lf2
    (frozenNode h skSeed 1 (lf2 + 512 * lf3) 9 0) (frozenNode h skSeed 1 (lf2 + 512 * lf3) 9 1)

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


attribute [local irreducible] htTreeNode searchLoop searchPadM padNonzeroM buildL3HeapM
  signTryLoopMemo signTryLoopPlain bgsSignFtsM htLeafM htSubtreeM htSubtreeCapM htLeafSkipM htVerifyClimbM

theorem htWotsOutcome_some {h : Hash} {seed : BitVec 128} {l u lf : Nat} {x y : Node}
    {ctr : Nat} {ds : WotsDigits} (hw : htWotsOutcome h seed l u lf x y = some (ctr,ds)) :
    ctr < htMaxCtr l ∧ decodeHWotsCarry l (h (wireHWots l u lf ctr x y)) =
      some (ds,(auth0Strip l (htCanonAuth0 h seed l u lf)).2) ∧ wotsValidX l ds := by
  rw [htWotsOutcome_def] at hw
  have hh := evalWithAnswerFn_searchLoop_some h _ _ _ 0 _ hw
  have hd := (decodeHWotsTarget_some_iff l _ _ ds).mp hh.2.2
  exact ⟨by simpa only [Nat.zero_add] using hh.2.1,hd,((decodeHWotsCarry_some_iff l _ ds _).mp hd).1⟩

private theorem eval_counter_none_iff {α : Type} (h : Hash) (q : Nat → Query)
    (d : BitVec 256 → Option α) (n a : Nat) :
    evalWithAnswerFn h (searchLoop q d n a) = none ↔ ∀ j, a ≤ j → j < a+n → d (h (q j)) = none := by
  induction n generalizing a with
  | zero =>
    rw [searchLoop,evalWithAnswerFn_pure]
    exact ⟨fun _ j lo hi => by omega, fun _ => rfl⟩
  | succ n ih =>
    rw [searchLoop,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]
    cases hd : d (h (q a)) with
    | some v =>
      rw [evalWithAnswerFn_pure]
      constructor
      · intro e; cases e
      · intro hm
        have bad := hd.symm.trans (hm a le_rfl (by omega))
        cases bad
    | none =>
      rw [ih]
      constructor
      · intro tail j lo hi
        rcases eq_or_lt_of_le lo with rfl | lt
        · exact hd
        · exact tail j lt (by omega)
      · intro hm j lo hi
        exact hm j (by omega) (by omega)

theorem htWotsOutcome_none {h : Hash} {s : BitVec 128} {l u lf : Nat} {x y : Node}
    (hw : htWotsOutcome h s l u lf x y = none) (j : Nat) (hj : j < htMaxCtr l) :
    decodeHWotsTarget l (auth0Strip l (htCanonAuth0 h s l u lf)).2 (h (wireHWots l u lf j x y)) = none :=
  (eval_counter_none_iff h _ _ _ 0).mp ((eval_htWotsProgram ..).trans hw) j (Nat.zero_le _) (by omega)

theorem htLayerFailsAt_iff (h : Hash) (s : BitVec 128) (l u lf : Nat) (x y : Node) :
    htLayerFailsAt h s l u lf x y ↔ ∀ j < htMaxCtr l,
      decodeHWotsTarget l (auth0Strip l (htCanonAuth0 h s l u lf)).2 (h (wireHWots l u lf j x y)) = none := by
  constructor
  · exact fun hw j hj => htWotsOutcome_none hw j hj
  · intro miss
    rw [htLayerFailsAt,←eval_htWotsProgram,htWotsProgram]
    apply (eval_counter_none_iff ..).mpr
    intro j _ hj; exact miss j (by omega)

/-- The representation of a successful layer, before the wire erases the two residues. -/
def authTail (h : Hash) (seed : BitVec 128) (l u lf : Nat) : List Node :=
  (List.range (if l < 3 then htHeight l-1 else 7)).map fun j =>
    frozenNode h seed l u (j+1) ((lf/2^(j+1)) ^^^ 1)

def layerOpening (h : Hash) (seed : BitVec 128) (l u lf ctr : Nat) (ds : WotsDigits) : HtOut :=
  let ch := splitStep1Chain l ds ((List.range (htL l)).map fun j => htLeafMid h seed l u lf j ds)
  (ctr,(auth0Strip l (htCanonAuth0 h seed l u lf)).1,ch.1,ch.2,authTail h seed l u lf,
   if l < 3 then frozenNode h seed l u (htHeight l-1) 0 else 0,
   if l < 3 then frozenNode h seed l u (htHeight l-1) 1 else 0)

inductive LayerChoice where
  | wotsMiss
  | usable (out : HtOut)
  | padMiss (ordinary : HtOut)

def LayerChoice.fold {α : Type} (miss : α) (good exhausted : HtOut → α) : LayerChoice → α
  | .wotsMiss => miss
  | .usable o => good o
  | .padMiss o => exhausted o

private theorem bind_cont_sc {α β : Type} (p : OracleComp HashSpec α)
    {f g : α → OracleComp HashSpec β} (hf : ∀ a, f a = g a) : (p >>= f) = (p >>= g) :=
  congrArg (p >>= ·) (funext hf)

def layerChoiceM (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (l : Nat) (x y : Node) : OracleComp HashSpec LayerChoice :=
  signHtLayerWith LayerChoice.wotsMiss LayerChoice.usable LayerChoice.padMiss s hp gd l x y

/-- Naturality in the three exits. Split only bound variables, in the oracle program. -/
theorem signHtLayerWith_eq {α : Type} (miss : α) (good exhausted : HtOut → α)
    (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (l : Nat) (x y : Node) :
    signHtLayerWith miss good exhausted s hp gd l x y =
      layerChoiceM s hp gd l x y >>= fun z => pure (z.fold miss good exhausted) := by
  unfold layerChoiceM signHtLayerWith
  -- Pull the final pure map through unchanged queries and through the branch on each bound answer.
  repeat' first
    | rfl
    | rw [bind_assoc]
    | rw [pure_bind]
    | apply bind_cont_sc; intro a
    | split

def layerWhenHit (h : Hash) (s : BitVec 128) (l u lf ctr : Nat) (ds : WotsDigits)
    (r : PadResult (PadSpine l)) : LayerChoice :=
  let out := layerOpening h s l u lf ctr ds
  if l < 3 ∧ padEnabled l = true then
    match r with | .exhausted => .padMiss out | .found _ => .usable out
  else .usable out

private theorem layerWhenHit_exhausted_sc {h : Hash} {s : BitVec 128} {l u lf ctr : Nat} {ds : WotsDigits}
    (enabled : l < 3 ∧ padEnabled l = true) :
    layerWhenHit h s l u lf ctr ds .exhausted = .padMiss (layerOpening h s l u lf ctr ds) := by
  rw [layerWhenHit.eq_def, if_pos enabled]

private theorem layerWhenHit_found_sc {h : Hash} {s : BitVec 128} {l u lf ctr : Nat} {ds : WotsDigits}
    (w : PadSpine l) :
    layerWhenHit h s l u lf ctr ds (.found w) = .usable (layerOpening h s l u lf ctr ds) := by
  rw [layerWhenHit.eq_def]
  split <;> rfl

private theorem layerWhenHit_bypass_sc {h : Hash} {s : BitVec 128} {l u lf ctr : Nat} {ds : WotsDigits}
    (hn : ¬ (l < 3 ∧ padEnabled l = true)) (r : PadResult (PadSpine l)) :
    layerWhenHit h s l u lf ctr ds r = .usable (layerOpening h s l u lf ctr ds) := by
  rw [layerWhenHit.eq_def, if_neg hn]

def layerFromWots (h : Hash) (s : BitVec 128) (l u lf : Nat) : Option (Nat × WotsDigits) → LayerChoice
  | none => .wotsMiss
  | some (ctr,ds) => layerWhenHit h s l u lf ctr ds (padOutcome h s l u)

def layerChoice (h : Hash) (s : BitVec 128) (gd : GoodDigest) (l : Nat) (x y : Node) : LayerChoice :=
  layerFromWots h s l (htTree l gd.posNat) (gd.htLeafAt l)
    (htWotsOutcome h s l (htTree l gd.posNat) (gd.htLeafAt l) x y)

def auth0M (s : BitVec 128) (hp : L3Heap) (l u lf : Nat) : OracleComp HashSpec Node :=
  if l = 3 then pure (hp.auth0 lf)
  else do let (raw,_) ← htLeafM s l u (lf ^^^ 1) none; pure (merkleNodeOf raw)

def halfWalkM (s : BitVec 128) (l u lf : Nat) (ds : WotsDigits) (a0 : Node) (base : Nat) : OracleComp HashSpec (HtSubOut × Captures) :=
  if padEnabled l then htSubtreeCapM s l u lf ds (lf ^^^ 1) a0 (htHeight l-1) base
  else do
    let out ← htSubtreeM s l u lf ds (lf ^^^ 1) a0 (htHeight l-1) base
    pure (out, ([] : Captures))

def lowerFinish (l lf ctr ar : Nat) (ds : WotsDigits) (p q : HtSubOut) :
    PadResult (PadSpine l) → LayerChoice :=
  let k := htHeight l-1
  let left := lf < 2^k
  let cs := splitStep1Chain l ds ((if left then p.2.2 else q.2.2).getD [])
  let a := (if left then p.2.1 else q.2.1) ++ [if left then q.1 else p.1]
  fun res => match res with
    | .exhausted => .padMiss (ctr,ar,cs.1,cs.2,a.drop 1,p.1,q.1)
    | .found w => .usable (ctr,ar,cs.1,cs.2,
        (a.mapIdx fun k n => w.lookup k ((lf/2^k) ^^^ 1) n).drop 1,p.1,w.lookup k 1 q.1)

def plainLowerOut (l lf ctr ar : Nat) (ds : WotsDigits) (p q : HtSubOut) : HtOut :=
  let left := lf < 2^(htHeight l-1)
  let cs := splitStep1Chain l ds ((if left then p.2.2 else q.2.2).getD [])
  let a := (if left then p.2.1 else q.2.1) ++ [if left then q.1 else p.1]
  (ctr,ar,cs.1,cs.2,a.drop 1,p.1,q.1)

def afterWalkM (l u lf ctr ar : Nat) (ds : WotsDigits) (p q : HtSubOut × Captures) :
    OracleComp HashSpec LayerChoice :=
  if padEnabled l then do
    let r ← searchPadM l u (PadInputs.ofNodes l fun k j => ((p.2 ++ q.2).lookup (k,j)).getD 0)
    pure (lowerFinish l lf ctr ar ds p.1 q.1 r)
  else pure (.usable (plainLowerOut l lf ctr ar ds p.1 q.1))

def afterCounterM (s : BitVec 128) (hp : L3Heap) (l u lf : Nat) (a0 : Node) :
    Option (Nat × WotsDigits) → OracleComp HashSpec LayerChoice
  | none => pure .wotsMiss
  | some (ctr,ds) => if l < 3 then do
      let p ← halfWalkM s l u lf ds a0 0
      let q ← halfWalkM s l u lf ds a0 (2^(htHeight l-1))
      afterWalkM l u lf ctr (auth0Strip l a0).1 ds p q
    else do
      let ch ← htLeafSkipM s 3 0 lf ds
      let cs := splitStep1Chain 3 ds ch
      pure (.usable (ctr,(auth0Strip l a0).1,cs.1,cs.2,hp.authMid lf,0,0))

-- The inline auth[0] read places its continuation in each branch of the conditional.
private theorem auth0_cont_sc {α : Type} (s : BitVec 128) (hp : L3Heap) (l u lf : Nat)
    {f g : Node → OracleComp HashSpec α} (next : ∀ a, f a = g a) :
    (if l = 3 then pure (hp.auth0 lf) >>= f
     else do
       let (raw,_) ← htLeafM s l u (lf ^^^ 1) none
       pure (merkleNodeOf raw) >>= f) =
      (auth0M s hp l u lf >>= g) := by
  have e : f = g := funext next
  subst g
  by_cases h3 : l = 3
  · simp only [auth0M, if_pos h3]
  · simp only [auth0M, if_neg h3, bind_assoc, pure_bind] <;>
      (apply bind_cont_sc; rintro ⟨raw, mids⟩; rfl)

theorem layerChoiceM_eq (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (l : Nat) (x y : Node) :
    let u := htTree l gd.posNat
    let lf := gd.htLeafAt l
    layerChoiceM s hp gd l x y = (do
      let a ← auth0M s hp l u lf
      let c ← htWotsProgram l u lf x y a
      afterCounterM s hp l u lf a c) := by
  let u := htTree l gd.posNat
  let lf := gd.htLeafAt l
  unfold layerChoiceM signHtLayerWith
  first
  | apply auth0_cont_sc s hp l u lf
  | apply bind_cont_sc (auth0M s hp l u lf)
  intro a
  dsimp only [htWotsProgram, auth0Strip]
  apply bind_cont_sc
  intro res
  cases res with
  | none => rfl
  | some cd =>
    obtain ⟨ctr,ds⟩ := cd
    by_cases hl : l < 3
    · simp only [afterCounterM, if_pos hl, halfWalkM, auth0Strip]
      apply bind_cont_sc
      rintro ⟨⟨xl,al,sl⟩,cl⟩
      apply bind_cont_sc
      rintro ⟨⟨xr,ar,sr⟩,cr⟩
      by_cases en : padEnabled l = true
      · simp only [afterWalkM, splitStep1Chain, if_pos en]
        apply bind_cont_sc
        intro r
        cases r <;> rfl
      · simp only [afterWalkM, plainLowerOut, splitStep1Chain, if_neg en]
    · simp only [afterCounterM, splitStep1Chain, auth0Strip, if_neg hl]

theorem eval_auth0M (h : Hash) (s : BitVec 128) (gd : GoodDigest) {l : Nat} (hl : l < 4) :
    evalWithAnswerFn h (auth0M s (canonL3Heap h s) l (htTree l gd.posNat) (gd.htLeafAt l)) =
      htCanonAuth0 h s l (htTree l gd.posNat) (gd.htLeafAt l) := by
  have hsib := nat_xor_one_lt_even (htN_even l) (gd_htLeafAt_lt gd hl)
  unfold auth0M htCanonAuth0
  split
  · rename_i he; subst l
    rw [evalWithAnswerFn_pure,L3Heap.auth0,canonL3Heap_level_getD h s (by decide)
      (lt_of_lt_of_le hsib (by decide)),frozenNode_leaf,(gd_htTree_eq gd).1]
  · rw [evalWithAnswerFn_bind,eval_htLeafM_spec h s _ _ _ none (by rintro v ⟨⟩),evalWithAnswerFn_pure,
      htTreeNode,if_pos hsib]

def halfOutput (h : Hash) (s : BitVec 128) (l u lf : Nat) (ds : WotsDigits) (j : Nat) : HtSubOut :=
  let k := htHeight l-1
  let inside := j*2^k ≤ lf ∧ lf < j*2^k+2^k
  (htTreeNode h s l u k j,
    if inside then (List.range k).map (fun d => htTreeNode h s l u d ((lf/2^d) ^^^ 1)) else [],
    if inside then some ((List.range (htL l)).map fun c => htLeafMid h s l u lf c ds) else none)

def halfCaptures (h : Hash) (s : BitVec 128) (l u j : Nat) : Captures :=
  if padEnabled l then capturedAt (htTreeNode h s l u) (capturePlan l (htHeight l-1) j) else []

theorem halfCaptures_inputs (h : Hash) (s : BitVec 128) (l u : Nat) (en : padEnabled l = true) :
    PadInputs.ofNodes l (fun d j =>
      ((halfCaptures h s l u 0 ++ halfCaptures h s l u 1).lookup (d,j)).getD 0) = ordinaryPadInputs h s l u := by
  simpa only [halfCaptures,if_pos en] using captured_halves_inputs h s l u en

theorem eval_halfWalkM (h : Hash) (s : BitVec 128) (l u lf : Nat) (ds : WotsDigits) (j : Nat)
    (hv : wotsValidX l ds) (hf : lf < htN l) :
    evalWithAnswerFn h (halfWalkM s l u lf ds (htCanonAuth0 h s l u lf) (j*2^(htHeight l-1))) =
      (halfOutput h s l u lf ds j, halfCaptures h s l u j) := by
  let k := htHeight l-1
  have align : j*2^k % 2^k = 0 := by simp
  have idx : j*2^k / 2^k = j := Nat.mul_div_cancel _ (by positivity)
  have hn := (nat_xor_one_self_ne lf).symm
  have old := eval_htSubtreeM_spec h s l u lf ds hv _ hn hf k _ align
  unfold halfWalkM halfCaptures htCanonAuth0 halfOutput
  by_cases en : padEnabled l = true
  · rw [if_pos en,if_pos en,(eval_htSubtreeCapM_spec h s l u lf ds hv _ hn hf k _ align).1,old,idx]
  · rw [if_neg en,if_neg en,evalWithAnswerFn_bind,old,evalWithAnswerFn_pure,idx]

private theorem half_top_index {lf k : Nat} (hf : lf < 2*2^k) :
    ((lf/2^k) ^^^ 1) = if lf < 2^k then 1 else 0 := by
  split
  · rw [Nat.div_eq_of_lt ‹_›]; rfl
  · have he : lf/2^k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [he]; rfl

private theorem halfAuth_join {lf k : Nat} (hf : lf < 2*2^k) (N : Nat → Nat → Node) :
    ((List.range k).map fun d => N d ((lf/2^d) ^^^ 1)) ++ [if lf < 2^k then N k 1 else N k 0] =
      (List.range (k+1)).map fun d => N d ((lf/2^d) ^^^ 1) := by
  rw [List.range_succ,List.map_append,List.map_singleton,half_top_index hf]; split <;> rfl

private theorem mapIdx_range_sc {α β : Type} (n : Nat) (f : Nat → α) (g : Nat → α → β) :
    ((List.range n).map f).mapIdx g = (List.range n).map fun j => g j (f j) := by
  apply List.ext_getElem (by simp)
  intro j hj hj'; simp only [List.getElem_mapIdx,List.getElem_map,List.getElem_range]

private theorem tail_range_sc {α : Type} (n : Nat) (f : Nat → α) :
    ((List.range (n+1)).map f).drop 1 = (List.range n).map (fun j => f (j+1)) := by
  rw [list_range_succ_zero,List.map_cons,List.map_map,List.drop_succ_cons,List.drop_zero]; rfl

private theorem pick_half {α : Type} (lf k : Nat) (h : lf < 2*2^k) (a z : α) :
    (if lf < 2^k then if 0*2^k ≤ lf ∧ lf < 0*2^k+2^k then a else z
     else if 1*2^k ≤ lf ∧ lf < 1*2^k+2^k then a else z) = a := by
  simp only [Nat.zero_mul,Nat.one_mul,Nat.zero_add]
  split_ifs <;> first | rfl | omega

private theorem halfOutput_root_sc (h : Hash) (s : BitVec 128) (l u lf : Nat) (ds : WotsDigits) (j : Nat) :
    (halfOutput h s l u lf ds j).1 = htTreeNode h s l u (htHeight l-1) j := rfl

private theorem lowerFinish_exhausted_sc (l lf ctr ar : Nat) (ds : WotsDigits) (p q : HtSubOut) :
    lowerFinish l lf ctr ar ds p q .exhausted = .padMiss (plainLowerOut l lf ctr ar ds p q) := rfl

private theorem lowerOpening_eq_sc (h : Hash) (s : BitVec 128) (l u lf ctr : Nat) (ds : WotsDigits)
    (hl : l < 3) {a : List Node} {x y : Node} (ha : a = authTail h s l u lf)
    (hx : x = frozenNode h s l u (htHeight l-1) 0) (hy : y = frozenNode h s l u (htHeight l-1) 1) :
    let cs := splitStep1Chain l ds ((List.range (htL l)).map fun j => htLeafMid h s l u lf j ds)
    (ctr,(auth0Strip l (htCanonAuth0 h s l u lf)).1,cs.1,cs.2,a,x,y) = layerOpening h s l u lf ctr ds := by
  rw [ha,hx,hy]
  simp only [layerOpening,if_pos hl]

theorem eval_afterWalkM (h : Hash) (s : BitVec 128) (l u lf ctr : Nat) (ds : WotsDigits)
    (hl : l < 3) (hf : lf < htN l) :
    let pq := fun j => (halfOutput h s l u lf ds j,halfCaptures h s l u j)
    evalWithAnswerFn h (afterWalkM l u lf ctr (auth0Strip l (htCanonAuth0 h s l u lf)).1 ds (pq 0) (pq 1)) =
      layerWhenHit h s l u lf ctr ds (padOutcome h s l u) := by
  dsimp only
  let k := htHeight l-1
  let N := htTreeNode h s l u
  let lfMids := (List.range (htL l)).map (fun c => htLeafMid h s l u lf c ds)
  let p := halfOutput h s l u lf ds 0
  let q := halfOutput h s l u lf ds 1
  have hh : 1 ≤ htHeight l := by interval_cases l <;> decide
  have hp : lf < 2*2^k := by rw [←pow_succ',Nat.sub_add_cancel hh]; exact lt_of_lt_of_le hf (htN_le_pow l)
  have ch : (if lf < 2^k then p.2.2 else q.2.2).getD [] = lfMids :=
    congrArg (fun opt : Option (List Node) => opt.getD []) (pick_half lf k hp (some lfMids) none)
  have auth : (if lf < 2^k then p.2.1 else q.2.1) ++ [if lf < 2^k then q.1 else p.1] =
      (List.range (k+1)).map (fun d => N d ((lf/2^d) ^^^ 1)) := by
    rw [show (if lf < 2^k then p.2.1 else q.2.1) =
      (List.range k).map (fun d => N d ((lf/2^d) ^^^ 1)) from pick_half lf k hp _ []]
    exact halfAuth_join hp N
  dsimp only [k] at ch auth
  -- Compare the tail pointwise at its actual height, and the roots by their projections.
  have tailEq (T : Nat → Nat → Node) (read : ∀ d i, T d i = frozenNode h s l u d i) :
      ((List.range (k+1)).map (fun d => T d ((lf/2^d) ^^^ 1))).drop 1 = authTail h s l u lf := by
    rw [tail_range_sc,authTail,if_pos hl]
    apply List.map_congr_left
    intro j _
    exact read (j+1) _
  have left : p.1 = N k 0 := halfOutput_root_sc h s l u lf ds 0
  have right : q.1 = N k 1 := halfOutput_root_sc h s l u lf ds 1
  let ar := (auth0Strip l (htCanonAuth0 h s l u lf)).1
  have ordinary (read : ∀ d i, N d i = frozenNode h s l u d i) :
      plainLowerOut l lf ctr ar ds p q = layerOpening h s l u lf ctr ds := by
    dsimp only [plainLowerOut]
    rw [ch]
    apply lowerOpening_eq_sc h s l u lf ctr ds hl
    · rw [auth]
      exact tailEq N read
    · exact left.trans (read k 0)
    · exact right.trans (read k 1)
  have winning (w : PadSpine l) (read : ∀ d i, w.lookup d i (N d i) = frozenNode h s l u d i) :
      lowerFinish l lf ctr ar ds p q (.found w) = .usable (layerOpening h s l u lf ctr ds) := by
    dsimp only [lowerFinish]
    apply congrArg LayerChoice.usable
    rw [ch]
    apply lowerOpening_eq_sc h s l u lf ctr ds hl
    · rw [auth,mapIdx_range_sc]
      exact tailEq (fun d i => w.lookup d i (N d i)) read
    · exact left.trans (frozenNode_left h s l u).symm
    · exact (congrArg (w.lookup k 1) right).trans (read k 1)
  by_cases en : padEnabled l = true
  · rw [afterWalkM,if_pos en,evalWithAnswerFn_bind,halfCaptures_inputs h s l u en,
      eval_searchPadM_ordinary h s l u en,evalWithAnswerFn_pure]
    cases hw : padOutcome h s l u with
    | exhausted =>
      rw [layerWhenHit_exhausted_sc ⟨hl,en⟩,lowerFinish_exhausted_sc]
      exact congrArg LayerChoice.padMiss (ordinary (fun d i => (frozenNode_exhausted hw d i).symm))
    | found w =>
      rw [layerWhenHit_found_sc]
      exact winning w (fun d i => (frozenNode_found hw d i).symm)
  · have hd : padEnabled l = false := by cases he : padEnabled l <;> first | exact rfl | exact (en he).elim
    have hn : ¬ (l < 3 ∧ padEnabled l = true) := fun he => en he.2
    rw [afterWalkM,if_neg en,evalWithAnswerFn_pure,layerWhenHit_bypass_sc hn]
    exact congrArg LayerChoice.usable (ordinary (fun d i => (frozenNode_disabled h s l u d i hd).symm))

private theorem canonMid (h : Hash) (s : BitVec 128) (lf : Nat) (hf : lf < htN 3) :
    (canonL3Heap h s).authMid lf = authTail h s 3 0 lf := by
  unfold L3Heap.authMid authTail
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  have hp : lf < 2^9 := lt_of_lt_of_le hf (by decide)
  have hi : lf/2^(j+1) < 2^(9-(j+1)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add,show 9-(j+1)+(j+1) = 9 by omega]
    exact hp
  apply canonL3Heap_level_getD h s (by omega)
  apply nat_xor_one_lt_even _ hi
  rw [show 9-(j+1) = (8-(j+1))+1 by omega,pow_succ]; omega

theorem eval_layerChoiceM (h : Hash) (s : BitVec 128) (gd : GoodDigest) {l : Nat} (hl : l < 4) (x y : Node) :
    evalWithAnswerFn h (layerChoiceM s (canonL3Heap h s) gd l x y) = layerChoice h s gd l x y := by
  let u := htTree l gd.posNat
  let lf := gd.htLeafAt l
  have hf := gd_htLeafAt_lt gd hl
  rw [layerChoiceM_eq,evalWithAnswerFn_bind,eval_auth0M h s gd hl,evalWithAnswerFn_bind,eval_htWotsProgram,
    layerChoice]
  cases hw : htWotsOutcome h s l u lf x y with
  | none => rw [afterCounterM,evalWithAnswerFn_pure,layerFromWots]
  | some cd =>
    obtain ⟨ctr,ds⟩ := cd
    have hv := (htWotsOutcome_some hw).2.2
    rw [afterCounterM,layerFromWots]
    by_cases hl3 : l < 3
    · rw [if_pos hl3,evalWithAnswerFn_bind]
      have pl := eval_halfWalkM h s l u lf ds 0 hv hf
      have pr := eval_halfWalkM h s l u lf ds 1 hv hf
      rw [Nat.zero_mul] at pl
      rw [Nat.one_mul] at pr
      rw [pl,evalWithAnswerFn_bind,pr,eval_afterWalkM h s l u lf ctr ds hl3 hf]
    · obtain rfl : l = 3 := by omega
      have hu : htTree 3 gd.posNat = 0 := (gd_htTree_eq gd).1
      rw [if_neg hl3,evalWithAnswerFn_bind,eval_htLeafSkipM_eq,evalWithAnswerFn_pure,canonMid h s _ hf]
      have hn : ¬ (3 < 3 ∧ padEnabled 3 = true) := fun he => hl3 he.1
      simp only [layerWhenHit_bypass_sc hn,layerOpening,if_neg hl3,hu]

theorem eval_signHtLayerWith (h : Hash) (s : BitVec 128) (gd : GoodDigest) {l : Nat} (hl : l < 4)
    (x y : Node) {α : Type} (miss : α) (good bad : HtOut → α) :
    evalWithAnswerFn h (signHtLayerWith miss good bad s (canonL3Heap h s) gd l x y) =
      (layerChoice h s gd l x y).fold miss good bad := by
  rw [signHtLayerWith_eq,evalWithAnswerFn_bind,eval_layerChoiceM h s gd hl,evalWithAnswerFn_pure]

theorem fixedQueries_signHtLayerWith {α : Type} (h : Hash) (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest)
    (l : Nat) (x y : Node) (miss : α) (good bad : HtOut → α) :
    fixedQueries h (signHtLayerWith miss good bad s hp gd l x y) =
      fixedQueries h (layerChoiceM s hp gd l x y) := by
  rw [signHtLayerWith_eq,fixedQueries_bind,fixedQueries_pure,List.append_nil]

private theorem slice_get_sc (p : ParsedSig) {off len j : Nat} (hj : j < len)
    (hb : off+j < N_MERKLE_UNCARRY) : (sliceMerkle p off len).getD j 0 = p.merkle ⟨off+j,hb⟩ := by
  simp only [sliceMerkle,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,
    Option.map_some,Option.getD_some,dif_pos hb]

private theorem mid_slot {l j : Nat} (hl : l < 4) (hj : j < htHeight l-2) :
    ∃ hb : htMerkleOff l+j < N_MERKLE_UNCARRY, ¬ shortMerkle ⟨htMerkleOff l+j,hb⟩ := by
  interval_cases l <;> simp only [htHeight,Nat.reduceSub] at hj <;> interval_cases j <;> exact ⟨by decide,by decide⟩

private theorem travel_slot {l : Nat} (hl : l < 3) :
    ∃ hb : htMerkleOff l + (htHeight l-2) < N_MERKLE_UNCARRY,
      shortMerkle ⟨htMerkleOff l + (htHeight l-2),hb⟩ ↔ padEnabled l = true := by
  interval_cases l <;> exact ⟨by decide,by decide⟩

private theorem normalizedClimb (h : Hash) (s : BitVec 128) (l u lf : Nat) (hl : l < 4)
    (hf : lf < htN l) (p : ParsedSig)
    (hm : sliceMerkle p (htMerkleOff l) (if l < 3 then htHeight l-1 else 7) = authTail h s l u lf) :
    (evalWithAnswerFn h (htVerifyClimbM l u
      (htCanonAuth0 h s l u lf :: sliceMerkle (normalizeOpening p) (htMerkleOff l) (htHeight l-2))
      (htHeight l-1) 0 lf (htTreeNode h s l u 0 lf) 0)).1 =
      frozenNode h s l u (htHeight l-1) (lf/2^(htHeight l-1)) := by
  apply eval_frozenPath_of_getD h s hl u lf hf
  intro j hj
  cases j with
  | zero =>
    change htCanonAuth0 h s l u lf = frozenNode h s l u 0 ((lf / 2^0) ^^^ 1)
    rw [pow_zero,Nat.div_one,frozenNode_leaf,htCanonAuth0]
  | succ j =>
    have hlen : htHeight l-2 ≤ (if l < 3 then htHeight l-1 else 7) := by interval_cases l <;> decide
    have hj' : j < htHeight l-2 := by omega
    obtain ⟨hb,hkeep⟩ := mid_slot hl hj'
    rw [List.getD_cons_succ,slice_get_sc _ hj' hb]
    change (if shortMerkle _ then _ else _) = _
    rw [if_neg hkeep,←slice_get_sc p (lt_of_lt_of_le hj' hlen) hb,hm]
    simp only [authTail,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_range (lt_of_lt_of_le hj' hlen),Option.map_some,Option.getD_some]

private theorem side_cases_sc {i : Nat} (hi : i < 2) : i = 0 ∨ i = 1 := by omega

private theorem side_agrees_sc (N : Nat → Node) (m : Nat) {i : Nat} (hi : i < 2)
    (ha : (N 0).toNat % m = (N 1).toNat % m) :
    (N i).toNat % m = (N (i ^^^ 1)).toNat % m := by
  rcases side_cases_sc hi with rfl | rfl
  · exact ha
  · exact ha.symm

private theorem order_halves_sc (N : Nat → Node) {i : Nat} (hi : i < 2) :
    (if i % 2 = 0 then (N i,N (i ^^^ 1)) else (N (i ^^^ 1),N i)) = (N 0,N 1) := by
  rcases side_cases_sc hi with rfl | rfl <;> rfl

private theorem topSide_lt_sc {lf : Nat} (hf : lf < 512) : lf / 256 < 2 :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr hf

private theorem lowerSide_lt_sc {l lf : Nat} (hl : l < 3) (hf : lf < htN l) :
    lf / 2^(htHeight l-1) < 2 := by
  have hh : 1 ≤ htHeight l := by interval_cases l <;> decide
  rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_succ',Nat.sub_add_cancel hh]
  exact lt_of_lt_of_le hf (htN_le_pow l)

private theorem topSib_side_sc (h : Hash) (s : BitVec 128) {lf : Nat} (hf : lf < 512) :
    (canonL3Heap h s).topSib lf = frozenNode h s 3 0 8 ((lf / 256) ^^^ 1) :=
  canonL3Heap_topSib h s hf

private theorem travelValue (h : Hash) (s : BitVec 128) (l u lf : Nat) (hl : l < 3) (p : ParsedSig)
    (hm : sliceMerkle p (htMerkleOff l) (htHeight l-1) = authTail h s l u lf)
    (won : padEnabled l = true → ∃ w, padOutcome h s l u = .found w) :
    let k := htHeight l-1
    let z := if hb : htMerkleOff l+(htHeight l-2) < N_MERKLE_UNCARRY
      then (normalizeOpening p).merkle ⟨_,hb⟩ else 0
    let x := frozenNode h s l u k (lf / 2^k)
    (lf / 2^k < 2) →
    (if padEnabled l then restoreLower z x else z) =
      frozenNode h s l u k ((lf/2^k) ^^^ 1) := by
  dsimp only
  intro hside
  obtain ⟨hb,he⟩ := travel_slot hl
  have hh : 2 ≤ htHeight l := by interval_cases l <;> decide
  have hj : htHeight l-2 < htHeight l-1 := by omega
  have old := slice_get_sc p hj hb
  rw [hm] at old
  simp only [authTail, if_pos hl,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,
    Option.map_some,Option.getD_some,show htHeight l-2+1=htHeight l-1 by omega] at old
  rw [dif_pos hb]
  unfold normalizeOpening
  dsimp only
  rw [←old]
  by_cases en : padEnabled l = true
  · rw [if_pos en,if_pos (he.mpr en)]
    obtain ⟨w,hw⟩ := won en
    have ha := frozenHalves_agree en hw
    have hn : l ≠ 3 := by omega
    rw [padMod,if_neg hn] at ha
    exact restoreLower_clear (side_agrees_sc (frozenNode h s l u (htHeight l-1)) 256 hside ha)
  · have keep : ¬ shortMerkle ⟨htMerkleOff l + (htHeight l-2),hb⟩ := fun hs => en (he.mp hs)
    rw [if_neg en,if_neg keep]

/-- Both top orientations use the same full width restoration, including its range test. -/
theorem frozenTopRestore {h : Hash} {s : BitVec 128} {w : PadSpine 3}
    (hw : padOutcome h s 3 0 = .found w) (lf : Nat) (hf : lf < 512) :
    let y := (canonL3Heap h s).topSib lf
    restoreTop ((authTopStrip y).1 / 161) (frozenNode h s 3 0 8 (lf/256)) (authTopStrip y).2 = some y := by
  dsimp only
  rw [topSib_side_sc h s hf]
  have ha := frozenHalves_agree (l := 3) (by decide) hw
  change (frozenNode h s 3 0 8 0).toNat % 161 = (frozenNode h s 3 0 8 1).toNat % 161 at ha
  exact restoreTop_strip (frozenNode_inMerkle h s 3 0 8 _)
    (side_agrees_sc (frozenNode h s 3 0 8) 161 (topSide_lt_sc hf) ha)

private theorem pair_of_fst_sc {α β : Type} {v : α × β} {x : α} (hx : v.1 = x) :
    ∃ y, v = (x,y) := by
  rcases v with ⟨a,b⟩
  exact ⟨b,congrArg (fun t => (t,b)) hx⟩

section
attribute [local irreducible] htVerifyChainsM htLeafEnd htLeafMid decodeHWotsCarry
  frozenNode canonL3Heap L3Heap.topSib

private theorem verifyChainOff_bound_sc {ly : Nat} (hly : ly < 4) :
    htChainOff ly + (htL ly-1) ≤ N_CHAINS := by
  interval_cases ly <;> decide

private theorem verifyOpening_chains_sc (h : Hash) (s : BitVec 128) (ly tree lf : Nat) (hly : ly < 4)
    (wdigs : WotsDigits) (hv : wotsValidX ly wdigs) :
    ∀ p : ParsedSig,
      p.step1 ⟨1 + ly, by unfold N_STEP1; omega⟩ = (splitStep1Chain ly wdigs ((List.range (htL ly)).map fun c => htLeafMid h s ly tree lf c wdigs)).1 →
      sliceChains p (htChainOff ly) (htL ly - 1) = (splitStep1Chain ly wdigs ((List.range (htL ly)).map fun c => htLeafMid h s ly tree lf c wdigs)).2 →
      evalWithAnswerFn h (htVerifyChainsM ly tree lf (step1Idx ly wdigs) (htChainOff ly) wdigs p (htL ly) 0 (htChainOff ly) []) =
        (List.range (htL ly)).map fun c => htLeafEnd h s ly tree lf c := by
  have hsp := splitStep1Chain_spec hv h s tree lf
  dsimp only at hsp
  intro p hs1P hchP
  have hoff := verifyChainOff_bound_sc hly
  have hs1Eq : p.step1 ⟨1 + ly, by unfold N_STEP1; omega⟩ = htLeafMid h s ly tree lf (step1Idx ly wdigs) wdigs := by
    rw [hs1P]
    have := hsp.2.2.2 (step1Idx ly wdigs) (step1Idx_lt ly wdigs)
    simpa only [↓reduceIte] using this
  have hchEq : ∀ k (hk : k < htL ly - 1), p.chains ⟨htChainOff ly + k, by omega⟩ =
      htLeafMid h s ly tree lf (if k < step1Idx ly wdigs then k else k + 1) wdigs := by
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
  have hev := eval_htVerifyChainsM h s ly tree lf (htChainOff ly) hly wdigs hv p hoff hs1Eq hchEq
    (htL ly) 0 (htChainOff ly) [] (Nat.zero_add _) (by simp)
  simpa only [List.reverse_nil, List.nil_append, Nat.zero_add] using hev

-- These four observations end at the live leaf, before either Merkle continuation.
private def VerifiedLeaf_sc (h : Hash) (gd : GoodDigest) (p : ParsedSig) (ly : Nat) (hly : ly < 4)
    (x y a0 leaf : Node) : Prop :=
  let u := htTree ly gd.posNat
  let lf := gd.htLeafAt ly
  ∃ (ds : WotsDigits) (t : Nat) (ends : List Node),
    decodeHWotsCarry ly (h (wireHWots ly u lf (p.rHt ⟨ly,hly⟩) x y)) = some (ds,t) ∧
    auth0Reconstruct ly (p.auth0Rem ⟨ly,hly⟩) t = some a0 ∧
    evalWithAnswerFn h (htVerifyChainsM ly u lf (step1Idx ly ds) (htChainOff ly) ds p
      (htL ly) 0 (htChainOff ly) []) = ends ∧
    merkleNodeOf (h (wireWotsLeaf ly u lf ends)) = leaf

private theorem sliceChains_normalize_sc (p : ParsedSig) (off len : Nat) :
    sliceChains (normalizeOpening p) off len = sliceChains p off len := rfl

private theorem verifyOpening_leaf_sc (h : Hash) (s : BitVec 128) (gd : GoodDigest) {ly : Nat} (hly : ly < 4)
    (x y : Node) (ctr : Nat) (wdigs : WotsDigits)
    (hw : htWotsOutcome h s ly (htTree ly gd.posNat) (gd.htLeafAt ly) x y = some (ctr,wdigs))
    (p : ParsedSig)
    (hr : p.rHt ⟨ly,hly⟩ = ctr)
    (ha : p.auth0Rem ⟨ly,hly⟩ = (auth0Strip ly (htCanonAuth0 h s ly (htTree ly gd.posNat) (gd.htLeafAt ly))).1)
    (hs : p.step1 ⟨1+ly,by unfold N_STEP1; omega⟩ =
      (splitStep1Chain ly wdigs ((List.range (htL ly)).map fun c => htLeafMid h s ly (htTree ly gd.posNat) (gd.htLeafAt ly) c wdigs)).1)
    (hc : sliceChains p (htChainOff ly) (htL ly-1) =
      (splitStep1Chain ly wdigs ((List.range (htL ly)).map fun c => htLeafMid h s ly (htTree ly gd.posNat) (gd.htLeafAt ly) c wdigs)).2) :
    VerifiedLeaf_sc h gd (normalizeOpening p) ly hly x y
      (htCanonAuth0 h s ly (htTree ly gd.posNat) (gd.htLeafAt ly))
      (htTreeNode h s ly (htTree ly gd.posNat) 0 (gd.htLeafAt ly)) := by
  let u := htTree ly gd.posNat
  let lf := gd.htLeafAt ly
  have hit := htWotsOutcome_some hw
  refine ⟨wdigs,(auth0Strip ly (htCanonAuth0 h s ly u lf)).2,
    (List.range (htL ly)).map (fun c => htLeafEnd h s ly u lf c),?_,?_,?_,?_⟩
  · change decodeHWotsCarry ly (h (wireHWots ly u lf (p.rHt ⟨ly,hly⟩) x y)) = _
    rw [hr]
    exact hit.2.1
  · change auth0Reconstruct ly (p.auth0Rem ⟨ly,hly⟩) _ = _
    rw [ha]
    exact auth0Reconstruct_strip ly (htTreeNode_inMerkle h s ly u 0 (lf ^^^ 1))
  · exact verifyOpening_chains_sc h s ly u lf hly wdigs hit.2.2 (normalizeOpening p) hs
      ((sliceChains_normalize_sc p _ _).trans hc)
  · rw [htTreeNode,if_pos (gd_htLeafAt_lt gd hly),htLeafRaw]

-- The verifier eliminates the WOTS matches and the returned pair while all node values
-- are variables. No proof of an exit needs to inspect the computation which produced them.
private theorem eval_verifiedLower_sc {h : Hash} {gd : GoodDigest} {p : ParsedSig}
    {ly : Nat} {hly : ly < 4} {x y a0 leaf cur sib left right : Node} (carry : Nat) (low : ly < 3)
    (pre : VerifiedLeaf_sc h gd p ly hly x y a0 leaf)
    (climb : (evalWithAnswerFn h (htVerifyClimbM ly (htTree ly gd.posNat)
      (a0 :: sliceMerkle p (htMerkleOff ly) (htHeight ly-2))
      (htHeight ly-1) 0 (gd.htLeafAt ly) leaf 0)).1 = cur)
    (read :
      let i := htMerkleOff ly + (htHeight ly-2)
      let z := if hb : i < N_MERKLE_UNCARRY then p.merkle ⟨i,hb⟩ else 0
      (if padEnabled ly then restoreLower z cur else z) = sib)
    (order : (if (gd.htLeafAt ly / 2^(htHeight ly-1)) % 2 = 0 then (cur,sib) else (sib,cur)) = (left,right)) :
    evalWithAnswerFn h (verifyHtLayerM gd p carry ly hly x y) = some ((left,right),0) := by
  obtain ⟨ds,t,ends,decode,reconstruct,chains,leafEq⟩ := pre
  obtain ⟨raw,pair⟩ := pair_of_fst_sc climb
  unfold verifyHtLayerM
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,decode]
  dsimp only
  rw [reconstruct]
  dsimp only
  rw [evalWithAnswerFn_bind,chains,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,leafEq,
    if_pos low,evalWithAnswerFn_bind,pair]
  dsimp only
  rw [evalWithAnswerFn_pure,read,order]

private theorem eval_verifiedTop_sc {h : Hash} {gd : GoodDigest} {p : ParsedSig}
    {ly : Nat} {hly : ly < 4} {x y a0 leaf cur sib left right : Node} (carry : Nat) (high : ¬ ly < 3)
    (pre : VerifiedLeaf_sc h gd p ly hly x y a0 leaf)
    (climb : (evalWithAnswerFn h (htVerifyClimbM 3 0 (a0 :: sliceMerkle p (htMerkleOff 3) 7)
      8 0 (gd.htLeafAt ly) leaf 0)).1 = cur)
    (restore : restoreTop p.authTopRem cur carry = some sib)
    (order : (if (gd.htLeafAt ly / 256) % 2 = 0 then (cur,sib) else (sib,cur)) = (left,right)) :
    evalWithAnswerFn h (verifyHtLayerM gd p carry ly hly x y) =
      some ((0,0),h (wireH 3 0 0 8 left right)) := by
  obtain ⟨ds,t,ends,decode,reconstruct,chains,leafEq⟩ := pre
  obtain ⟨raw,pair⟩ := pair_of_fst_sc climb
  unfold verifyHtLayerM
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,decode]
  dsimp only
  rw [reconstruct]
  dsimp only
  rw [evalWithAnswerFn_bind,chains,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,leafEq,
    if_neg high,evalWithAnswerFn_bind,pair]
  dsimp only
  rw [restore]
  dsimp only
  rw [order,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_pure]

private theorem verifyOpening_top_sc (h : Hash) (s : BitVec 128) (gd : GoodDigest) (hl : 3 < 4)
    (x y : Node) (p : ParsedSig)
    (pre : VerifiedLeaf_sc h gd (normalizeOpening p) 3 hl x y
      (htCanonAuth0 h s 3 0 (gd.htLeafAt 3)) (htTreeNode h s 3 0 0 (gd.htLeafAt 3)))
    (hm : sliceMerkle p (htMerkleOff 3) 7 = authTail h s 3 0 (gd.htLeafAt 3))
    (won : ∃ w, padOutcome h s 3 0 = .found w)
    (hq : p.authTopRem = (authTopStrip ((canonL3Heap h s).topSib gd.lf3.val)).1) :
    evalWithAnswerFn h (verifyHtLayerM gd (normalizeOpening p) (authTopStrip ((canonL3Heap h s).topSib gd.lf3.val)).2
      3 hl x y) = some ((0,0),htRoot3Raw h s) := by
  have hf := gd_htLeafAt_lt gd hl
  have hp : gd.htLeafAt 3 < 512 := lt_of_lt_of_le hf (by decide)
  have k8 : htHeight 3 - 1 = 8 := by decide
  have k7 : htHeight 3 - 2 = 7 := by decide
  have divisor : (2 : Nat)^8 = 256 := by decide
  have cl := normalizedClimb h s 3 0 (gd.htLeafAt 3) hl hf p hm
  simp only [k7,k8,divisor] at cl
  obtain ⟨w,hw⟩ := won
  have quot : (normalizeOpening p).authTopRem = (authTopStrip ((canonL3Heap h s).topSib gd.lf3.val)).1 / 161 :=
    congrArg (· / 161) hq
  have restored : restoreTop (normalizeOpening p).authTopRem (frozenNode h s 3 0 8 (gd.htLeafAt 3 / 256))
      (authTopStrip ((canonL3Heap h s).topSib gd.lf3.val)).2 =
        some (frozenNode h s 3 0 8 ((gd.htLeafAt 3 / 256) ^^^ 1)) := by
    rw [quot]
    exact (frozenTopRestore hw (gd.htLeafAt 3) hp).trans (congrArg some (topSib_side_sc h s hp))
  rw [htRoot3Raw,frozenRootRaw,k8]
  exact eval_verifiedTop_sc _ (Nat.lt_irrefl 3) pre cl restored
    (order_halves_sc (frozenNode h s 3 0 8) (topSide_lt_sc hp))

private theorem verifyOpening (h : Hash) (s : BitVec 128) (gd : GoodDigest) {ly : Nat} (hly : ly < 4)
    (x y : Node) (ctr : Nat) (wdigs : WotsDigits)
    (hw : htWotsOutcome h s ly (htTree ly gd.posNat) (gd.htLeafAt ly) x y = some (ctr,wdigs))
    (p : ParsedSig)
    (hr : p.rHt ⟨ly,hly⟩ = ctr)
    (ha : p.auth0Rem ⟨ly,hly⟩ = (auth0Strip ly (htCanonAuth0 h s ly (htTree ly gd.posNat) (gd.htLeafAt ly))).1)
    (hs : p.step1 ⟨1+ly,by unfold N_STEP1; omega⟩ =
      (splitStep1Chain ly wdigs ((List.range (htL ly)).map fun c => htLeafMid h s ly (htTree ly gd.posNat) (gd.htLeafAt ly) c wdigs)).1)
    (hc : sliceChains p (htChainOff ly) (htL ly-1) =
      (splitStep1Chain ly wdigs ((List.range (htL ly)).map fun c => htLeafMid h s ly (htTree ly gd.posNat) (gd.htLeafAt ly) c wdigs)).2)
    (hm : sliceMerkle p (htMerkleOff ly) (if ly < 3 then htHeight ly-1 else 7) =
      authTail h s ly (htTree ly gd.posNat) (gd.htLeafAt ly))
    (won : padEnabled ly = true → ∃ w, padOutcome h s ly (htTree ly gd.posNat) = .found w)
    (hq : ly = 3 → p.authTopRem = (authTopStrip ((canonL3Heap h s).topSib gd.lf3.val)).1) :
    evalWithAnswerFn h (verifyHtLayerM gd (normalizeOpening p) (authTopStrip ((canonL3Heap h s).topSib gd.lf3.val)).2
      ly hly x y) = if ly < 3 then some (htCanonCur h s gd (ly+1),0) else some ((0,0),htRoot3Raw h s) := by
  have pre := verifyOpening_leaf_sc h s gd hly x y ctr wdigs hw p hr ha hs hc
  by_cases low : ly < 3
  · rw [if_pos low,htCanonCur]
    have hf := gd_htLeafAt_lt gd hly
    have side := lowerSide_lt_sc low hf
    have cl := normalizedClimb h s ly (htTree ly gd.posNat) (gd.htLeafAt ly) hly hf p hm
    rw [if_pos low] at hm
    have read := travelValue h s ly (htTree ly gd.posNat) (gd.htLeafAt ly) low p hm won side
    exact eval_verifiedLower_sc _ low pre cl read
      (order_halves_sc (frozenNode h s ly (htTree ly gd.posNat) (htHeight ly-1)) side)
  · obtain rfl : ly = 3 := by omega
    have tree0 := (gd_htTree_eq gd).1
    rw [tree0] at pre hm won
    rw [if_neg low] at hm ⊢
    exact verifyOpening_top_sc h s gd hly x y p pre hm (won (by decide)) (hq rfl)

end

/-- The bridge on a bound output; a structural miss and a WOTS miss have different evidence. -/
def LayerSpec (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) (ly : Nat) (hly : ly < 4)
    (curL curR : Node) : PadResult (Option HtOut) → Prop
  | .exhausted => ly < 3 ∧ padEnabled ly = true ∧ padOutcome h skSeed ly (htTree ly gd.posNat) = .exhausted
  | .found none => htLayerFailsAt h skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR
  | .found (some (rCtr,a0Rem,s1Nd,restChs,midAuth,nextL,nextR)) =>
        ¬ htLayerFailsAt h skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR ∧
        rCtr < htMaxCtr ly ∧
        a0Rem < htAuth0HiRadix ly * 2 ^ 104 ∧
        InStep1 s1Nd ∧
        restChs.length = htL ly - 1 ∧
        (∀ x ∈ restChs, InChain x) ∧
        midAuth.length = (if ly < 3 then htHeight ly - 1 else 7) ∧
        (∀ x ∈ midAuth, InMerkle x) ∧
        (ly < 3 → nextL = frozenNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 0 ∧
                  nextR = frozenNode h skSeed ly (htTree ly gd.posNat) (htHeight ly - 1) 1) ∧
        (∀ p : ParsedSig,
          p.rHt ⟨ly, hly⟩ = rCtr →
          p.auth0Rem ⟨ly, hly⟩ = a0Rem →
          p.step1 ⟨1 + ly, by unfold N_STEP1; omega⟩ = s1Nd →
          sliceChains p (htChainOff ly) (htL ly - 1) = restChs →
          sliceMerkle p (htMerkleOff ly) (if ly < 3 then htHeight ly - 1 else 7) = midAuth →
          (ly = 3 → p.authTopRem = (authTopStrip ((canonL3Heap h skSeed).topSib gd.lf3.val)).1 ∧
            ∃ w, padOutcome h skSeed 3 0 = .found w) →
          evalWithAnswerFn h (verifyHtLayerM gd (normalizeOpening p) (authTopStrip ((canonL3Heap h skSeed).topSib gd.lf3.val)).2 ly hly curL curR) =
            if ly < 3 then some ((nextL, nextR), 0) else some ((0, 0), htRoot3Raw h skSeed))

private theorem usableSpec (h : Hash) (s : BitVec 128) (gd : GoodDigest) {l : Nat} (hl : l < 4)
    (x y : Node) {ctr : Nat} {ds : WotsDigits}
    (hw : htWotsOutcome h s l (htTree l gd.posNat) (gd.htLeafAt l) x y = some (ctr,ds))
    (usable : l < 3 → padEnabled l = true → ∃ w, padOutcome h s l (htTree l gd.posNat) = .found w) :
    LayerSpec h s gd l hl x y (.found (some (layerOpening h s l (htTree l gd.posNat) (gd.htLeafAt l) ctr ds))) := by
  obtain ⟨hctr,_,hv⟩ := htWotsOutcome_some hw
  have hcs := splitStep1Chain_spec hv h s (htTree l gd.posNat) (gd.htLeafAt l)
  dsimp only at hcs
  unfold layerOpening LayerSpec
  dsimp only
  refine ⟨(by intro he; change _ = none at he; rw [hw] at he; cases he),hctr,auth0Strip_rem_lt hl (htTreeNode_inMerkle ..),
    hcs.1,hcs.2.1,hcs.2.2.1,by simp only [authTail,List.length_map,List.length_range],?_,?_,?_⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    apply frozenNode_inMerkle
  · intro hl3; rw [if_pos hl3,if_pos hl3]; exact ⟨rfl,rfl⟩
  · intro p hr ha hs hc hm ht
    have won : padEnabled l = true → ∃ w, padOutcome h s l (htTree l gd.posNat) = .found w := by
      intro en
      by_cases hlo : l < 3
      · exact usable hlo en
      · obtain rfl : l = 3 := by omega
        rw [(gd_htTree_eq gd).1]; exact (ht rfl).2
    have he := verifyOpening h s gd hl x y ctr ds hw p hr ha hs hc hm won (fun e => (ht e).1)
    by_cases hlo : l < 3
    · simpa only [if_pos hlo,htCanonCur] using he
    · rw [if_neg hlo] at he ⊢; exact he

theorem eval_signHtLayerM_spec (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest)
    {ly : Nat} (hly : ly < 4) (curL curR : Node) :
    ∀ res, evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd ly curL curR) = res →
      LayerSpec h skSeed gd ly hly curL curR res := by
  intro res he
  rw [signHtLayerM, eval_signHtLayerWith h skSeed gd hly,layerChoice] at he
  cases hw : htWotsOutcome h skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) curL curR with
  | none => rw [hw,layerFromWots,LayerChoice.fold] at he; rw [←he]; exact hw
  | some cd =>
    obtain ⟨ctr,ds⟩ := cd
    rw [hw,layerFromWots] at he
    by_cases hen : ly < 3 ∧ padEnabled ly = true
    · cases hp : padOutcome h skSeed ly (htTree ly gd.posNat) with
      | exhausted =>
        rw [hp,layerWhenHit_exhausted_sc hen,LayerChoice.fold] at he
        rw [←he]; exact ⟨hen.1,hen.2,hp⟩
      | found w =>
        rw [hp,layerWhenHit_found_sc,LayerChoice.fold] at he
        rw [←he]; exact usableSpec h skSeed gd hly _ _ hw (fun _ _ => ⟨w,hp⟩)
    · rw [layerWhenHit_bypass_sc hen,LayerChoice.fold] at he
      rw [←he]; exact usableSpec h skSeed gd hly _ _ hw (fun h1 h2 => (hen ⟨h1,h2⟩).elim)

theorem eval_signHtLayerM_pad_exhausted {h : Hash} {s : BitVec 128} {gd : GoodDigest} {l : Nat}
    {x y : Node} {ctr : Nat} {ds : WotsDigits} (hl : l < 3) (en : padEnabled l = true)
    (hit : htWotsOutcome h s l (htTree l gd.posNat) (gd.htLeafAt l) x y = some (ctr,ds))
    (hp : padOutcome h s l (htTree l gd.posNat) = .exhausted) :
    evalWithAnswerFn h (signHtLayerM s (canonL3Heap h s) gd l x y) = .exhausted := by
  rw [signHtLayerM,eval_signHtLayerWith h s gd (by omega : l < 4),layerChoice,hit,
    layerFromWots,hp,layerWhenHit_exhausted_sc ⟨hl,en⟩,LayerChoice.fold]

theorem eval_signHtLayerM_usable_won {h : Hash} {s : BitVec 128} {gd : GoodDigest} {l : Nat}
    {x y : Node} {out : HtOut} (hl : l < 3) (en : padEnabled l = true)
    (hs : evalWithAnswerFn h (signHtLayerM s (canonL3Heap h s) gd l x y) = .found (some out)) :
    ∃ w, padOutcome h s l (htTree l gd.posNat) = .found w := by
  cases hp : padOutcome h s l (htTree l gd.posNat) with
  | found w => exact ⟨w,rfl⟩
  | exhausted =>
    cases hw : htWotsOutcome h s l (htTree l gd.posNat) (gd.htLeafAt l) x y with
    | none =>
      rw [signHtLayerM,eval_signHtLayerWith h s gd (by omega : l < 4),layerChoice,hw,layerFromWots,LayerChoice.fold] at hs
      cases hs
    | some cd =>
      obtain ⟨ctr,ds⟩ := cd
      rw [eval_signHtLayerM_pad_exhausted hl en hw hp] at hs
      cases hs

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

theorem eval_signAttemptM_spec (h : Hash) (skSeed : BitVec 128) (msg : Message) (r : RVal) (gd : GoodDigest) :
    ∀ res, evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) r gd) = res →
    match (generalizing := false) res with
    | .exhausted => True
    | .found (.inl failedLayer) =>
        (failedLayer = 3 → htLayerFails3 h skSeed gd.lf3.val) ∧
        (failedLayer = 2 → htLayerFails2 h skSeed gd.lf3.val gd.lf2.val)
    | .found (.inr sig) =>
        (¬ htLayerFails3 h skSeed gd.lf3.val ∧ ¬ htLayerFails2 h skSeed gd.lf3.val gd.lf2.val) ∧
        (decodeHMsgTarget (fun lf3 => (authTopStrip ((canonL3Heap h skSeed).topSib lf3)).2) (h (wireHMsg r msg)) = some gd →
          (∃ w, padOutcome h skSeed 3 0 = .found w) →
          evalWithAnswerFn h (verifyIdeal (pkRootOf (htRoot3Raw h skSeed)) msg sig) = true) := by
  intro res hres; subst hres
  obtain ⟨hbgsTop, hbgsS1, hbgsELen, hbgsECh, hbgsMLen, hbgsMMk, hbgsVFn⟩ := eval_bgsSignFtsM_spec h skSeed gd
  unfold signAttemptM signAttemptWith; dsimp only
  rw [evalWithAnswerFn_bind]
  generalize evalWithAnswerFn h (bgsSignFtsM skSeed gd) = bgsRes at hbgsTop hbgsS1 hbgsELen hbgsECh hbgsMLen hbgsMMk hbgsVFn ⊢
  rcases bgsRes with ⟨⟨bgsL, bgsR⟩, step1G, bgsEdges, bgsMk⟩
  dsimp only at hbgsTop hbgsS1 hbgsELen hbgsECh hbgsMLen hbgsMMk hbgsVFn ⊢
  rw [evalWithAnswerFn_bind]
  generalize hs0 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 0 bgsL bgsR) = res0
  have hl0 := eval_signHtLayerM_spec h skSeed gd (by decide : 0 < 4) bgsL bgsR res0 hs0
  clear hs0
  cases res0 with
  | exhausted => rw [evalWithAnswerFn_pure]; trivial
  | found opt => cases opt with
    | none =>
      rw [evalWithAnswerFn_pure]; dsimp only; exact ⟨(fun he => by cases he), (fun he => by cases he)⟩
    | some o0 =>
      rcases o0 with ⟨r0, a0, s0, c0, m0, l0, r0n⟩
      rcases hl0 with ⟨_,hr0Lt,ha0Lt,hs0S1,hc0Len,hc0Ch,hm0Len,hm0Mk,_,hv0Fn⟩
      rw [evalWithAnswerFn_bind]
      generalize hs1 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 1 l0 r0n) = res1
      have hl1 := eval_signHtLayerM_spec h skSeed gd (by decide : 1 < 4) l0 r0n res1 hs1
      clear hs1
      cases res1 with
      | exhausted => rw [evalWithAnswerFn_pure]; trivial
      | found opt => cases opt with
        | none =>
          rw [evalWithAnswerFn_pure]; dsimp only; exact ⟨(fun he => by cases he), (fun he => by cases he)⟩
        | some o1 =>
          rcases o1 with ⟨r1, a1, s1, c1, m1, l1, r1n⟩
          rcases hl1 with ⟨_,hr1Lt,ha1Lt,hs1S1,hc1Len,hc1Ch,hm1Len,hm1Mk,next1,hv1Fn⟩
          have hl1Top := next1 (by decide)
          rw [evalWithAnswerFn_bind]
          generalize hs2 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 2 l1 r1n) = res2
          have hl2 := eval_signHtLayerM_spec h skSeed gd (by decide : 2 < 4) l1 r1n res2 hs2
          clear hs2
          cases res2 with
          | exhausted => rw [evalWithAnswerFn_pure]; trivial
          | found opt => cases opt with
            | none =>
              rw [evalWithAnswerFn_pure]; dsimp only
              refine ⟨(fun he => by cases he), fun _ => ?_⟩
              unfold htLayerFails2
              change htLayerFailsAt h skSeed 2 (htTree 2 gd.posNat) (gd.htLeafAt 2) l1 r1n at hl2
              rw [hl1Top.1, hl1Top.2, (gd_htTree_eq gd).2.1, (gd_htTree_eq gd).2.2] at hl2
              exact hl2
            | some o2 =>
              rcases o2 with ⟨r2, a2, s2, c2, m2, l2, r2n⟩
              rcases hl2 with ⟨hnot2Raw,hr2Lt,ha2Lt,hs2S1,hc2Len,hc2Ch,hm2Len,hm2Mk,next2,hv2Fn⟩
              have hl2Top := next2 (by decide)
              rw [evalWithAnswerFn_bind]
              generalize hs3 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 3 l2 r2n) = res3
              have hl3 := eval_signHtLayerM_spec h skSeed gd (by decide : 3 < 4) l2 r2n res3 hs3
              clear hs3
              cases res3 with
              | exhausted => rw [evalWithAnswerFn_pure]; trivial
              | found opt => cases opt with
                | none =>
                  rw [evalWithAnswerFn_pure]; dsimp only
                  refine ⟨fun _ => ?_, (fun he => by cases he)⟩
                  unfold htLayerFails3
                  change htLayerFailsAt h skSeed 3 (htTree 3 gd.posNat) (gd.htLeafAt 3) l2 r2n at hl3
                  rw [hl2Top.1, hl2Top.2, (gd_htTree_eq gd).1, (gd_htTree_eq gd).2.1] at hl3
                  exact hl3
                | some o3 =>
                  rcases o3 with ⟨r3, a3, s3, c3, m3, _, _⟩
                  rcases hl3 with ⟨hnot3Raw,hr3Lt,ha3Lt,hs3S1,hc3Len,hc3Ch,hm3Len,hm3Mk,_,hv3Fn⟩
                  rw [evalWithAnswerFn_pure]; dsimp only
                  have hnot3 : ¬ htLayerFails3 h skSeed gd.lf3.val := by
                    unfold htLayerFails3
                    rw [hl2Top.1, hl2Top.2, (gd_htTree_eq gd).1, (gd_htTree_eq gd).2.1] at hnot3Raw
                    exact hnot3Raw
                  have hnot2 : ¬ htLayerFails2 h skSeed gd.lf3.val gd.lf2.val := by
                    unfold htLayerFails2
                    rw [hl1Top.1, hl1Top.2, (gd_htTree_eq gd).2.1, (gd_htTree_eq gd).2.2] at hnot2Raw
                    exact hnot2Raw
                  refine ⟨⟨hnot3, hnot2⟩, fun hmsg topWon => ?_⟩
                  set ps := mkParsedSig r [r0, r1, r2, r3] (authTopStrip ((canonL3Heap h skSeed).topSib gd.lf3.val)).1
                    [a0, a1, a2, a3] [step1G, s0, s1, s2, s3]
                    (bgsEdges ++ c0 ++ c1 ++ c2 ++ c3) (bgsMk ++ m0 ++ m1 ++ m2 ++ m3)
                  have htopM : InMerkle ((canonL3Heap h skSeed).topSib gd.lf3.val) := by
                    rw [canonL3Heap_topSib h skSeed (lt_of_lt_of_le gd.lf3.isLt (by decide))]
                    exact frozenNode_inMerkle _ _ _ _ _ _
                  have hm0L : m0.length = 9 := by simpa [htHeight] using hm0Len
                  have hm1L : m1.length = 9 := by simpa [htHeight] using hm1Len
                  have hm2L : m2.length = 8 := by simpa [htHeight] using hm2Len
                  have hm3L : m3.length = 7 := by simpa [htHeight] using hm3Len
                  have hch5 := getD_append5 hbgsELen hc0Len hc1Len hc2Len hc3Len
                  have hmk5 := getD_append5_mk hbgsMLen hm0L hm1L hm2L hm3L
                  have henc : Encodable (wideForPack ps) := by
                    refine ⟨?_, authTopStrip_stage_lt htopM, ?_, ?_, ?_, ?_⟩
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
                  have hbgsV := hbgsVFn (normalizeOpening ps) rfl
                    (hsc 0 46 bgsEdges (by decide) hbgsELen hch5.2.1)
                    ((sliceMerkle_normalize_bgs ps).trans (hsm 0 4 bgsMk (by decide) hbgsMLen hmk5.2.1))
                  have hv0 := hv0Fn ps rfl rfl rfl
                    (hsc 46 21 c0 (by decide) hc0Len hch5.2.2.1)
                    (hsm 4 9 m0 (by decide) hm0L hmk5.2.2.1) (by intro e; cases e)
                  have hv1 := hv1Fn ps rfl rfl rfl
                    (hsc 67 21 c1 (by decide) hc1Len hch5.2.2.2.1)
                    (hsm 13 9 m1 (by decide) hm1L hmk5.2.2.2.1) (by intro e; cases e)
                  have hv2 := hv2Fn ps rfl rfl rfl
                    (hsc 88 20 c2 (by decide) hc2Len hch5.2.2.2.2.1)
                    (hsm 22 8 m2 (by decide) hm2L hmk5.2.2.2.2.1) (by intro e; cases e)
                  have hv3 := hv3Fn ps rfl rfl rfl
                    (hsc 108 21 c3 (by decide) hc3Len hch5.2.2.2.2.2)
                    (hsm 30 7 m3 (by decide) hm3L hmk5.2.2.2.2.2) (fun _ => ⟨rfl,topWon⟩)
                  simp only [show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide,
                    show (2 : Nat) < 3 by decide, show ¬ ((3 : Nat) < 3) by decide, ↓reduceIte] at hv0 hv1 hv2 hv3
                  have hmsgCarry : decodeHMsgCarry (h (wireHMsg r msg)) =
                      some (gd, (authTopStrip ((canonL3Heap h skSeed).topSib gd.lf3.val)).2) :=
                    (decodeHMsgTarget_some_iff (fun lf3 => (authTopStrip ((canonL3Heap h skSeed).topSib lf3)).2)
                      (h (wireHMsg r msg)) gd).mp hmsg
                  unfold verifyIdeal; dsimp only
                  rw [decodeCompactSig_encodeCompactSig ps henc]; dsimp only
                  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
                  change evalWithAnswerFn h (match decodeHMsgCarry (h (wireHMsg r msg)) with | none => pure false | some (gd', c') => _) = true
                  rw [hmsgCarry]; dsimp only
                  rw [evalWithAnswerFn_bind, hbgsV, ← hbgsTop]; dsimp only
                  rw [evalWithAnswerFn_bind, hv0]; dsimp only
                  rw [evalWithAnswerFn_bind, hv1]; dsimp only
                  rw [evalWithAnswerFn_bind, hv2]; dsimp only
                  rw [evalWithAnswerFn_bind, hv3]; dsimp only
                  rw [evalWithAnswerFn_pure, beq_self_eq_true]

/-- Seed form used inside the retry loop; PadGood supplies exactly this predicate. -/
def SeedPadGood (h : Hash) (s : BitVec 128) : Prop :=
  ∀ gd : GoodDigest, ∀ l : Fin D_LAYERS, padEnabled l.val = true →
    ∃ w, padOutcome h s l.val (htTree l.val gd.posNat) = .found w

structure RunAgrees {α : Type} (h : Hash) (p : OracleComp HashSpec (PadResult α))
    (q : OracleComp HashSpec α) : Prop where
  result : evalWithAnswerFn h p = .found (evalWithAnswerFn h q)
  trace : fixedQueries h p = fixedQueries h q

private theorem agrees_pure {α : Type} (h : Hash) (v : α) :
    RunAgrees h (pure (.found v)) (pure v) := ⟨rfl,rfl⟩

private theorem agrees_prefix {α β : Type} (h : Hash) (p : OracleComp HashSpec β)
    (f : β → OracleComp HashSpec (PadResult α)) (g : β → OracleComp HashSpec α)
    (hf : ∀ v, RunAgrees h (f v) (g v)) : RunAgrees h (p >>= f) (p >>= g) := by
  constructor
  · rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,(hf _).result]
  · rw [fixedQueries_bind,fixedQueries_bind,(hf _).trace]

theorem layer_agrees (h : Hash) (s : BitVec 128) (hg : SeedPadGood h s) (gd : GoodDigest)
    {l : Nat} (hl : l < 4) (x y : Node) :
    RunAgrees h (signHtLayerM s (canonL3Heap h s) gd l x y)
      (signHtLayerWith none some some s (canonL3Heap h s) gd l x y) := by
  constructor
  · rw [signHtLayerM,eval_signHtLayerWith h s gd hl,eval_signHtLayerWith h s gd hl]
    unfold layerChoice
    cases htWotsOutcome h s l (htTree l gd.posNat) (gd.htLeafAt l) x y with
    | none => rfl
    | some cd =>
      obtain ⟨ctr,ds⟩ := cd
      rw [layerFromWots]
      by_cases hen : l < 3 ∧ padEnabled l = true
      · obtain ⟨w,hw⟩ := hg gd ⟨l,hl⟩ hen.2
        change padOutcome h s l (htTree l gd.posNat) = .found w at hw
        simp only [hw,layerWhenHit_found_sc,LayerChoice.fold]
      · simp only [layerWhenHit_bypass_sc hen,LayerChoice.fold]
  · rw [signHtLayerM,fixedQueries_signHtLayerWith,fixedQueries_signHtLayerWith]

private theorem agrees_next {α : Type} (h : Hash) (s : BitVec 128) (hg : SeedPadGood h s) (gd : GoodDigest)
    (l : Nat) (hl : l < 4) (x y : Node) (miss : α) (f : HtOut → OracleComp HashSpec (PadResult α))
    (g : HtOut → OracleComp HashSpec α) (hn : ∀ v, RunAgrees h (f v) (g v)) :
    RunAgrees h (do match ← signHtLayerM s (canonL3Heap h s) gd l x y with
                    | .exhausted => pure .exhausted
                    | .found none => pure (.found miss)
                    | .found (some o) => f o)
                (do match ← signHtLayerWith none some some s (canonL3Heap h s) gd l x y with
                    | none => pure miss
                    | some o => g o) := by
  have hh := layer_agrees h s hg gd hl x y
  constructor
  · rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,hh.result]
    generalize evalWithAnswerFn h (signHtLayerWith none some some s (canonL3Heap h s) gd l x y) = z
    cases z with
    | none => exact (agrees_pure h miss).result
    | some v => exact (hn v).result
  · rw [fixedQueries_bind,fixedQueries_bind,hh.trace,hh.result]
    apply congrArg (List.append _)
    generalize evalWithAnswerFn h (signHtLayerWith none some some s (canonL3Heap h s) gd l x y) = z
    cases z with
    | none => exact (agrees_pure h miss).trace
    | some v => exact (hn v).trace

theorem signAttempt_agrees (h : Hash) (s : BitVec 128) (hg : SeedPadGood h s) (r : RVal) (gd : GoodDigest) :
    RunAgrees h (signAttemptM s (canonL3Heap h s) r gd) (signAttemptTotalM s (canonL3Heap h s) r gd) := by
  unfold signAttemptM signAttemptTotalM signAttemptWith
  apply agrees_prefix
  rintro ⟨⟨x,y⟩,guard,edges,mk⟩
  apply agrees_next h s hg gd 0 (by decide); rintro ⟨_,_,_,_,_,_,_⟩
  apply agrees_next h s hg gd 1 (by decide); rintro ⟨_,_,_,_,_,_,_⟩
  apply agrees_next h s hg gd 2 (by decide); rintro ⟨_,_,_,_,_,_,_⟩
  apply agrees_next h s hg gd 3 (by decide); rintro ⟨_,_,_,_,_,_,_⟩
  apply agrees_pure

def MemoSound (h : Hash) (skSeed : BitVec 128) (badL3 : List Nat) (badL2 : List (Nat × Nat)) : Prop :=
  (∀ lf3 ∈ badL3, htLayerFails3 h skSeed lf3) ∧
  (∀ p ∈ badL2, htLayerFails2 h skSeed p.1 p.2)

private theorem memoSound_empty (h : Hash) (skSeed : BitVec 128) : MemoSound h skSeed [] [] :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

private theorem sublist_sum_le : ∀ {l1 l2 : List Nat}, l1.Sublist l2 → l1.sum ≤ l2.sum
  | _, _, .slnil => le_rfl
  | _, _, .cons _ h => le_trans (sublist_sum_le h) (Nat.le_add_left _ _)
  | _, _, .cons_cons _ h => Nat.add_le_add_left (sublist_sum_le h) _

theorem eval_signTryLoopMemo_eq_plain (h : Hash) (skSeed : BitVec 128) (msg : Message) (r0 : RVal) (hg : SeedPadGood h skSeed) :
    ∀ fuel trial rejCnt badL3 badL2, MemoSound h skSeed badL3 badL2 →
      evalWithAnswerFn h (signTryLoopMemo skSeed msg (canonL3Heap h skSeed) r0 fuel trial rejCnt badL3 badL2) = none ∨
      evalWithAnswerFn h (signTryLoopMemo skSeed msg (canonL3Heap h skSeed) r0 fuel trial rejCnt badL3 badL2) =
        evalWithAnswerFn h (signTryLoopPlain skSeed msg (canonL3Heap h skSeed) r0 fuel trial) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; left; rw [signTryLoopMemo,evalWithAnswerFn_pure]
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
      have agree := signAttempt_agrees h skSeed hg (rAt r0 trial) gd
      by_cases hskip : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
      · rw [if_pos hskip, evalWithAnswerFn_bind]
        cases ha : evalWithAnswerFn h (signAttemptTotalM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
        | inl _ => exact ih (trial + 1) rejCnt badL3 badL2 hm
        | inr sig =>
          have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ (agree.result.trans (congrArg PadResult.found ha))
          simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hskip
          rcases hskip with h3 | h2
          · exact absurd (hm.1 _ h3) hatt.1.1
          · exact absurd (hm.2 _ h2) hatt.1.2
      · rw [if_neg hskip, evalWithAnswerFn_bind, evalWithAnswerFn_bind,agree.result]
        cases ha : evalWithAnswerFn h (signAttemptTotalM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
        | inr sig => exact Or.inr rfl
        | inl fl =>
          have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ (agree.result.trans (congrArg PadResult.found ha))
          dsimp only
          by_cases hcap : rejCnt + 1 > REJ_CAP
          · left; rw [if_pos hcap,evalWithAnswerFn_pure]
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

theorem queryTrace_signTryLoopMemo_sublist (h : Hash) (skSeed : BitVec 128) (msg : Message) (r0 : RVal) (hg : SeedPadGood h skSeed) :
    ∀ fuel trial rejCnt badL3 badL2, MemoSound h skSeed badL3 badL2 →
      (queryTrace h (signTryLoopMemo skSeed msg (canonL3Heap h skSeed) r0 fuel trial rejCnt badL3 badL2)).Sublist
        (queryTrace h (signTryLoopPlain skSeed msg (canonL3Heap h skSeed) r0 fuel trial)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro trial rejCnt badL3 badL2 _
    simpa only [signTryLoopMemo,signTryLoopPlain,queryTrace_pure] using
      (List.Sublist.slnil : ([] : List Query).Sublist [])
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
      have agree := signAttempt_agrees h skSeed hg (rAt r0 trial) gd
      by_cases hskip : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
      · rw [if_pos hskip, queryTrace_bind]
        cases ha : evalWithAnswerFn h (signAttemptTotalM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
        | inl _ =>
          exact (ih (trial + 1) rejCnt badL3 badL2 hm).trans (List.sublist_append_right _ _)
        | inr sig =>
          have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ (agree.result.trans (congrArg PadResult.found ha))
          simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hskip
          rcases hskip with h3 | h2
          · exact absurd (hm.1 _ h3) hatt.1.1
          · exact absurd (hm.2 _ h2) hatt.1.2
      · have htrace := agree.trace
        unfold fixedQueries at htrace
        rw [if_neg hskip, queryTrace_bind, queryTrace_bind, htrace, agree.result]
        refine (List.Sublist.refl _).append ?_
        cases ha : evalWithAnswerFn h (signAttemptTotalM skSeed (canonL3Heap h skSeed) (rAt r0 trial) gd) with
        | inr sig => exact List.Sublist.refl _
        | inl fl =>
          have hatt := eval_signAttemptM_spec h skSeed msg (rAt r0 trial) gd _ (agree.result.trans (congrArg PadResult.found ha))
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


theorem eval_signIdealWithFuel_eq_plain (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) (hg : PadGood h sk) :
    evalWithAnswerFn h (signIdealWithFuel fuel sk m) = none ∨
    evalWithAnswerFn h (signIdealWithFuel fuel sk m) = evalWithAnswerFn h (signIdealPlainWithFuel fuel sk m) := by
  cases hw : padOutcome h (skSeedOf sk) 3 0 with
  | exhausted => exact Or.inl (eval_signMemoWithFuel_exhausted h sk m fuel hw)
  | found w =>
    rw [eval_signMemoWithFuel_found h sk m fuel hw,eval_signPlainWithFuel_found h sk m fuel hw]
    exact eval_signTryLoopMemo_eq_plain h _ m _ hg fuel 0 0 [] [] (memoSound_empty ..)

theorem eval_signIdeal_eq_plain (h : Hash) (sk : SecretKey) (msg : Message) (hg : PadGood h sk) :
    evalWithAnswerFn h (signIdeal sk msg) = none ∨
    evalWithAnswerFn h (signIdeal sk msg) = evalWithAnswerFn h (signIdealPlain sk msg) :=
  eval_signIdealWithFuel_eq_plain h sk msg M_FTS hg

theorem queryTrace_signIdealWithFuel_sublist (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) (hg : PadGood h sk) :
    (fixedQueries h (signIdealWithFuel fuel sk m)).Sublist (fixedQueries h (signIdealPlainWithFuel fuel sk m)) := by
  unfold signIdealWithFuel signIdealPlainWithFuel
  rw [withSigningHeap_eq,withSigningHeap_eq,fixedQueries_bind,fixedQueries_bind]
  apply (List.Sublist.refl _).append
  cases hw : padOutcome h (skSeedOf sk) 3 0 with
  | exhausted =>
    rw [eval_buildL3HeapM_exhausted hw]; exact List.Sublist.refl _
  | found w =>
    rw [eval_buildL3HeapM_found hw,signingFinish,signingFinish,fixedQueries_bind,fixedQueries_bind,evalWithAnswerFn_hQuery]
    exact (List.Sublist.refl _).append (queryTrace_signTryLoopMemo_sublist h _ m _ hg fuel 0 0 [] [] (memoSound_empty ..))

theorem compBlocks_signIdealWithFuel_le_plain (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat) (hg : PadGood h sk) :
    compBlocks h (signIdealWithFuel fuel sk m) ≤ compBlocks h (signIdealPlainWithFuel fuel sk m) := by
  rw [compBlocks_eq_sum_queryTrace,compBlocks_eq_sum_queryTrace]
  exact sublist_sum_le ((queryTrace_signIdealWithFuel_sublist h sk m fuel hg).map Query.blocks)

theorem compBlocks_signIdeal_le_plain (h : Hash) (sk : SecretKey) (msg : Message) (hg : PadGood h sk) :
    compBlocks h (signIdeal sk msg) ≤ compBlocks h (signIdealPlain sk msg) :=
  compBlocks_signIdealWithFuel_le_plain h sk msg M_FTS hg

/-- The totalized opening is valid on PadGood. Outside PadGood, a plain lower
failure may deliberately use ordinary, non-agreeing halves. -/
theorem eval_signTryLoopPlain_verify (h : Hash) (s : BitVec 128) (m : Message) (r0 : RVal)
    (hg : SeedPadGood h s) (fuel : Nat) :
    ∀ tr sig, evalWithAnswerFn h (signTryLoopPlain s m (canonL3Heap h s) r0 fuel tr) = some sig →
      evalWithAnswerFn h (verifyIdeal (pkRootOf (htRoot3Raw h s)) m sig) = true := by
  induction fuel with
  | zero => intro tr sig eq; rw [signTryLoopPlain,evalWithAnswerFn_pure] at eq; cases eq
  | succ n ih =>
    intro tr sig eq
    rw [signTryLoopPlain,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery] at eq
    dsimp only at eq
    cases hd : decodeHMsgTarget (fun lf => (authTopStrip ((canonL3Heap h s).topSib lf)).2)
        (h (wireHMsg (rAt r0 tr) m)) with
    | none => rw [hd] at eq; exact ih _ sig eq
    | some gd =>
      rw [hd,evalWithAnswerFn_bind] at eq
      have result := (signAttempt_agrees h s hg (rAt r0 tr) gd).result
      generalize ha : evalWithAnswerFn h (signAttemptTotalM s (canonL3Heap h s) (rAt r0 tr) gd) = a at result eq
      cases a with
      | inl fl => exact ih _ sig eq
      | inr raw =>
        rw [evalWithAnswerFn_pure] at eq
        obtain rfl := Option.some.inj eq
        obtain ⟨w,hw⟩ := hg gd ⟨3,by decide⟩ (by decide)
        change padOutcome h s 3 (htTree 3 gd.posNat) = .found w at hw
        rw [(gd_htTree_eq gd).1] at hw
        exact (eval_signAttemptM_spec h s m _ gd _ result).2 hd ⟨w,hw⟩

theorem eval_signIdealPlainWithFuel_verify (h : Hash) (sk : SecretKey) (m : Message) (fuel : Nat)
    (sig : CompactSig) (hg : PadGood h sk) (hs : evalWithAnswerFn h (signIdealPlainWithFuel fuel sk m) = some sig) :
    evalWithAnswerFn h (verifyIdeal (pkRootOf (htRoot3Raw h (skSeedOf sk))) m sig) = true := by
  cases hw : padOutcome h (skSeedOf sk) 3 0 with
  | exhausted => rw [eval_signPlainWithFuel_exhausted h sk m _ hw] at hs; cases hs
  | found w =>
    rw [eval_signPlainWithFuel_found h sk m _ hw] at hs
    exact eval_signTryLoopPlain_verify h _ m _ hg fuel 0 sig hs

/-- Direct induction on the strict program. A skipped draw or WOTS failure may continue;
an exhausted pad and an exceeded rejection cap cannot produce the assumed signature. -/
private theorem memo_verifies (h : Hash) (s : BitVec 128) (m : Message) (r0 : RVal)
    (top : ∃ w, padOutcome h s 3 0 = .found w) (fuel : Nat) :
    ∀ trial rej b3 b2 sig, evalWithAnswerFn h (signTryLoopMemo s m (canonL3Heap h s) r0 fuel trial rej b3 b2) = some sig →
      evalWithAnswerFn h (verifyIdeal (pkRootOf (htRoot3Raw h s)) m sig) = true := by
  induction fuel with
  | zero =>
    intro trial rej b3 b2 sig he
    rw [signTryLoopMemo,evalWithAnswerFn_pure] at he; cases he
  | succ n ih =>
    intro trial rej b3 b2 sig he
    rw [signTryLoopMemo,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery] at he
    dsimp only at he
    cases hd : decodeHMsgTarget (fun lf => (authTopStrip ((canonL3Heap h s).topSib lf)).2)
        (h (wireHMsg (rAt r0 trial) m)) with
    | none => rw [hd] at he; exact ih _ _ _ _ _ he
    | some gd =>
      rw [hd] at he; dsimp only at he
      split at he
      · exact ih _ _ _ _ _ he
      · rw [evalWithAnswerFn_bind] at he
        generalize ha : evalWithAnswerFn h (signAttemptM s (canonL3Heap h s) (rAt r0 trial) gd) = res at he
        cases res with
        | exhausted => rw [evalWithAnswerFn_pure] at he; cases he
        | found a =>
          cases a with
          | inr raw =>
            rw [evalWithAnswerFn_pure] at he
            obtain rfl := Option.some.inj he
            exact (eval_signAttemptM_spec h s m _ gd _ ha).2 hd top
          | inl l =>
            dsimp only at he
            split at he
            · rw [evalWithAnswerFn_pure] at he; cases he
            · exact ih _ _ _ _ _ he

theorem honest_correct (h : Hash) (sk : SecretKey) (m : Message) (s : CompactSig)
    (hs : evalWithAnswerFn h (signIdeal sk m) = some s) :
    ∃ pk, evalWithAnswerFn h (keygenIdeal sk) = some pk ∧ evalWithAnswerFn h (verifyIdeal pk m s) = true := by
  unfold signIdeal at hs
  cases hw : padOutcome h (skSeedOf sk) 3 0 with
  | exhausted => rw [eval_signMemoWithFuel_exhausted h sk m _ hw] at hs; cases hs
  | found w =>
    refine ⟨pkRootOf (htRoot3Raw h (skSeedOf sk)),?_,?_⟩
    · exact eval_keygenIdeal_found hw
    · rw [eval_signMemoWithFuel_found h sk m _ hw] at hs
      exact memo_verifies h _ m _ ⟨w,hw⟩ _ _ _ _ _ s hs

theorem honest_correct_of_keygen (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey) (s : CompactSig)
    (hk : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (hs : evalWithAnswerFn h (signIdeal sk m) = some s) :
    evalWithAnswerFn h (verifyIdeal pk m s) = true := by
  obtain ⟨pk',hk',hv⟩ := honest_correct h sk m s hs
  exact (Option.some.inj (hk'.symm.trans hk)) ▸ hv

end ShrincsGolfCandidate.M167_2832.Scheme
