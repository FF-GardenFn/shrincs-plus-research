import ShrincsGolfCandidate.M167_2832.BudgetsSign

/-!
# `M167_2832` Completeness & `CapReduce` Core Machinery (`BudgetsCapCore.lean`)

Provides all scheme-specific mixed-radix HT prefix maps, canonical per-layer failure predicates,
generic `EB` / `Pats` / `Ncap` / `ratio_count_ge_dep` counting lemmas, and unified `nL l / 32`
numeric tail bounds (`conc_tail32 ≤ 2^-299`, `cap_tail32 ≤ 2^-146`, `msg_tail32 ≤ 2^-150`).

Shared directly between `BudgetsCompleteness.lean` (`FAILURE = 2^-128`) and `CapReduce.lean`
(`2^-145` reduction from capped `signIdeal` to uncapped `signIdealPlain`).
-/

namespace ShrincsGolfCandidate.M167_2832.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

/-! ### 1. Mixed-Radix `HTPos` Prefix Bijection (`N = [992, 992, 512, 416]`) -/

/-- Number of valid layer-`l` HT prefixes (`32 | nL l` for all `l < 4`). -/
def nL : Nat → Nat
  | 0 => HT_INST
  | 1 => 992 * 512 * 416
  | 2 => 512 * 416
  | _ => 416

/-- Number of `HTPos` positions under one layer-`l` prefix (`nL l * bwL l = HT_INST`). -/
def bwL : Nat → Nat
  | 0 => 1
  | 1 => 992
  | 2 => 992 * 992
  | _ => 992 * 992 * 512

/-- Block width of `(l, x)`. -/
def bw (b : Nat × Nat) : Nat := bwL b.1

theorem nL_mul_bwL {l : Nat} (hl : l < D_LAYERS) : nL l * bwL l = HT_INST := sorry

/-- Layer-`l` prefix index in `0 .. nL l - 1` for `p : HTPos`. -/
def posPref : Nat → HTPos → Nat
  | 0, (l0, l1, l2, l3) => l0.val + 992 * (l1.val + 992 * (l2.val + 512 * l3.val))
  | 1, (_, l1, l2, l3) => l1.val + 992 * (l2.val + 512 * l3.val)
  | 2, (_, _, l2, l3) => l2.val + 512 * l3.val
  | _, (_, _, _, l3) => l3.val

theorem posPref_lt {l : Nat} (hl : l < D_LAYERS) (p : HTPos) : posPref l p < nL l := sorry

/-- Canonical representative `HTPos` of layer-`l` prefix `x < nL l`. -/
def repPos : Nat → Nat → HTPos
  | 0, x =>
      (⟨x % 992, Nat.mod_lt _ (by decide)⟩,
       ⟨(x / 992) % 992, Nat.mod_lt _ (by decide)⟩,
       ⟨(x / (992 * 992)) % 512, Nat.mod_lt _ (by decide)⟩,
       ⟨(x / (992 * 992 * 512)) % 416, Nat.mod_lt _ (by decide)⟩)
  | 1, x =>
      (⟨0, by decide⟩,
       ⟨x % 992, Nat.mod_lt _ (by decide)⟩,
       ⟨(x / 992) % 512, Nat.mod_lt _ (by decide)⟩,
       ⟨(x / (992 * 512)) % 416, Nat.mod_lt _ (by decide)⟩)
  | 2, x =>
      (⟨0, by decide⟩, ⟨0, by decide⟩,
       ⟨x % 512, Nat.mod_lt _ (by decide)⟩,
       ⟨(x / 512) % 416, Nat.mod_lt _ (by decide)⟩)
  | _, x =>
      (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩,
       ⟨x % 416, Nat.mod_lt _ (by decide)⟩)

theorem posPref_repPos {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    posPref l (repPos l x) = x := sorry

theorem posPref0_inj {p q : HTPos} (h : posPref 0 p = posPref 0 q) : p = q := sorry

theorem htTree_htLeaf_of_posPref {l : Nat} (hl : l < D_LAYERS) {p q : HTPos}
    (h : posPref l p = posPref l q) :
    htTree l (htPosToNat p) = htTree l (htPosToNat q) ∧
    htLeaf l (htPosToNat p) = htLeaf l (htPosToNat q) := sorry

theorem posPref_eq_of_htTree_htLeaf {l : Nat} (hl : l < D_LAYERS) {p q : HTPos}
    (ht : htTree l (htPosToNat p) = htTree l (htPosToNat q))
    (hf : htLeaf l (htPosToNat p) = htLeaf l (htPosToNat q)) :
    posPref l p = posPref l q := sorry

theorem htTree_pred_of_posPref {l : Nat} (hl : l < D_LAYERS) (hpos : 0 < l) {p q : HTPos}
    (h : posPref l p = posPref l q) :
    htTree (l - 1) (htPosToNat p) = htTree (l - 1) (htPosToNat q) := sorry

theorem card_posPref_le (l x : Nat) (hl : l < D_LAYERS) :
    (Finset.univ.filter fun p : HTPos => posPref l p = x).card ≤ bwL l := sorry

/-! ### 2. Canonical Per-Layer Failure & `OnlyQueries` Dependence -/

/-- Dummy `GoodDigest` at any `p : HTPos`. -/
def gdAtPos (p : HTPos) : GoodDigest where
  lf0 := p.1
  lf1 := p.2.1
  lf2 := p.2.2.1
  lf3 := p.2.2.2
  uInit := ⟨0, by decide⟩
  leaves0 := fun _ => ⟨0, by decide⟩
  leaf11 := ⟨0, by decide⟩
  rk0 := ⟨0, by decide⟩
  rkM := fun _ => ⟨0, by decide⟩
  rk11 := ⟨0, by decide⟩

@[simp] theorem gdAtPos_htPos (p : HTPos) : (gdAtPos p).htPos = p := sorry
@[simp] theorem gdAtPos_posNat (p : HTPos) : (gdAtPos p).posNat = htPosToNat p := sorry

/-- Canonical HT input pair `(curL, curR)` at layer `l` of `p : HTPos`. -/
def htCanonCurPos (h : Hash) (skSeed : BitVec 128) : Nat → HTPos → Node × Node
  | 0, p => bgsTopPair h skSeed (htPosToNat p)
  | l + 1, p =>
      (frozenNode h skSeed l (htTree l (htPosToNat p)) (htHeight l - 1) 0,
       frozenNode h skSeed l (htTree l (htPosToNat p)) (htHeight l - 1) 1)

/-- Canonical auth0 carry at layer `l` of `p : HTPos`. -/
def htCanonCarryPos (h : Hash) (skSeed : BitVec 128) (l : Nat) (p : HTPos) : Nat :=
  (auth0Strip l (htCanonAuth0 h skSeed l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p)))).2

theorem htTreeNode_inMerkle_pub (h : Hash) (skSeed : BitVec 128) (ly tree k idx : Nat) :
    InMerkle (htTreeNode h skSeed ly tree k idx) := sorry

theorem htCanonCarryPos_lt (h : Hash) (skSeed : BitVec 128) (l : Nat) (p : HTPos) :
    htCanonCarryPos h skSeed l p < htCarryT l := sorry

/-- Layer `l` of `p : HTPos` fails its WOTS+C search within `htMaxCtr l` counters. -/
def layerFails (h : Hash) (skSeed : BitVec 128) (l : Nat) (p : HTPos) : Prop :=
  htLayerFailsAt h skSeed l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p))
    (htCanonCurPos h skSeed l p).1 (htCanonCurPos h skSeed l p).2

theorem eval_searchLoop_eq_none_iff {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) :
    ∀ fuel ctr0, evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = none ↔
      ∀ c, ctr0 ≤ c → c < ctr0 + fuel → decode (h (inputs c)) = none := sorry

theorem layerFails_iff (h : Hash) (skSeed : BitVec 128) (l : Nat) (p : HTPos) :
    layerFails h skSeed l p ↔
      ∀ c, c < htMaxCtr l →
        decodeHWotsTarget l (htCanonCarryPos h skSeed l p)
          (h (wireHWots l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p)) c
            (htCanonCurPos h skSeed l p).1 (htCanonCurPos h skSeed l p).2)) = none := sorry

theorem layerFails_congr_pref (h : Hash) (skSeed : BitVec 128) {l : Nat} (hl : l < D_LAYERS)
    {p q : HTPos} (hpq : posPref l p = posPref l q) :
    layerFails h skSeed l p ↔ layerFails h skSeed l q := sorry

theorem layerFails_3_iff (h : Hash) (skSeed : BitVec 128) (p : HTPos) :
    layerFails h skSeed 3 p ↔ htLayerFails3 h skSeed p.2.2.2.val := sorry

theorem layerFails_2_iff (h : Hash) (skSeed : BitVec 128) (p : HTPos) :
    layerFails h skSeed 2 p ↔ htLayerFails2 h skSeed p.2.2.2.val p.2.2.1.val := sorry

theorem htTreeNode_congr {h1 h2 : Hash} (heq : ∀ q, queryTag q < 2 → h1 q = h2 q)
    (skSeed : BitVec 128) (ly tree : Nat) :
    ∀ k idx, htTreeNode h1 skSeed ly tree k idx = htTreeNode h2 skSeed ly tree k idx := sorry


theorem padOutcome_congr {h h' : Hash} (he : ∀ q, queryTag q < 2 → h q = h' q)
    (s : BitVec 128) (l u : Nat) : padOutcome h s l u = padOutcome h' s l u := sorry

theorem padGood_congr {h h' : Hash} (he : ∀ q, queryTag q < 2 → h q = h' q) (sk : SecretKey) :
    PadGood h sk ↔ PadGood h' sk := sorry

theorem frozenNode_congr {h h' : Hash} (he : ∀ q, queryTag q < 2 → h q = h' q)
    (s : BitVec 128) (l u k j : Nat) : frozenNode h s l u k j = frozenNode h' s l u k j := sorry

theorem htCanonCurPos_congr {h1 h2 : Hash} (heq : ∀ q, queryTag q < 2 → h1 q = h2 q)
    (skSeed : BitVec 128) (l : Nat) (p : HTPos) :
    htCanonCurPos h1 skSeed l p = htCanonCurPos h2 skSeed l p := sorry

theorem htCanonCarryPos_congr {h1 h2 : Hash} (heq : ∀ q, queryTag q < 2 → h1 q = h2 q)
    (skSeed : BitVec 128) (l : Nat) (p : HTPos) :
    htCanonCarryPos h1 skSeed l p = htCanonCarryPos h2 skSeed l p := sorry

theorem layerFails_congr_hash {h1 h2 : Hash} (heq : ∀ q, queryTag q ≠ TAG_H_MSG → h1 q = h2 q)
    (skSeed : BitVec 128) (l : Nat) (p : HTPos) :
    layerFails h1 skSeed l p ↔ layerFails h2 skSeed l p := sorry

private theorem gd_htLeafAt_eq_htLeaf (gd : GoodDigest) {l : Nat} (hl : l < 4) :
    gd.htLeafAt l = htLeaf l (htPosToNat gd.htPos) := sorry


attribute [local irreducible] searchLoop searchPadM ordinaryL3HeapM buildL3HeapM signHtLayerM signAttemptM

/-- The strict attempt can exhaust structurally only on a traversed exhausted
    tree. Under PadGood its only negative results name actual WOTS misses. -/
def AttemptEvidence (h : Hash) (s : BitVec 128) (gd : GoodDigest) :
    PadResult (Sum Nat CompactSig) → Prop
  | .exhausted => False
  | .found (.inl l) => l < D_LAYERS ∧ layerFails h s l gd.htPos
  | .found (.inr _) => True

private theorem layer_evidence (h : Hash) (sk : SecretKey) (good : PadGood h sk)
    (gd : GoodDigest) (l : Nat) (hl : l < D_LAYERS) (x y : Node)
    (hxy : (x,y) = htCanonCurPos h (skSeedOf sk) l gd.htPos)
    (next : HtOut → OracleComp HashSpec (PadResult (Sum Nat CompactSig)))
    (hk : ∀ o : HtOut,
      (l < 3 → o.2.2.2.2.2 = htCanonCurPos h (skSeedOf sk) (l+1) gd.htPos) →
      AttemptEvidence h (skSeedOf sk) gd (evalWithAnswerFn h (next o))) :
    AttemptEvidence h (skSeedOf sk) gd (evalWithAnswerFn h (do
      match ← signHtLayerM (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) gd l x y with
      | .exhausted => pure .exhausted
      | .found none => pure (.found (.inl l))
      | .found (some out) => next out)) := sorry

theorem eval_signAttemptM_evidence (h : Hash) (sk : SecretKey) (good : PadGood h sk)
    (r : RVal) (gd : GoodDigest) :
    AttemptEvidence h (skSeedOf sk) gd (evalWithAnswerFn h
      (signAttemptM (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) r gd)) := sorry

theorem eval_signAttemptM_inl_spec (h : Hash) (sk : SecretKey) (good : PadGood h sk) (r : RVal)
    (gd : GoodDigest) (fl : Nat)
    (hs : evalWithAnswerFn h (signAttemptM (skSeedOf sk) (canonL3Heap h (skSeedOf sk)) r gd) =
      .found (.inl fl)) : fl < D_LAYERS ∧ layerFails h (skSeedOf sk) fl gd.htPos := sorry

/-! ### 3. Honest Execution Bridge -/

theorem evalWithAnswerFn_honest_success_of_sign {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (h : Hash) (sk : SecretKey) (msg : Message)
    (hsign : (evalWithAnswerFn h (signIdeal sk msg)).isSome) :
    (evalWithAnswerFn h ((m167Sub layout image).honest sk msg)).success = true := sorry

theorem evalWithAnswerFn_everyMessageSucceeds_of_good {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (h : Hash) (sk : SecretKey)
    (hgood : ∀ msg : Message, (evalWithAnswerFn h (signIdeal sk msg)).isSome) :
    evalWithAnswerFn h ((m167Sub layout image).everyMessageSucceeds sk) = true := sorry

/-! ### 4. Generic Eager-Table Counting (`card_fun_forall_dep`, `ratio_count_ge_dep`, `EB`) -/

theorem card_filter_prod {A B : Type} [Fintype A] [Fintype B] (R : A × B → Prop) [DecidablePred R] :
    (Finset.univ.filter R).card = ∑ b : B, (Finset.univ.filter (fun a : A => R (a, b))).card := sorry

theorem card_fun_ne_zero (α : Type) [Fintype α] [DecidableEq α] :
    (Fintype.card (α → BitVec 256) : ENNReal) ≠ 0 := sorry

theorem card_fun_ne_top (α : Type) [Fintype α] [DecidableEq α] :
    (Fintype.card (α → BitVec 256) : ENNReal) ≠ ⊤ := sorry

open Classical in
theorem card_fun_forall_dep {α : Type} [Fintype α] [DecidableEq α] (T : Finset α)
    (Bad : α → BitVec 256 → Prop) :
    (Fintype.card {g : α → BitVec 256 // ∀ x ∈ T, Bad x (g x)} : ENNReal) =
      (∏ x ∈ T, (Fintype.card {u : BitVec 256 // Bad x u} : ENNReal) / 2 ^ 256) *
        Fintype.card (α → BitVec 256) := sorry

private def BadSDep {α β : Type} (Q : Nat → Finset α) (dec : Nat → BitVec 256 → Option β)
    (S : Finset Nat) (q : α) (u : BitVec 256) : Prop :=
  ∀ x ∈ S, q ∈ Q x → dec x u = none

open Classical in
theorem ratio_count_ge_dep {α β : Type} [Fintype α] [DecidableEq α] (n k R : Nat) (Q : Nat → Finset α)
    (hQcard : ∀ x, x < n → (Q x).card = R)
    (hdisj : ∀ x y, x < n → y < n → x ≠ y → Disjoint (Q x) (Q y))
    (dec : Nat → BitVec 256 → Option β) (f : ENNReal)
    (hBad : ∀ x, x < n → failMass (dec x) ≤ f)
    (bs : (α → BitVec 256) → Finset Nat)
    (hbs : ∀ g x, x ∈ bs g ↔ x < n ∧ ∀ q ∈ Q x, dec x (g q) = none) :
    ((Finset.univ.filter fun g : α → BitVec 256 => k ≤ (bs g).card).card : ENNReal) ≤
      (n.choose k : ENNReal) * f ^ (k * R) * Fintype.card (α → BitVec 256) := sorry

/-! ### 5. First-Good Pattern Hitting (`EB` & `card_EB_le`) -/

def EBaux {U : Type} (G : U → Prop) (A : U → Prop) (K : List U → Prop) : List U → Prop
  | [] => False
  | u :: us => (A u ∧ K us) ∨ (¬ G u ∧ EBaux G A K us)

def EB {U : Type} (G : U → Prop) : List (U → Prop) → List U → Prop
  | [], _ => True
  | A :: As, us => EBaux G A (EB G As) us

private theorem card_head_split {α : Type} [Fintype α] [DecidableEq α] (q : α) (qs : List α) (hq : q ∉ qs)
    (P : BitVec 256 → Prop) [DecidablePred P] (Q : List (BitVec 256) → Prop) [DecidablePred Q] :
    (Fintype.card {g : α → BitVec 256 // P (g q) ∧ Q (qs.map g)} : ENNReal) * 2 ^ 256 =
      (Fintype.card {u : BitVec 256 // P u} : ENNReal) * Fintype.card {g : α → BitVec 256 // Q (qs.map g)} := sorry

private theorem eb_alg (cA cG cnG P T : ENNReal) (hcG0 : cG ≠ 0) (hcGt : cG ≠ ⊤) :
    cA * (P * T) + cnG * (cA / cG * P * T) = cA / cG * P * T * (cG + cnG) := sorry

open Classical in
theorem card_EB_le {α : Type} [Fintype α] [DecidableEq α] (G : BitVec 256 → Prop)
    (hG : Fintype.card {u : BitVec 256 // G u} ≠ 0) :
    ∀ (qs : List α), qs.Nodup → ∀ (As : List (BitVec 256 → Prop)), (∀ A ∈ As, ∀ u, A u → ¬ G u) →
      (Fintype.card {g : α → BitVec 256 // EB G As (qs.map g)} : ENNReal) ≤
        (As.map (fun A => (Fintype.card {u : BitVec 256 // A u} : ENNReal) /
          (Fintype.card {u : BitVec 256 // G u} : ENNReal))).prod * (Fintype.card (α → BitVec 256) : ENNReal) := sorry

open Classical in
theorem prod_ite_le (P : (Nat × Nat) → Prop) (w r : (Nat × Nat) → ENNReal) (c : ENNReal) :
    ∀ β : List (Nat × Nat), (∀ b ∈ β, r b ≤ (if P b then w b else 0) * c) →
      (β.map r).prod ≤ (if ∀ b ∈ β, P b then (β.map w).prod else 0) * c ^ β.length := sorry

open Classical in
theorem prod_ite_le' (P : (Nat × Nat) → Prop) (w r : (Nat × Nat) → ENNReal) (c : ENNReal)
    (β : List (Nat × Nat)) (n : Nat) (hn : β.length = n) (h : ∀ b ∈ β, r b ≤ (if P b then w b else 0) * c) :
    (β.map r).prod ≤ (if ∀ b ∈ β, P b then (β.map w).prod else 0) * c ^ n := sorry

/-! ### 6. Block Patterns, `MemoPR`, and Integer Potential `Ncap` -/

/-- Memoized rejected prefix sets (layers 2 and 3). -/
structure MemoPR where
  b2 : Finset Nat
  b3 : Finset Nat

def MemoPR.empty : MemoPR := ⟨∅, ∅⟩

def memoOf (badL3 : List Nat) (badL2 : List (Nat × Nat)) : MemoPR :=
  ⟨(badL2.map fun p => p.2 + 512 * p.1).toFinset, badL3.toFinset⟩

def Blocks : Finset (Nat × Nat) :=
  ((Finset.range D_LAYERS) ×ˢ (Finset.range HT_INST)).filter (fun b => b.2 < nL b.1)

theorem mem_Blocks {b : Nat × Nat} : b ∈ Blocks ↔ b.1 < D_LAYERS ∧ b.2 < nL b.1 := sorry

def okB (m : MemoPR) (b : Nat × Nat) : Prop := (b.1 = 2 → b.2 ∉ m.b2) ∧ (b.1 = 3 → b.2 ∉ m.b3)

def memoB (m : MemoPR) (b : Nat × Nat) : MemoPR :=
  if b.1 = 2 then { m with b2 := insert b.2 m.b2 }
  else if b.1 = 3 then { m with b3 := insert b.2 m.b3 } else m

theorem memoB_memoOf (badL3 : List Nat) (badL2 : List (Nat × Nat)) (fl : Nat) (gd : GoodDigest) :
    memoOf (if fl = 3 then gd.lf3.val :: badL3 else badL3)
      (if fl = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2) =
    memoB (memoOf badL3 badL2) (fl, posPref fl gd.htPos) := sorry

open Classical in
noncomputable def Pats : MemoPR → Nat → Finset (List (Nat × Nat))
  | _, 0 => {[]}
  | m, n + 1 => (Blocks.filter (okB m)).biUnion
      (fun b => (Pats (memoB m b) n).map ⟨List.cons b, List.cons_injective⟩)

theorem mem_Pats_cons {m : MemoPR} {n : Nat} {b : Nat × Nat} {β : List (Nat × Nat)} :
    b :: β ∈ Pats m (n + 1) ↔ b ∈ Blocks ∧ okB m b ∧ β ∈ Pats (memoB m b) n := sorry

theorem Pats_props : ∀ (n : Nat) (m : MemoPR) (β : List (Nat × Nat)), β ∈ Pats m n →
    β.length = n ∧ ∀ b ∈ β, b ∈ Blocks := sorry

open Classical in
theorem sum_Pats_succ (m : MemoPR) (n : Nat) (f : List (Nat × Nat) → ENNReal) :
    ∑ β ∈ Pats m (n + 1), f β = ∑ b ∈ Blocks.filter (okB m), ∑ β ∈ Pats (memoB m b) n, f (b :: β) := sorry

/-- Fresh-layer weight `⌈HT_INST · 2^(-htPrBits l)⌉` (`[24986, 24986, 196, 1]`). -/
def freshLayerWt : Nat → Nat
  | 0 => 24986
  | 1 => 24986
  | 2 => 196
  | _ => 1

/-- Integer potential for `REJ_CAP = 19`:
    `25202 = 19 + 24986 + 196 + 1` (repeat weight of `≤ 19` layer-0 blocks + fresh layers `0, 2, 3`),
    `992 * j` (repeats of `j` layer-1 blocks), `24986` (fresh layer 1). -/
def Ncap : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, j => (25202 + 992 * j) * Ncap n j + 24986 * Ncap n (j + 1)

noncomputable def qq (l : Nat) : ENNReal := ((2 : ENNReal) ^ htPrBits l)⁻¹

noncomputable def qpow : Finset (Nat × Nat) → List (Nat × Nat) → ENNReal
  | _, [] => 1
  | D, b :: β => (if b ∈ D then 1 else qq b.1) * qpow (insert b D) β

theorem qpow_eq : ∀ (β : List (Nat × Nat)) (D : Finset (Nat × Nat)),
    qpow D β = ∏ b ∈ β.toFinset \ D, qq b.1 := sorry

def WD (D : Finset (Nat × Nat)) : Nat := ∑ b ∈ D.filter (fun b => b.1 < 2), bw b

theorem WD_insert {D : Finset (Nat × Nat)} {b : Nat × Nat} (hb : b ∉ D) :
    WD (insert b D) = WD D + (if b.1 < 2 then bw b else 0) := sorry

theorem sum_Blocks (g : Nat → ENNReal) :
    ∑ b ∈ Blocks, g b.1 = ∑ l ∈ Finset.range D_LAYERS, (nL l : ENNReal) * g l := sorry

theorem pos_qq_le {l : Nat} (hl : l < D_LAYERS) :
    (HT_INST : ENNReal) * qq l ≤ (freshLayerWt l : ENNReal) := sorry

theorem nL_bwL_qq_le {l : Nat} (hl : l < D_LAYERS) :
    (nL l : ENNReal) * (bwL l : ENNReal) * qq l ≤ (freshLayerWt l : ENNReal) := sorry

open Classical in
theorem patsum_le : ∀ (n : Nat) (m : MemoPR) (D : Finset (Nat × Nat)) (j : Nat),
    (∀ b ∈ D, b.1 = 2 → b.2 ∈ m.b2) → (∀ b ∈ D, b.1 = 3 → b.2 ∈ m.b3) → (∀ b ∈ D, b.1 < D_LAYERS) →
    WD D + n ≤ 992 * j + 20 →
    ∑ β ∈ Pats m n, (β.map (fun b => (bw b : ENNReal))).prod * qpow D β ≤ (Ncap n j : ENNReal) := sorry

attribute [irreducible] Pats Blocks

/-! ### 7. Unified `nL l / 32` Numeric Tails (`conc_tail32`, `cap_tail32`, `msg_tail32`) -/

private theorem pow_le_three_pow_mul_factorial : ∀ k : Nat, (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ) := sorry

theorem choose_div32_le (n : Nat) (h32 : n = 32 * (n / 32)) :
    (n.choose (n / 32) : ℝ) ≤ (2 : ℝ) ^ (7 * (n / 32)) := sorry

theorem nL_dvd32 {l : Nat} (hl : l < D_LAYERS) :
    nL l = 32 * (nL l / 32) ∧ 7 < htPrBits l ∧ 299 ≤ (htPrBits l - 7) * (nL l / 32) := sorry

theorem failMass_decodeHWotsTarget_zero_ofReal (l : Nat) :
    failMass (decodeHWotsTarget l 0) = ENNReal.ofReal (((2 ^ 144 - N_ACC l : Nat) : ℝ) / 2 ^ 144) := sorry

theorem fm_pow_le_qq {l : Nat} (hl : l < D_LAYERS) :
    failMass (decodeHWotsTarget l 0) ^ htMaxCtr l ≤ qq l := sorry

theorem conc_tail32 {l : Nat} (hl : l < D_LAYERS) :
    ((nL l).choose (nL l / 32) : ENNReal) * failMass (decodeHWotsTarget l 0) ^ ((nL l / 32) * htMaxCtr l) ≤
      ENNReal.ofReal ((1 / 2) ^ 299) := sorry

/-- Tight cap certificate at `good ≥ 7/8 · HT_INST`: `2^256 · Ncap 20 0 / G0^20 ≤ 2^-146` (`2^-177.5` actual). -/
theorem cap_num32 : Ncap 20 0 * 2 ^ 402 ≤ (HT_INST - HT_INST / 8) ^ 20 := sorry

theorem cap_tail32 :
    (2 : ENNReal) ^ 256 * ((((HT_INST - HT_INST / 8 : Nat) : ENNReal))⁻¹ ^ (REJ_CAP + 1) *
      (Ncap (REJ_CAP + 1) 0 : ENNReal)) ≤ ENNReal.ofReal ((1 / 2) ^ 146) := sorry

/-- No-good-trial tail: `2^256 · (1 - 7/8 · p_acc)^(2^26) ≤ 2^-150`. -/
theorem msg_tail32 :
    (2 : ENNReal) ^ 256 * ENNReal.ofReal (1 - (7 : ℝ) / 8 * ((HMSG_PASS_174 : ℝ) / HMSG_DEN_174)) ^ M_FTS ≤
      ENNReal.ofReal ((1 / 2) ^ 150) := sorry

set_option exponentiation.threshold 2000 in
theorem total_cap_tail :
    (D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 299) + ENNReal.ofReal ((1 / 2) ^ 146) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := sorry

set_option exponentiation.threshold 2000 in
theorem total_comp_tail :
    (D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 299) + ENNReal.ofReal ((1 / 2) ^ 150) +
      ENNReal.ofReal ((1 / 2) ^ 146) ≤ FAILURE := sorry


noncomputable def ordinaryTail : ENNReal :=
  (D_LAYERS : ENNReal) * ENNReal.ofReal ((1/2)^299) +
    ENNReal.ofReal ((1/2)^150) + ENNReal.ofReal ((1/2)^146)

theorem pad_and_ordinary_eq :
    ENNReal.ofReal epsPad + ordinaryTail =
      ENNReal.ofReal (epsPad + 4*(1/2:ℝ)^299 + (1/2:ℝ)^150 + (1/2:ℝ)^146) := sorry

theorem total_comp_tail_pad :
    ENNReal.ofReal epsPad + ordinaryTail ≤ FAILURE := sorry

end ShrincsGolfCandidate.M167_2832.Budgets
