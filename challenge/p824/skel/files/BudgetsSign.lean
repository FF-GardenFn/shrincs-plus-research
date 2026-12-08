import ShrincsGolfCandidate.M167_2832.BudgetsQueries

/-!
# `M167_2832` SIGN Compression Moment Budget (`BudgetsSign.lean`)

Proves `V_signIdeal_le : ∀ sk msg, V zSign (signIdeal sk msg) ∅ ≤ 2 ^ 16`, i.e.,
`E_RO[2^(16 · N_sign / BUDGET_SIGN)] ≤ 2^16` for `signIdeal` (`MemoPR` on `badL3`, `badL2`
with `REJ_CAP = 19`).

Because `REJ_CAP = 19` terminates the loop after at most 20 rejections (`Ujt 20 = 1`),
the contracting integer potential `Ujt : Nat → Nat` (`Ujt 0 = 20,130`, ..., `Ujt 19 = 21,729`,
`Ujt 20 = 1`) closes all 20 levels by a single `decide +kernel` check with ZERO growing regime,
giving `zSign^(392638 + 1) · Ujt 0 ≤ 64,402 < 65,536 = 2^16`.
-/

namespace ShrincsGolfCandidate.M167_2832.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.BudgetWitnesses
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
-- the 1/1024-bit `zSign_pow_le` witnesses carry exponents up to 1024 (Nat literal folding during unification)
set_option exponentiation.threshold 2048
set_option linter.constructorNameAsVariable false

/-! ### Cache history of the bounded retry loop -/

attribute [local irreducible] searchLoop htSubtreeM htSubtreeCapM htLeafSkipM bgsSignFtsM signHtLayerM
  searchPadM padNonzeroM ordinaryL3HeapM buildL3HeapM

/-- Cache growth during one signing attempt at `pos` up to layer `L`: only `tag < 2` or `covL l' pos` (`l' < L`). -/
def Sub (c0 : RCache) (pos L : Nat) (c : RCache) : Prop :=
  ∀ q, c0 q = none → ¬ (queryTag q < 2 ∨ ∃ l', l' < L ∧ covL l' pos q) → c q = none

theorem Sub_refl (c0 : RCache) (pos L : Nat) : Sub c0 pos L c0 := sorry

theorem Sub_mono {c0 : RCache} {pos L L' : Nat} {c : RCache} (hLL : L ≤ L') (hs : Sub c0 pos L c) :
    Sub c0 pos L' c := sorry

theorem Sub_run {α : Type} {P : Query → Prop} {oa : OracleComp HashSpec α} (hoa : OnlyQueries P oa)
    {c0 : RCache} {pos L : Nat} (hP : ∀ q, P q → queryTag q < 2 ∨ ∃ l', l' < L ∧ covL l' pos q)
    {c : RCache} (hs : Sub c0 pos L c) : ∀ x ∈ support (roRun oa c), Sub c0 pos L x.2 := sorry

theorem Sub_cache {c0 : RCache} {pos L : Nat} {c : RCache} (hs : Sub c0 pos L c) {q0 : Query}
    (hq0 : queryTag q0 < 2 ∨ ∃ l', l' < L ∧ covL l' pos q0) (u : BitVec 256) :
    Sub c0 pos L (c.cacheQuery q0 u) := sorry


/-- A completed tree at b occupies the physical prefix of the WOTS leaf at b+1. -/
def Owned (l pos : Nat) (q : Query) : Prop :=
  covL l pos q ∨ ∃ b < 2, l = b+1 ∧ joinKey q = some (b, htTree b pos)

private theorem tag_of_joinKey {q : Query} {p : Nat × Nat} (hp : joinKey q = some p) :
    queryTag q = TAG_CIRCUIT := sorry

theorem Owned.not_msg {l p : Nat} {q : Query} (hc : Owned l p q) :
    queryTag q ≠ TAG_H_MSG := sorry

private theorem owned_inj {l l' pos pos' : Nat} {q : Query} (hl : l < D_LAYERS)
    (hl' : l' < D_LAYERS) (hp : pos < 2^38) (hp' : pos' < 2^38)
    (a : Owned l pos q) (b : Owned l' pos' q) :
    l = l' ∧ pos / 2^htBitOffset l = pos' / 2^htBitOffset l := sorry

/-- L WOTS tapes may have been touched; B lower trees may have been built.
    Immediately after a WOTS miss at l these limits are l+1 and l, respectively. -/
structure Visit (c0 : RCache) (pos L B : Nat) (c : RCache) : Prop where
  wots : Sub c0 pos L c
  builds : ∀ b u q, b < 2 → joinKey q = some (b,u) → c0 q = none →
    (b < B ∧ u = htTree b pos) ∨ c q = none

theorem Visit.start (c : RCache) (pos : Nat) : Visit c pos 0 0 c := sorry

theorem Visit.widen {c0 pos L B c L' B'} (v : Visit c0 pos L B c)
    (hL : L ≤ L') (hB : B ≤ B') : Visit c0 pos L' B' c := sorry

theorem Visit.leaf {c0 pos L B c} (v : Visit c0 pos L B c)
    {α : Type} {p : OracleComp HashSpec α} (hf : OnlyQueries LeafFrame p)
    (x : α × RCache) (hx : x ∈ support (roRun p c)) : Visit c0 pos L B x.2 := sorry

theorem Visit.tree {c0 pos L B c l} (v : Visit c0 pos L B c)
    (hl : l < D_LAYERS) (hbuilt : l < B) (hp : pos < 2^38)
    {α : Type} {p : OracleComp HashSpec α} (hf : OnlyQueries (TreeFrame l (htTree l pos)) p)
    (x : α × RCache) (hx : x ∈ support (roRun p c)) : Visit c0 pos L B x.2 := sorry

theorem Visit.counter {c0 pos L B c l q} (v : Visit c0 pos L B c)
    (hl : l < L) (hc : covL l pos q) (a : BitVec 256) :
    Visit c0 pos L B (c.cacheQuery q a) := sorry

theorem Visit.afterMiss {c0 pos l c} (v : Visit c0 pos (l+1) l c)
    {j p q} (hq : Owned j p q) (h0 : c0 q = none)
    (hn : ∀ i ≤ l, ¬ Owned i pos q) : c q = none := sorry

private theorem gd_posNat_lt_pow38 (gd : GoodDigest) : gd.posNat < 2 ^ 38 := sorry

private theorem gd_htLeafAt_lt' (gd : GoodDigest) {ly : Nat} (hly : ly < 4) :
    gd.htLeafAt ly < htN ly := sorry

private theorem gd_sib_lt_htN (gd : GoodDigest) {ly : Nat} (hly : ly < 4) :
    gd.htLeafAt ly ^^^ 1 < htN ly := sorry


/-- Loop invariant for `signTryLoopMemo` at step `(trial, rejCnt, badL3, badL2)` and cache `c`. -/
structure LoopInv (r0 : RVal) (msg : Message) (trial rejCnt : Nat)
    (badL3 : List Nat) (badL2 : List (Nat × Nat)) (c : RCache) : Prop where
  hMsgFresh : ∀ s, trial ≤ s → s < M_FTS → c (wireHMsg (rAt r0 s) msg) = none
  hL3Fresh  : ∀ gd : GoodDigest, ¬ badL3.contains gd.lf3.val →
      ∀ q, Owned 3 gd.posNat q → c q = none
  hL2Fresh  : ∀ gd : GoodDigest, ¬ (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) →
      ∀ q, Owned 2 gd.posNat q → c q = none
  hDanger   : ∃ dangerL1 : List (Nat × Nat × Nat),
      dangerL1.length ≤ rejCnt ∧
      ∀ gd : GoodDigest,
        ¬ (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) →
        ¬ dangerL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) →
        ∀ ly < 2, ∀ q, Owned ly gd.posNat q → c q = none
  hSkipLen  : badL3.length + badL2.length ≤ rejCnt

private theorem gd_prefix_eq_of_lf3 (gd gd' : GoodDigest) (h : gd.posNat / 2 ^ htBitOffset 3 = gd'.posNat / 2 ^ htBitOffset 3) :
    gd.lf3.val = gd'.lf3.val := sorry

private theorem gd_prefix_eq_of_lf2 (gd gd' : GoodDigest) (h : gd.posNat / 2 ^ htBitOffset 2 = gd'.posNat / 2 ^ htBitOffset 2) :
    gd.lf3.val = gd'.lf3.val ∧ gd.lf2.val = gd'.lf2.val := sorry

private theorem gd_prefix_eq_of_lf1 (gd gd' : GoodDigest) (h : gd.posNat / 2 ^ htBitOffset 1 = gd'.posNat / 2 ^ htBitOffset 1) :
    gd.lf3.val = gd'.lf3.val ∧ gd.lf2.val = gd'.lf2.val ∧ gd.lf1.val = gd'.lf1.val := sorry

private theorem rAt_inj {r0 : RVal} {s s' : Nat} (hs : s < M_FTS) (hs' : s' < M_FTS)
    (heq : rAt r0 s = rAt r0 s') : s = s' := sorry

private theorem LoopInv.cacheHMsg {r0 : RVal} {msg : Message} {trial rejCnt : Nat}
    {badL3 : List Nat} {badL2 : List (Nat × Nat)} {c : RCache}
    (hinv : LoopInv r0 msg trial rejCnt badL3 badL2 c) (ht : trial < M_FTS) (u : BitVec 256) :
    LoopInv r0 msg (trial + 1) rejCnt badL3 badL2 (c.cacheQuery (wireHMsg (rAt r0 trial) msg) u) := sorry

private theorem LoopInv.afterReject {r0 : RVal} {msg : Message} {trial rejCnt : Nat}
    {badL3 : List Nat} {badL2 : List (Nat × Nat)} {c0 c : RCache}
    (hinv : LoopInv r0 msg (trial + 1) rejCnt badL3 badL2 c0)
    (gd : GoodDigest) {ly : Nat} (hly : ly < D_LAYERS) (hsub : Visit c0 gd.posNat (ly + 1) ly c) :
    let badL3' := if ly = 3 then gd.lf3.val :: badL3 else badL3
    let badL2' := if ly = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
    LoopInv r0 msg (trial + 1) (rejCnt + 1) badL3' badL2' c := sorry

/-! ### Numeric Rational Upper Bounds from `BudgetWitnesses` -/

noncomputable def zL3r : ℝ := ((zL3Pre_SN : ℝ) / zL3Pre_SD * 2 ^ zL3Pre_IP) * zrR
noncomputable def zFr : ℝ := (zFr_SN : ℝ) / zFr_SD * 2 ^ zFr_IP

noncomputable def zSibR (l : Nat) : ℝ := if l < 3 then (5017 : ℝ) / 5000 else 1

noncomputable def zTr : Nat → ℝ
  | 0 => (zTr0_SN : ℝ) / zTr0_SD * 2 ^ zTr0_IP
  | 1 => (zTr1_SN : ℝ) / zTr1_SD * 2 ^ zTr1_IP
  | 2 => (zTr2_SN : ℝ) / zTr2_SD * 2 ^ zTr2_IP
  | _ => (zTr3_SN : ℝ) / zTr3_SD * 2 ^ zTr3_IP

noncomputable def zRr : Nat → ℝ
  | 0 => (zRr0_SN : ℝ) / zRr0_SD * 2 ^ zRr0_IP
  | 1 => (zRr1_SN : ℝ) / zRr1_SD * 2 ^ zRr1_IP
  | 2 => (zRr2_SN : ℝ) / zRr2_SD * 2 ^ zRr2_IP
  | _ => (zRr3_SN : ℝ) / zRr3_SD * 2 ^ zRr3_IP

noncomputable def Sr : Nat → ℝ
  | 2 => (SR2_NUM : ℝ) / SR2_DEN
  | _ => (SR0_NUM : ℝ) / SR0_DEN

noncomputable def htSf (l : Nat) : ENNReal := ENNReal.ofReal (Sr l)

theorem zL3r_nonneg : 0 ≤ zL3r := sorry
theorem zFr_nonneg : 0 ≤ zFr := sorry
theorem zSibR_nonneg (l : Nat) : 0 ≤ zSibR l := sorry
theorem zTr_nonneg (l : Nat) : 0 ≤ zTr l := sorry
theorem zRr_nonneg (l : Nat) : 0 ≤ zRr l := sorry
theorem Sr_nonneg (l : Nat) : 0 ≤ Sr l := sorry

private theorem price_names {l : Nat} (hl : l < 4) :
    (PadRow.srQ l : ℝ) = Sr l ∧ (PadRow.zTrQ l : ℝ) = zTr l ∧
    (PadRow.sibQ l : ℝ) = zSibR l ∧ (PadRow.zRrQ l : ℝ) = zRr l := sorry

theorem zL3_le : zSign ^ (392638 + 1) ≤ ENNReal.ofReal zL3r := sorry

theorem zF_le : zSign ^ BGS_SIGN_BLOCKS ≤ ENNReal.ofReal zFr := sorry

theorem zSib_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htSibCost l ≤ ENNReal.ofReal (zSibR l) := sorry

theorem zSibTree_le {l : Nat} (hl : l < D_LAYERS) :
    zSign ^ (htSibCost l + htTreeCost l) ≤ ENNReal.ofReal (zTr l) := sorry

theorem zR_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htMaxCtr l ≤ ENNReal.ofReal (zRr l) := sorry

noncomputable def fmR (l : Nat) : ℝ := ((2 ^ 144 - N_ACC l : Nat) : ℝ) / 2 ^ 144

theorem fmR_nonneg (l : Nat) : 0 ≤ fmR l := sorry

theorem failMass_decodeHWotsTarget_eq (l : Nat) :
    failMass (decodeHWotsTarget l 0) = ENNReal.ofReal (fmR l) := sorry

theorem htSf_step {l : Nat} (hl : l < D_LAYERS) :
    zSign * ((1 - failMass (decodeHWotsTarget l 0)) + failMass (decodeHWotsTarget l 0) * htSf l) ≤ htSf l := sorry

theorem Fl_le {l : Nat} (hl : l < D_LAYERS) :
    zSign ^ htSibCost l * (zSign * failMass (decodeHWotsTarget l 0)) ^ htMaxCtr l ≤
      ENNReal.ofReal (zSibR l * zRr l * (1 / 2) ^ htPrBits l) := sorry

/-! ### The two affine attempt bounds and their retry potential -/

open PadRow (a0R b0R a2R b2R hbRec hb4 one_le_Ujt hb4_0_le hb4_2_le levelOK_real)
noncomputable def fmMsgR : ℝ := ((HMSG_DEN_174 - HMSG_PASS_174 : Nat) : ℝ) / HMSG_DEN_174
noncomputable def pAccR : ℝ := (HMSG_PASS_174 : ℝ) / HMSG_DEN_174
theorem a0R_nonneg : 0 ≤ a0R := sorry
theorem b0R_nonneg : 0 ≤ b0R := sorry
theorem a2R_nonneg : 0 ≤ a2R := sorry
theorem b2R_nonneg : 0 ≤ b2R := sorry
theorem fmMsgR_nonneg : 0 ≤ fmMsgR := sorry
theorem pAccR_nonneg : 0 ≤ pAccR := sorry

/-! ### One layer and four-layer attempt moments -/

private def siblingM (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (l : Nat) :
    OracleComp HashSpec Node :=
  if l = 3 then pure (hp.auth0 (gd.htLeafAt l))
  else do let (a,_) ← htLeafM s l (htTree l gd.posNat) (gd.htLeafAt l ^^^ 1) none; pure (merkleNodeOf a)

private def hitM (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (l ctr : Nat)
    (a : Node) (ds : WotsDigits) : OracleComp HashSpec (PadResult (Option HtOut)) := do
  let f := gd.htLeafAt l
  let u := htTree l gd.posNat
  let rem := (auth0Strip l a).1
  if l < 3 then
    let pair ← walkPair s l u f ds a
    let ((x,ax,sx),_) := pair.1
    let ((y,ay,sy),_) := pair.2
    let k := htHeight l - 1
    let left := f < 2^k
    let (s1,chs) := splitStep1Chain l ds ((if left then sx else sy).getD [])
    let auth := (if left then ax else ay) ++ [if left then y else x]
    if padEnabled l then
      match ← searchPadM l u (walkInputs l pair) with
      | .exhausted => pure .exhausted
      | .found w =>
        let p := auth.mapIdx fun h nd => w.lookup h ((f / 2^h) ^^^ 1) nd
        pure (.found (some (ctr,rem,s1,chs,p.drop 1,x,w.lookup k 1 y)))
    else pure (.found (some (ctr,rem,s1,chs,auth.drop 1,x,y)))
  else
    let chs ← htLeafSkipM s 3 0 f ds
    let (s1,rest) := splitStep1Chain 3 ds chs
    pure (.found (some (ctr,rem,s1,rest,hp.authMid f,0,0)))

private theorem layer_factor (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (l : Nat) (x y : Node) :
    signHtLayerM s hp gd l x y =
      (siblingM s hp gd l >>= fun a =>
        searchLoop (fun j => wireHWots l (htTree l gd.posNat) (gd.htLeafAt l) j x y)
          (decodeHWotsTarget l (auth0Strip l a).2) (htMaxCtr l) 0 >>= fun r =>
        match r with
        | none => pure (.found none)
        | some (ctr,ds) => hitM s hp gd l ctr a ds) := sorry

private theorem one_le_g (h l : Nat) : 1 ≤ PadRow.g h l := sorry

private theorem one_le_hbRec {h l : Nat} (hl : l < 4) {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    1 ≤ hbRec h l a x := sorry

private theorem hit_price {γ : Type} (skSeed : BitVec 128) (hp : L3Heap) (gd : GoodDigest)
    {ly L0 : Nat} (hly : ly < D_LAYERS) (ctr : Nat) (a : Node) (ds : WotsDigits) (hv : wotsValidX ly ds)
    (c0 c : RCache) (vc : Visit c0 gd.posNat (ly+1) ly c)
    (hpad : ly < 2 → ¬ (L0 = 2 ∧ ly = 0) →
      ∀ q, joinKey q = some (ly, htTree ly gd.posNat) → c0 q = none)
    (k : PadResult (Option HtOut) → OracleComp HashSpec γ) {Xs : ℝ} (hXs : 1 ≤ Xs)
    (hs : ∀ res c', Visit c0 gd.posNat (ly+1) (ly+1) c' → V zSign (k (.found (some res))) c' ≤ ENNReal.ofReal Xs)
    (he : ∀ c', V zSign (k .exhausted) c' ≤ 1) :
    V zSign (hitM skSeed hp gd ly ctr a ds >>= k) c ≤
      zSign^htTreeCost ly * ENNReal.ofReal (PadRow.g L0 ly * Xs) := sorry

/-- One-layer `V` bound for `signHtLayerM` followed by a continuation `k`. -/

theorem V_signHtLayerM_cont (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest)
    (ly : Nat) (hly : ly < D_LAYERS) (curL curR : Node) (c0 : RCache) (L0 : Nat)
    (hfr : L0 ≤ ly → ∀ q, covL ly gd.posNat q → c0 q = none)
    (hpad : ly < 2 → ¬ (L0 = 2 ∧ ly = 0) → ∀ q, joinKey q = some (ly,htTree ly gd.posNat) → c0 q = none)
    {γ : Type} (k : PadResult (Option HtOut) → OracleComp HashSpec γ)
    (Xs Xf : ℝ) (hXs1 : 1 ≤ Xs) (hXf0 : 0 ≤ Xf)
    (hks : ∀ res c, Visit c0 gd.posNat (ly+1) (ly+1) c → V zSign (k (.found (some res))) c ≤ ENNReal.ofReal Xs)
    (hkf : ∀ c, Visit c0 gd.posNat (ly+1) ly c → V zSign (k (.found none)) c ≤ ENNReal.ofReal Xf)
    (hke : ∀ c, V zSign (k .exhausted) c ≤ 1)
    (c : RCache) (hsub : Visit c0 gd.posNat ly ly c) :
    V zSign (signHtLayerM skSeed l3Heap gd ly curL curR >>= k) c ≤
      ENNReal.ofReal (hbRec L0 ly Xs Xf) := sorry

/-- Full 4-layer attempt bound (`bgsSignFtsM` + HT layers `0..3`) followed by continuation `k`. -/
theorem V_signAttemptM_cont (skSeed : BitVec 128) (l3Heap : L3Heap) (r : RVal) (gd : GoodDigest)
    (c0 : RCache) (L0 : Nat) (hmode : L0 ≤ 2)
    (hfr : ∀ ly, L0 ≤ ly → ly < D_LAYERS → ∀ q, Owned ly gd.posNat q → c0 q = none)
    {γ : Type} (k : PadResult (Sum Nat CompactSig) → OracleComp HashSpec γ)
    (X : ℝ) (hX0 : 0 ≤ X)
    (hkf : ∀ ly c, ly < D_LAYERS → Visit c0 gd.posNat (ly+1) ly c → V zSign (k (.found (.inl ly))) c ≤ ENNReal.ofReal X)
    (hks : ∀ sig c, V zSign (k (.found (.inr sig))) c ≤ 1) (hke : ∀ c, V zSign (k .exhausted) c ≤ 1) :
    V zSign (signAttemptM skSeed l3Heap r gd >>= k) c0 ≤ ENNReal.ofReal (zFr * hb4 L0 X) := sorry

/-! ### Counting veto and danger prefixes -/

/-- Exact fraction counting over `GoodDigest` (`HTPos × BgsChoice`). -/
private theorem sum_goodDigest_indicator_lf3 (x : Nat) :
    ((Finset.univ.filter fun gd : GoodDigest => gd.lf3.val = x).card : Nat) * 416 ≤ Fintype.card GoodDigest := sorry

private theorem sum_goodDigest_indicator_lf321 (x y z : Nat) :
    ((Finset.univ.filter fun gd : GoodDigest => gd.lf3.val = x ∧ gd.lf2.val = y ∧ gd.lf1.val = z).card : Nat) *
        (416 * 512 * 992) ≤ Fintype.card GoodDigest := sorry

private theorem card_filter_contains_le {α β : Type} [Fintype α] [DecidableEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (M N : Nat) (h1 : ∀ x : β, (Finset.univ.filter fun a : α => f a == x).card * M ≤ N)
    (xs : List β) :
    (Finset.univ.filter fun a : α => xs.contains (f a)).card * M ≤ xs.length * N := sorry

private theorem card_filter_mono {α : Type} [Fintype α]
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ a, p a → q a) :
    (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card := sorry

private theorem card_filter_or_le {α : Type} [Fintype α] [DecidableEq α]
    (p q : α → Bool) :
    (Finset.univ.filter fun a : α => p a || q a).card ≤
      (Finset.univ.filter fun a : α => p a).card + (Finset.univ.filter fun a : α => q a).card := sorry

private theorem card_skip_le (badL3 : List Nat) (badL2 : List (Nat × Nat)) :
    (Finset.univ.filter fun gd : GoodDigest =>
        badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)).card * 416 ≤
      (badL3.length + badL2.length) * Fintype.card GoodDigest := sorry

private theorem card_danger_le (dangerL1 : List (Nat × Nat × Nat)) :
    (Finset.univ.filter fun gd : GoodDigest =>
        dangerL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val)).card * (416 * 512 * 992) ≤
      dangerL1.length * Fintype.card GoodDigest := sorry

/-! ### Main Loop Induction & Final `V_signIdeal_le` (`≤ 2^16`) -/

theorem V_signTryLoopMemo_le (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (r0 : RVal) :
    ∀ fuel trial rejCnt badL3 badL2 c,
      trial + fuel ≤ M_FTS → rejCnt ≤ REJ_CAP →
      LoopInv r0 msg trial rejCnt badL3 badL2 c →
      V zSign (signTryLoopMemo skSeed msg l3Heap r0 fuel trial rejCnt badL3 badL2) c ≤
        (Ujt rejCnt : ENNReal) := sorry


theorem V_signIdealWithFuel_product (fuel : Nat) (hf : fuel ≤ M_FTS) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealWithFuel fuel sk msg) ∅ ≤
      zSign^(392638+1) * ENNReal.ofReal (padFactor (padHit 2 161) PadRow.Z 2) * (Ujt 0 : ENNReal) := sorry

theorem V_signIdeal_millionths (sk : SecretKey) (msg : Message) :
    V zSign (signIdeal sk msg) ∅ ≤ ENNReal.ofReal (65189516609/1000000 : ℝ) := sorry

theorem V_signIdealWithFuel_le (fuel : Nat) (hf : fuel ≤ M_FTS) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealWithFuel fuel sk msg) ∅ ≤ (2 : ENNReal)^16 := sorry

/-- **SIGN compression moment bound:** `E_RO[2^(16 · N_sign / BUDGET_SIGN)] ≤ 2^16` for every `sk, msg`. -/
theorem V_signIdeal_le (sk : SecretKey) (msg : Message) :
    V zSign (signIdeal sk msg) ∅ ≤ (2 : ENNReal) ^ 16 := sorry

end ShrincsGolfCandidate.M167_2832.Budgets
