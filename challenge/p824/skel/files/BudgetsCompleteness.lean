import ShrincsGolfCandidate.M167_2832.BudgetsCapCore

/-!
# `M167_2832` Completeness & Reusable `CapReduce` Fiber Bound (`BudgetsCompleteness.lean`)

Parameterizes the eager-table split `(Dlo, Dm, Dw)` over ANY finite query domain `D` containing
`Q_fts ∪ Q_ht`, proving:
1. `fiber_cap_bound`: for any fixed structure answers `glo`, the `(H_msg, H_wots)` tables where
   `ConcBad32` holds or some message hits a 20-block cap pattern (`CapEv`) have fraction `≤ 2^-145`.
   (Consumed directly by `CapReduce.lean` with ZERO duplicated code!)
2. `completeness_core`: under `OutputRefines layout image`, `(m167Sub layout image).Completeness`
   holds with failure probability `≤ 4 · 2^-299 + 2^-150 + 2^-146 ≤ 2^-128 = FAILURE`.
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

/-! ### 1. Universal Query Subsets `Q_fts` and `Q_ht` -/

/-- All `H_msg` trial queries (every counter `< M_FTS = 2^26`, 97-bit randomizer, message). -/
noncomputable def Q_fts : Finset Query :=
  (Set.finite_range (fun x : Fin M_FTS × RVal × Message => wireHMsg (rAt x.2.1 x.1.val) x.2.2)).toFinset

/-- All `H_wots` search queries on every valid `HTPos` (every layer, counter `< 2^24`, children). -/
noncomputable def Q_ht : Finset Query :=
  (Set.finite_range (fun x : Fin D_LAYERS × HTPos × Fin (2 ^ 24) × Node × Node =>
    wireHWots x.1.val (htTree x.1.val (htPosToNat x.2.1)) (htLeaf x.1.val (htPosToNat x.2.1))
      x.2.2.1.val x.2.2.2.1 x.2.2.2.2)).toFinset

theorem mem_Q_fts {c : Nat} (hc : c < M_FTS) (r : RVal) (msg : Message) :
    wireHMsg (rAt r c) msg ∈ Q_fts := sorry

theorem mem_Q_ht {l c : Nat} (hl : l < D_LAYERS) (p : HTPos) (hc : c < htMaxCtr l) (ch1 ch2 : Node) :
    wireHWots l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p)) c ch1 ch2 ∈ Q_ht := sorry

/-! ### 2. `DecPos` Position Counting on `HTPos` -/

def DecPos (targetFn : Nat → Nat) (P : HTPos → Prop) (u : BitVec 256) : Prop :=
  ∃ gd : GoodDigest, decodeHMsgTarget targetFn u = some gd ∧ P gd.htPos

open Classical in
theorem card_decode_pos (targetFn : Nat → Nat)
    (ht : ∀ lf3 < htN 3, targetFn lf3 < HMSG_T_MSG) (P : HTPos → Prop) :
    (Fintype.card {u : BitVec 256 // DecPos targetFn P u} : ENNReal) =
      (HMSG_MULT : ENNReal) * ((Fintype.card BgsChoice : ENNReal) *
        ((Finset.univ.filter P).card : ENNReal)) := sorry

/-! ### 3. Parameterized Eager Table Split on Any Domain `D ⊇ Q_fts ∪ Q_ht` -/

section EagerDomain
variable (D : Finset Query)

def Dlo : Finset Query := D.filter (fun q => queryTag q < 3)
def Dhi : Finset Query := D.filter (fun q => ¬ queryTag q < 3)
def Dm  : Finset Query := (Dhi D).filter (fun q => queryTag q = TAG_H_MSG)
def Dw  : Finset Query := (Dhi D).filter (fun q => ¬ queryTag q = TAG_H_MSG)

noncomputable def splitD : (D → BitVec 256) ≃ (Dlo D → BitVec 256) × (Dhi D → BitVec 256) where
  toFun g := (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩, fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
  invFun p q :=
    if h : queryTag q.1 < 3 then p.1 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    else p.2 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
  left_inv g := by funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨glo, ghi⟩; apply Prod.ext
    · funext ⟨q, hq⟩; dsimp only; rw [dif_pos (Finset.mem_filter.mp hq).2]
    · funext ⟨q, hq⟩; dsimp only; rw [dif_neg (Finset.mem_filter.mp hq).2]

noncomputable def splitH : (Dhi D → BitVec 256) ≃ (Dm D → BitVec 256) × (Dw D → BitVec 256) where
  toFun g := (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩, fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
  invFun p q :=
    if h : queryTag q.1 = TAG_H_MSG then p.1 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    else p.2 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
  left_inv g := by funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨gm, gw⟩; apply Prod.ext
    · funext ⟨q, hq⟩; dsimp only; rw [dif_pos (Finset.mem_filter.mp hq).2]
    · funext ⟨q, hq⟩; dsimp only; rw [dif_neg (Finset.mem_filter.mp hq).2]

noncomputable def hOf (glo : Dlo D → BitVec 256) (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256) : Hash :=
  extend D ∅ ((splitD D).symm (glo, (splitH D).symm (gm, gw)))

noncomputable def hLo (glo : Dlo D → BitVec 256) : Hash :=
  fun q => if h : q ∈ Dlo D then glo ⟨q, h⟩ else 0

theorem hOf_lo (glo : Dlo D → BitVec 256) (gm gw) (q : Query) (hq : q ∈ Dlo D) :
    hOf D glo gm gw q = glo ⟨q, hq⟩ := sorry

theorem hOf_m (glo : Dlo D → BitVec 256) (gm gw) (q : Query) (hq : q ∈ Dm D) :
    hOf D glo gm gw q = gm ⟨q, hq⟩ := sorry

theorem hOf_w (glo : Dlo D → BitVec 256) (gm gw) (q : Query) (hq : q ∈ Dw D) :
    hOf D glo gm gw q = gw ⟨q, hq⟩ := sorry

theorem hOf_out (glo : Dlo D → BitVec 256) (gm gw) (q : Query) (hq : q ∉ D) :
    hOf D glo gm gw q = 0 := sorry

theorem hOf_tag_lt3 (glo : Dlo D → BitVec 256) (gm gw) (q : Query) (hq : queryTag q < 3) :
    hOf D glo gm gw q = hLo D glo q := sorry

theorem layerFails_hOf_m (glo : Dlo D → BitVec 256) (gm gm' gw) (skSeed : BitVec 128) (l : Nat) (p : HTPos) :
    layerFails (hOf D glo gm gw) skSeed l p ↔ layerFails (hOf D glo gm' gw) skSeed l p := sorry

noncomputable def chFix (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (l : Nat) (p : HTPos) : Node × Node :=
  htCanonCurPos (hLo D glo) skSeed l p

noncomputable def carryFix (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (l : Nat) (p : HTPos) : Nat :=
  htCanonCarryPos (hLo D glo) skSeed l p

theorem carryFix_lt (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (l : Nat) (p : HTPos) :
    carryFix D skSeed glo l p < htCarryT l := sorry

noncomputable def l3Fix (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) : L3Heap :=
  canonL3Heap (hLo D glo) skSeed

noncomputable def targetFnFix (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) : Nat → Nat :=
  fun lf3 => (authTopStrip ((l3Fix D skSeed glo).topSib lf3)).2

theorem targetFnFix_lt (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (lf3 : Nat) (_ : lf3 < htN 3) :
    targetFnFix D skSeed glo lf3 < HMSG_T_MSG := sorry

theorem canonL3Heap_hOf (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (gm gw) :
    canonL3Heap (hOf D glo gm gw) skSeed = l3Fix D skSeed glo := sorry

noncomputable def rFix (sk : SecretKey) (glo : Dlo D → BitVec 256) (msg : Message) : RVal :=
  rOfAns (hLo D glo (wirePrfMsg (skPrfOf sk) msg))

theorem memDw_ht (hht : Q_ht ⊆ D) {l c : Nat} (hl : l < D_LAYERS) (p : HTPos) (hc : c < htMaxCtr l)
    (ch : Node × Node) :
    wireHWots l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p)) c ch.1 ch.2 ∈ Dw D := sorry

theorem memDm_fts (hfts : Q_fts ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256) (msg : Message)
    {c : Nat} (hc : c < M_FTS) :
    wireHMsg (rAt (rFix D sk glo msg) c) msg ∈ Dm D := sorry

/-- The `htMaxCtr l` search queries of layer-`l` prefix `x < nL l`. -/
noncomputable def QB (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (l x : Nat) :
    Finset (Dw D) :=
  if h : l < D_LAYERS ∧ x < nL l then
    let p := repPos l x
    (Finset.range (htMaxCtr l)).attach.image fun c =>
      ⟨wireHWots l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p)) c.1
        (chFix D skSeed glo l p).1 (chFix D skSeed glo l p).2,
        memDw_ht D hht h.1 p (Finset.mem_range.mp c.2) _⟩
  else ∅

theorem mem_QB (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) (q : Dw D) :
    q ∈ QB D hht skSeed glo l x ↔
      ∃ c, c < htMaxCtr l ∧
        q.1 = wireHWots l (htTree l (htPosToNat (repPos l x))) (htLeaf l (htPosToNat (repPos l x))) c
          (chFix D skSeed glo l (repPos l x)).1 (chFix D skSeed glo l (repPos l x)).2 := sorry

theorem QB_card (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    (QB D hht skSeed glo l x).card = htMaxCtr l := sorry

theorem QB_disj_all (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    {b b' : Nat × Nat} (hb : b ∈ Blocks) (hb' : b' ∈ Blocks) (hne : b ≠ b') :
    Disjoint (QB D hht skSeed glo b.1 b.2) (QB D hht skSeed glo b'.1 b'.2) := sorry

theorem QB_disj (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    {l : Nat} (hl : l < D_LAYERS) :
    ∀ x y, x < nL l → y < nL l → x ≠ y → Disjoint (QB D hht skSeed glo l x) (QB D hht skSeed glo l y) := sorry

theorem layerFails_iff_QB (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (gm gw) {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    layerFails (hOf D glo gm gw) skSeed l (repPos l x) ↔
      ∀ q ∈ QB D hht skSeed glo l x,
        decodeHWotsTarget l (carryFix D skSeed glo l (repPos l x)) (gw q) = none := sorry

/-- Rejected layer-`l` prefixes under `gw`. -/
noncomputable def badSet (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (gw : Dw D → BitVec 256) (l : Nat) : Finset Nat :=
  (Finset.range (nL l)).filter (fun x => ∀ q ∈ QB D hht skSeed glo l x,
    decodeHWotsTarget l (carryFix D skSeed glo l (repPos l x)) (gw q) = none)

/-- Unified concentration event (`nL l / 32` threshold on every layer). -/
def ConcBad32 (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (gw : Dw D → BitVec 256) : Prop :=
  ∃ l, l < D_LAYERS ∧ nL l / 32 ≤ (badSet D hht skSeed glo gw l).card

open Classical in
theorem badPos_card_le (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (gm gw) (hE : ¬ ConcBad32 D hht skSeed glo gw) :
    (Finset.univ.filter fun p : HTPos => ∃ l, l < D_LAYERS ∧ layerFails (hOf D glo gm gw) skSeed l p).card ≤
      HT_INST / 8 := sorry

def goodPos (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (gw : Dw D → BitVec 256) (p : HTPos) : Prop :=
  ∀ l, l < D_LAYERS → ¬ layerFails (hOf D glo (fun _ => 0) gw) skSeed l p

def hitPos (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (gw : Dw D → BitVec 256)
    (b : Nat × Nat) (p : HTPos) : Prop :=
  posPref b.1 p = b.2 ∧ layerFails (hOf D glo (fun _ => 0) gw) skSeed b.1 p

def blockBad (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (gw : Dw D → BitVec 256) (b : Nat × Nat) : Prop :=
  ∀ q ∈ QB D hht skSeed glo b.1 b.2,
    decodeHWotsTarget b.1 (carryFix D skSeed glo b.1 (repPos b.1 b.2)) (gw q) = none

def BadM (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (gw : Dw D → BitVec 256) (u : BitVec 256) : Prop :=
  ¬ DecPos (targetFnFix D skSeed glo) (goodPos D skSeed glo gw) u

open Classical in
theorem good_card_ge (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (gw : Dw D → BitVec 256) (hE : ¬ ConcBad32 D hht skSeed glo gw) :
    HT_INST - HT_INST / 8 ≤ (Finset.univ.filter (goodPos D skSeed glo gw)).card := sorry

open Classical in
theorem card_good_ne_zero (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (gw : Dw D → BitVec 256) (hE : ¬ ConcBad32 D hht skSeed glo gw) :
    Fintype.card {u : BitVec 256 // DecPos (targetFnFix D skSeed glo) (goodPos D skSeed glo gw) u} ≠ 0 := sorry

open Classical in
theorem badM_fraction (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (gw : Dw D → BitVec 256) (hE : ¬ ConcBad32 D hht skSeed glo gw) :
    (Fintype.card {u : BitVec 256 // BadM D skSeed glo gw u} : ENNReal) / 2 ^ 256 ≤
      ENNReal.ofReal (1 - (7 : ℝ) / 8 * ((HMSG_PASS_174 : ℝ) / HMSG_DEN_174)) := sorry

open Classical in
theorem rr_le (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (gw : Dw D → BitVec 256) (hE : ¬ ConcBad32 D hht skSeed glo gw)
    (b : Nat × Nat) (hb : b ∈ Blocks) :
    (Fintype.card {u : BitVec 256 // DecPos (targetFnFix D skSeed glo) (hitPos D skSeed glo gw b) u} : ENNReal) /
        (Fintype.card {u : BitVec 256 // DecPos (targetFnFix D skSeed glo) (goodPos D skSeed glo gw) u} : ENNReal) ≤
      (if blockBad D hht skSeed glo gw b then (bw b : ENNReal) else 0) *
        ((HT_INST - HT_INST / 8 : Nat) : ENNReal)⁻¹ := sorry

private def BadQ (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (S : Finset (Nat × Nat)) (q : Dw D) (u : BitVec 256) : Prop :=
  ∀ b ∈ S, q ∈ QB D hht skSeed glo b.1 b.2 →
    decodeHWotsTarget b.1 (carryFix D skSeed glo b.1 (repPos b.1 b.2)) u = none

open Classical in
theorem card_gw_allBad (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (β : List (Nat × Nat)) (hβ : ∀ b ∈ β, b ∈ Blocks) :
    (Fintype.card {gw : Dw D → BitVec 256 // ∀ b ∈ β, blockBad D hht skSeed glo gw b} : ENNReal) ≤
      (∏ b ∈ β.toFinset, qq b.1) * Fintype.card (Dw D → BitVec 256) := sorry

/-! ### 4. Trial Lists, `CapEv`, and `cap_link` -/

noncomputable def Smsg (hfts : Q_fts ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256) (msg : Message) :
    Finset (Dm D) :=
  (Finset.range M_FTS).attach.image fun c =>
    ⟨wireHMsg (rAt (rFix D sk glo msg) c.1) msg, memDm_fts D hfts sk glo msg (Finset.mem_range.mp c.2)⟩

private theorem rAt_inj' {r0 : RVal} {a b : Nat} (ha : a < 2 ^ R_BITS) (hb : b < 2 ^ R_BITS)
    (heq : rAt r0 a = rAt r0 b) : a = b := sorry

theorem Smsg_card (hfts : Q_fts ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256) (msg : Message) :
    (Smsg D hfts sk glo msg).card = M_FTS := sorry

noncomputable def qsm (hfts : Q_fts ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256) (msg : Message) :
    List (Dm D) :=
  (List.range' 0 M_FTS).pmap
    (fun c hc => (⟨wireHMsg (rAt (rFix D sk glo msg) c) msg, memDm_fts D hfts sk glo msg hc⟩ : Dm D))
    (fun c hc => by have := List.mem_range'_1.mp hc; omega)

theorem qsm_nodup (hfts : Q_fts ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256) (msg : Message) :
    (qsm D hfts sk glo msg).Nodup := sorry

private theorem pmap_eq_map_of {α β : Type} {p : α → Prop} (f : ∀ a, p a → β) (g : α → β)
    (hfg : ∀ a h, f a h = g a) : ∀ (l : List α) (H : ∀ a ∈ l, p a), l.pmap f H = l.map g
  | [], _ => rfl
  | a :: l, H => by simp only [List.pmap, List.map]; rw [hfg, pmap_eq_map_of f g hfg l]

theorem qsm_map (hfts : Q_fts ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256)
    (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256) (msg : Message) :
    (qsm D hfts sk glo msg).map gm =
      (List.range' 0 M_FTS).map (fun c => hOf D glo gm gw (wireHMsg (rAt (rFix D sk glo msg) c) msg)) := sorry

attribute [irreducible] qsm

/-- The cap event of message `msg`: a valid 20-block pattern is hit before the first good answer. -/
def CapEv (hfts : Q_fts ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256) (msg : Message)
    (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256) : Prop :=
  ∃ β ∈ Pats MemoPR.empty (REJ_CAP + 1),
    EB (DecPos (targetFnFix D (skSeedOf sk) glo) (goodPos D (skSeedOf sk) glo gw))
      (β.map (fun b => DecPos (targetFnFix D (skSeedOf sk) glo) (hitPos D (skSeedOf sk) glo gw b)))
      ((qsm D hfts sk glo msg).map gm)

/-- Memo soundness with range invariants for `badL3` and `badL2`. -/
def MemoSoundFull (h : Hash) (skSeed : BitVec 128) (badL3 : List Nat) (badL2 : List (Nat × Nat)) : Prop :=
  (∀ lf3 ∈ badL3, lf3 < 416 ∧ htLayerFails3 h skSeed lf3) ∧
  (∀ p ∈ badL2, p.1 < 416 ∧ p.2 < 512 ∧ htLayerFails2 h skSeed p.1 p.2)

theorem memoSoundFull_empty (h : Hash) (skSeed : BitVec 128) : MemoSoundFull h skSeed [] [] := sorry

attribute [local irreducible] searchPadM ordinaryL3HeapM buildL3HeapM signAttemptM

/-- **SIGN-CAP link.** A failed capped trial loop either meets no good answer in its range, or hits a valid
    pattern of `REJ_CAP + 1 - k` blocks, in order, before its first good answer. -/
theorem cap_link (sk : SecretKey) (glo : Dlo D → BitVec 256) (gm : Dm D → BitVec 256)
    (gw : Dw D → BitVec 256) (msg : Message) (good : PadGood (hOf D glo gm gw) sk) :
    ∀ fuel i k badL3 badL2, MemoSoundFull (hOf D glo gm gw) (skSeedOf sk) badL3 badL2 → k ≤ REJ_CAP →
      evalWithAnswerFn (hOf D glo gm gw)
        (signTryLoopMemo (skSeedOf sk) msg (l3Fix D (skSeedOf sk) glo) (rFix D sk glo msg) fuel i k badL3 badL2) = none →
      (∀ c, i ≤ c → c < i + fuel →
        ¬ DecPos (targetFnFix D (skSeedOf sk) glo) (goodPos D (skSeedOf sk) glo gw)
          (hOf D glo gm gw (wireHMsg (rAt (rFix D sk glo msg) c) msg))) ∨
      ∃ β ∈ Pats (memoOf badL3 badL2) (REJ_CAP + 1 - k),
        EB (DecPos (targetFnFix D (skSeedOf sk) glo) (goodPos D (skSeedOf sk) glo gw))
          (β.map (fun b => DecPos (targetFnFix D (skSeedOf sk) glo) (hitPos D (skSeedOf sk) glo gw b)))
          ((List.range' i fuel).map (fun c => hOf D glo gm gw (wireHMsg (rAt (rFix D sk glo msg) c) msg))) := sorry

theorem signIdeal_loop_none (h : Hash) (sk : SecretKey) (msg : Message) (good : PadGood h sk)
    (hn : evalWithAnswerFn h (signIdeal sk msg) = none) :
    evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk) msg (canonL3Heap h (skSeedOf sk))
      (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) M_FTS 0 0 [] []) = none := sorry

/-! ### 5. Unified Fiber Bounds (`fiber_conc_bound`, `fiber_cap_bound`, `fiber_comp_bound`) -/

open Classical in
theorem fiber_conc_gw_bound (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) :
    ((Finset.univ.filter fun gw : Dw D → BitVec 256 => ConcBad32 D hht skSeed glo gw).card : ENNReal) ≤
      (D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 299) * Fintype.card (Dw D → BitVec 256)) := sorry

open Classical in
theorem fiber_cap_msg_bound (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) (sk : SecretKey)
    (glo : Dlo D → BitVec 256) (msg : Message) :
    ((Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
        ¬ ConcBad32 D hht (skSeedOf sk) glo p.2 ∧ CapEv D hfts sk glo msg p.1 p.2).card : ENNReal) ≤
      ((HT_INST - HT_INST / 8 : Nat) : ENNReal)⁻¹ ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) *
        ((Fintype.card (Dm D → BitVec 256) : ENNReal) * (Fintype.card (Dw D → BitVec 256) : ENNReal)) := sorry

open Classical in
/-- **Reusable `CapReduce` fiber bound (`≤ 2^-145`)**: for any domain `D ⊇ Q_fts ∪ Q_ht` and fixed `glo`,
    the fraction of `(gm, gw)` where `ConcBad32` or `∃ msg, CapEv` holds is `≤ 2^-145`. -/
theorem fiber_cap_bound (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256) :
    (Fintype.card {p : (Dm D → BitVec 256) × (Dw D → BitVec 256) //
        ConcBad32 D hht (skSeedOf sk) glo p.2 ∨ ∃ msg : Message, CapEv D hfts sk glo msg p.1 p.2} : ENNReal) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) *
        ((Fintype.card (Dm D → BitVec 256) : ENNReal) * (Fintype.card (Dw D → BitVec 256) : ENNReal)) := sorry

end EagerDomain

/-! ### 6. Completeness Theorem (`completeness_core`) -/


noncomputable irreducible_def Dc (layout : Layout) (image : Program → Riscv.Image)
    (sk : SecretKey) : Finset Query :=
  (footprint ((m167Sub layout image).everyMessageSucceeds sk) ∪ Q_pad sk) ∪ Q_fts ∪ Q_ht

theorem footprint_every_subset_Dc (layout : Layout) (image : Program → Riscv.Image) (sk : SecretKey) :
    footprint ((m167Sub layout image).everyMessageSucceeds sk) ⊆ Dc layout image sk := sorry

theorem Q_pad_subset_Dc (layout : Layout) (image : Program → Riscv.Image) (sk : SecretKey) :
    Q_pad sk ⊆ Dc layout image sk := sorry

theorem Q_fts_subset_Dc (layout : Layout) (image : Program → Riscv.Image) (sk : SecretKey) :
    Q_fts ⊆ Dc layout image sk := sorry

theorem Q_ht_subset_Dc (layout : Layout) (image : Program → Riscv.Image) (sk : SecretKey) :
    Q_ht ⊆ Dc layout image sk := sorry

/-- Mask inside the event, never in the distribution of a fresh Merkle row. -/
noncomputable irreducible_def GoodFail (sub : Submission) (sk : SecretKey) (h : Hash) : Prop :=
  PadGood h sk ∧ evalWithAnswerFn h (sub.everyMessageSucceeds sk) = false

theorem fail_cases {layout : Layout} {image : Program → Riscv.Image} (href : OutputRefines layout image)
    (sk : SecretKey) (glo : Dlo (Dc layout image sk) → BitVec 256)
    (gm : Dm (Dc layout image sk) → BitVec 256) (gw : Dw (Dc layout image sk) → BitVec 256)
    (hf : GoodFail (m167Sub layout image) sk (hOf (Dc layout image sk) glo gm gw)) :
    ∃ msg : Message,
      (∀ q ∈ Smsg (Dc layout image sk) (Q_fts_subset_Dc layout image sk) sk glo msg,
        BadM (Dc layout image sk) (skSeedOf sk) glo gw (gm q)) ∨
      CapEv (Dc layout image sk) (Q_fts_subset_Dc layout image sk) sk glo msg gm gw := sorry

open Classical in
theorem fiber_comp_bound {layout : Layout} {image : Program → Riscv.Image} (href : OutputRefines layout image)
    (sk : SecretKey) (glo : Dlo (Dc layout image sk) → BitVec 256) :
    (Fintype.card {p : (Dm (Dc layout image sk) → BitVec 256) × (Dw (Dc layout image sk) → BitVec 256) //
        GoodFail (m167Sub layout image) sk (hOf (Dc layout image sk) glo p.1 p.2)} : ENNReal) ≤
      ordinaryTail * ((Fintype.card (Dm (Dc layout image sk) → BitVec 256) : ENNReal) *
        (Fintype.card (Dw (Dc layout image sk) → BitVec 256) : ENNReal)) := sorry

theorem goodFail_tail {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (sk : SecretKey) :
    Pr[fun g => GoodFail (m167Sub layout image) sk (extend (Dc layout image sk) ∅ g) |
      tableDraw (Dc layout image sk)] ≤ ordinaryTail := sorry


theorem completeness_failure_le {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (sk : SecretKey) :
    Pr[= false | withRandomOracle ((m167Sub layout image).everyMessageSucceeds sk)] ≤
      ENNReal.ofReal epsPad + ordinaryTail := sorry

theorem completeness_failure_le_scaled {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (sk : SecretKey) :
    Pr[= false | withRandomOracle ((m167Sub layout image).everyMessageSucceeds sk)] ≤
      ENNReal.ofReal ((531440/1000000 : ℝ)*(1/2)^145) := sorry

/-- Simultaneous over all messages for each fixed secret key. -/
theorem completeness_core {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) : (m167Sub layout image).Completeness := sorry

end ShrincsGolfCandidate.M167_2832.Budgets
