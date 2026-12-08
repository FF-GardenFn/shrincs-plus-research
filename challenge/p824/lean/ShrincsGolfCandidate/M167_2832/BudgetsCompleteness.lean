-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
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
    wireHMsg (rAt r c) msg ∈ Q_fts := by
  unfold Q_fts
  exact (Set.Finite.mem_toFinset _).mpr ⟨(⟨c, hc⟩, r, msg), rfl⟩

theorem mem_Q_ht {l c : Nat} (hl : l < D_LAYERS) (p : HTPos) (hc : c < htMaxCtr l) (ch1 ch2 : Node) :
    wireHWots l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p)) c ch1 ch2 ∈ Q_ht := by
  unfold Q_ht
  exact (Set.Finite.mem_toFinset _).mpr ⟨(⟨l, hl⟩, p, ⟨c, lt_trans hc (htMaxCtr_lt_pow24 l)⟩, ch1, ch2), rfl⟩

/-! ### 2. `DecPos` Position Counting on `HTPos` -/

def DecPos (targetFn : Nat → Nat) (P : HTPos → Prop) (u : BitVec 256) : Prop :=
  ∃ gd : GoodDigest, decodeHMsgTarget targetFn u = some gd ∧ P gd.htPos

open Classical in
theorem card_decode_pos (targetFn : Nat → Nat)
    (ht : ∀ lf3 < htN 3, targetFn lf3 < HMSG_T_MSG) (P : HTPos → Prop) :
    (Fintype.card {u : BitVec 256 // DecPos targetFn P u} : ENNReal) =
      (HMSG_MULT : ENNReal) * ((Fintype.card BgsChoice : ENNReal) *
        ((Finset.univ.filter P).card : ENNReal)) := by
  unfold DecPos
  rw [Fintype.card_subtype]
  have hsplit : ∀ u : BitVec 256,
      (if ∃ gd : GoodDigest, decodeHMsgTarget targetFn u = some gd ∧ P gd.htPos then (1 : ENNReal) else 0) =
      ∑ gd : GoodDigest, if decodeHMsgTarget targetFn u = some gd then (if P gd.htPos then (1 : ENNReal) else 0) else 0 := by
    intro u
    cases hd : decodeHMsgTarget targetFn u with
    | none => simp
    | some gd0 =>
      simp only [Option.some.injEq, exists_eq_left', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h1 : ((Finset.univ.filter fun u : BitVec 256 =>
        ∃ gd : GoodDigest, decodeHMsgTarget targetFn u = some gd ∧ P gd.htPos).card : ENNReal) =
      ∑ u : BitVec 256, (if ∃ gd : GoodDigest, decodeHMsgTarget targetFn u = some gd ∧ P gd.htPos then (1 : ENNReal) else 0) := by
    rw [Finset.sum_boole]
  rw [h1, Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_comm]
  have hfib : ∀ gd : GoodDigest, ∑ u : BitVec 256,
      (if decodeHMsgTarget targetFn u = some gd then (if P gd.htPos then (1 : ENNReal) else 0) else 0) =
        (HMSG_MULT : ENNReal) * (if P gd.htPos then 1 else 0) := by
    intro gd
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_decodeHMsgTarget_fiber targetFn ht]
  rw [Finset.sum_congr rfl (fun gd _ => hfib gd), ← Finset.mul_sum]
  -- Sum over `GoodDigest ≃ HTPos × BgsChoice`
  let e : GoodDigest ≃ HTPos × BgsChoice := goodDigestEquiv
  have hsum : (∑ gd : GoodDigest, (if P gd.htPos then (1 : ENNReal) else 0)) =
      (Fintype.card BgsChoice : ENNReal) * ((Finset.univ.filter P).card : ENNReal) := by
    have hbij := Fintype.sum_equiv e (fun gd => if P gd.htPos then (1 : ENNReal) else 0)
      (fun p : HTPos × BgsChoice => if P p.1 then (1 : ENNReal) else 0) (fun gd => rfl)
    rw [hbij, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_boole]
  rw [hsum]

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
    hOf D glo gm gw q = glo ⟨q, hq⟩ := by
  have hqD : q ∈ D := (Finset.mem_filter.mp hq).1
  have ht : queryTag q < 3 := (Finset.mem_filter.mp hq).2
  simp [hOf, extend, hqD, splitD, ht]

theorem hOf_m (glo : Dlo D → BitVec 256) (gm gw) (q : Query) (hq : q ∈ Dm D) :
    hOf D glo gm gw q = gm ⟨q, hq⟩ := by
  have hqH : q ∈ Dhi D := (Finset.mem_filter.mp hq).1
  have hqD : q ∈ D := (Finset.mem_filter.mp hqH).1
  have ht3 : queryTag q = TAG_H_MSG := (Finset.mem_filter.mp hq).2
  simp [hOf, extend, hqD, splitD, splitH, ht3]

theorem hOf_w (glo : Dlo D → BitVec 256) (gm gw) (q : Query) (hq : q ∈ Dw D) :
    hOf D glo gm gw q = gw ⟨q, hq⟩ := by
  have hqH : q ∈ Dhi D := (Finset.mem_filter.mp hq).1
  have hqD : q ∈ D := (Finset.mem_filter.mp hqH).1
  have ht : ¬ queryTag q < 3 := (Finset.mem_filter.mp hqH).2
  have ht3 : ¬ queryTag q = TAG_H_MSG := (Finset.mem_filter.mp hq).2
  simp [hOf, extend, hqD, splitD, splitH, ht, ht3]

theorem hOf_out (glo : Dlo D → BitVec 256) (gm gw) (q : Query) (hq : q ∉ D) :
    hOf D glo gm gw q = 0 := by
  simp [hOf, extend, hq]; rfl

theorem hOf_tag_lt3 (glo : Dlo D → BitVec 256) (gm gw) (q : Query) (hq : queryTag q < 3) :
    hOf D glo gm gw q = hLo D glo q := by
  by_cases hD : q ∈ D
  · have hlo : q ∈ Dlo D := Finset.mem_filter.mpr ⟨hD, hq⟩
    rw [hOf_lo D glo gm gw q hlo]; simp [hLo, hlo]
  · have hlo : q ∉ Dlo D := fun h => hD (Finset.mem_filter.mp h).1
    rw [hOf_out D glo gm gw q hD]; simp [hLo, hlo]

theorem layerFails_hOf_m (glo : Dlo D → BitVec 256) (gm gm' gw) (skSeed : BitVec 128) (l : Nat) (p : HTPos) :
    layerFails (hOf D glo gm gw) skSeed l p ↔ layerFails (hOf D glo gm' gw) skSeed l p := by
  refine layerFails_congr_hash (fun q hq => ?_) _ _ _
  by_cases hD : q ∈ D
  · by_cases hlo : queryTag q < 3
    · rw [hOf_lo D glo gm gw q (Finset.mem_filter.mpr ⟨hD, hlo⟩),
        hOf_lo D glo gm' gw q (Finset.mem_filter.mpr ⟨hD, hlo⟩)]
    · have hH : q ∈ Dhi D := Finset.mem_filter.mpr ⟨hD, hlo⟩
      rw [hOf_w D glo gm gw q (Finset.mem_filter.mpr ⟨hH, hq⟩),
        hOf_w D glo gm' gw q (Finset.mem_filter.mpr ⟨hH, hq⟩)]
  · rw [hOf_out D glo gm gw q hD, hOf_out D glo gm' gw q hD]

noncomputable def chFix (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (l : Nat) (p : HTPos) : Node × Node :=
  htCanonCurPos (hLo D glo) skSeed l p

noncomputable def carryFix (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (l : Nat) (p : HTPos) : Nat :=
  htCanonCarryPos (hLo D glo) skSeed l p

theorem carryFix_lt (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (l : Nat) (p : HTPos) :
    carryFix D skSeed glo l p < htCarryT l :=
  htCanonCarryPos_lt (hLo D glo) skSeed l p

noncomputable def l3Fix (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) : L3Heap :=
  canonL3Heap (hLo D glo) skSeed

noncomputable def targetFnFix (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) : Nat → Nat :=
  fun lf3 => (authTopStrip ((l3Fix D skSeed glo).topSib lf3)).2

theorem targetFnFix_lt (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (lf3 : Nat) (_ : lf3 < htN 3) :
    targetFnFix D skSeed glo lf3 < HMSG_T_MSG :=
  authTopStrip_carry_lt _

theorem canonL3Heap_hOf (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) (gm gw) :
    canonL3Heap (hOf D glo gm gw) skSeed = l3Fix D skSeed glo := by
  have hc := evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_buildL3HeapM skSeed false)
    (fun q hq => hOf_tag_lt3 D glo gm gw q (by omega))
  have he := evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_ordinaryL3BuildM skSeed)
    (fun q hq => hOf_tag_lt3 D glo gm gw q (by omega))
  unfold l3Fix
  rw [canonL3Heap_eq_build, canonL3Heap_eq_build, hc, he]

noncomputable def rFix (sk : SecretKey) (glo : Dlo D → BitVec 256) (msg : Message) : RVal :=
  rOfAns (hLo D glo (wirePrfMsg (skPrfOf sk) msg))

theorem memDw_ht (hht : Q_ht ⊆ D) {l c : Nat} (hl : l < D_LAYERS) (p : HTPos) (hc : c < htMaxCtr l)
    (ch : Node × Node) :
    wireHWots l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p)) c ch.1 ch.2 ∈ Dw D := by
  have hD : _ ∈ D := hht (mem_Q_ht hl p hc ch.1 ch.2)
  have ht := queryTag_wireHWots l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p)) c ch.1 ch.2
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD, ?_⟩, ?_⟩
  · rw [ht]; unfold TAG_H_WOTS; omega
  · rw [ht]; unfold TAG_H_WOTS TAG_H_MSG; omega

theorem memDm_fts (hfts : Q_fts ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256) (msg : Message)
    {c : Nat} (hc : c < M_FTS) :
    wireHMsg (rAt (rFix D sk glo msg) c) msg ∈ Dm D := by
  have hD : _ ∈ D := hfts (mem_Q_fts hc (rFix D sk glo msg) msg)
  have ht := queryTag_wireHMsg (rAt (rFix D sk glo msg) c) msg
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD, ?_⟩, ht⟩
  rw [ht]; unfold TAG_H_MSG; omega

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
          (chFix D skSeed glo l (repPos l x)).1 (chFix D skSeed glo l (repPos l x)).2 := by
  unfold QB
  rw [dif_pos ⟨hl, hx⟩, Finset.mem_image]
  exact ⟨fun ⟨⟨c, hc⟩, _, heq⟩ => ⟨c, Finset.mem_range.mp hc, congrArg Subtype.val heq.symm⟩,
    fun ⟨c, hc, hq⟩ => ⟨⟨c, Finset.mem_range.mpr hc⟩, Finset.mem_attach _ _, Subtype.ext hq.symm⟩⟩

theorem QB_card (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    (QB D hht skSeed glo l x).card = htMaxCtr l := by
  unfold QB
  rw [dif_pos ⟨hl, hx⟩, Finset.card_image_of_injective _ ?_]
  · simp
  · rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq
    have hq := congrArg Subtype.val heq; dsimp only at hq
    have hl16 : l < 16 := lt_of_lt_of_le hl (by unfold D_LAYERS; decide)
    have hp := htPosToNat_lt (repPos l x)
    exact Subtype.ext (wireHWots_inj hl16 hl16 (htTree_lt hp) (htTree_lt hp) (htLeaf_lt hl) (htLeaf_lt hl)
      (lt_trans (Finset.mem_range.mp hc1) (htMaxCtr_lt_pow24 l))
      (lt_trans (Finset.mem_range.mp hc2) (htMaxCtr_lt_pow24 l)) hq).2.2.2.1

theorem QB_disj_all (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    {b b' : Nat × Nat} (hb : b ∈ Blocks) (hb' : b' ∈ Blocks) (hne : b ≠ b') :
    Disjoint (QB D hht skSeed glo b.1 b.2) (QB D hht skSeed glo b'.1 b'.2) := by
  obtain ⟨l1, x1⟩ := b; obtain ⟨l2, x2⟩ := b'
  have hb1 := mem_Blocks.mp hb; have hb2 := mem_Blocks.mp hb'
  dsimp only at hb1 hb2 ⊢
  rw [Finset.disjoint_left]; intro q h1 h2
  obtain ⟨c1, hc1, e1⟩ := (mem_QB D hht skSeed glo hb1.1 hb1.2 q).mp h1
  obtain ⟨c2, hc2, e2⟩ := (mem_QB D hht skSeed glo hb2.1 hb2.2 q).mp h2
  rw [e1] at e2
  have hl16 : l1 < 16 := lt_of_lt_of_le hb1.1 (by unfold D_LAYERS; decide)
  have hl16' : l2 < 16 := lt_of_lt_of_le hb2.1 (by unfold D_LAYERS; decide)
  have hpx := htPosToNat_lt (repPos l1 x1); have hpy := htPosToNat_lt (repPos l2 x2)
  obtain ⟨hll, htt, hlf, -⟩ := wireHWots_inj hl16 hl16' (htTree_lt hpx) (htTree_lt hpy)
    (htLeaf_lt hb1.1) (htLeaf_lt hb2.1) (lt_trans hc1 (htMaxCtr_lt_pow24 _))
    (lt_trans hc2 (htMaxCtr_lt_pow24 _)) e2
  subst hll
  apply hne
  have hx := posPref_eq_of_htTree_htLeaf hb1.1 htt hlf
  rw [posPref_repPos hb1.1 hb1.2, posPref_repPos hb1.1 hb2.2] at hx
  exact Prod.ext rfl hx

theorem QB_disj (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    {l : Nat} (hl : l < D_LAYERS) :
    ∀ x y, x < nL l → y < nL l → x ≠ y → Disjoint (QB D hht skSeed glo l x) (QB D hht skSeed glo l y) :=
  fun x y hx hy hne =>
    QB_disj_all D hht skSeed glo (b := (l, x)) (b' := (l, y))
      (mem_Blocks.mpr ⟨hl, hx⟩) (mem_Blocks.mpr ⟨hl, hy⟩) (fun h => hne (congrArg Prod.snd h))

theorem layerFails_iff_QB (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (gm gw) {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    layerFails (hOf D glo gm gw) skSeed l (repPos l x) ↔
      ∀ q ∈ QB D hht skSeed glo l x,
        decodeHWotsTarget l (carryFix D skSeed glo l (repPos l x)) (gw q) = none := by
  have hcur : htCanonCurPos (hOf D glo gm gw) skSeed l (repPos l x) = chFix D skSeed glo l (repPos l x) :=
    htCanonCurPos_congr (fun q hq => hOf_tag_lt3 D glo gm gw q (by omega)) _ _ _
  have hcar : htCanonCarryPos (hOf D glo gm gw) skSeed l (repPos l x) = carryFix D skSeed glo l (repPos l x) :=
    htCanonCarryPos_congr (fun q hq => hOf_tag_lt3 D glo gm gw q (by omega)) _ _ _
  rw [layerFails_iff, hcur, hcar]
  constructor
  · intro hall q hq
    obtain ⟨c, hc, hqc⟩ := (mem_QB D hht skSeed glo hl hx q).mp hq
    have := hall c hc
    rw [hOf_w D glo gm gw _ (memDw_ht D hht hl (repPos l x) hc _)] at this
    rw [show q = ⟨_, memDw_ht D hht hl (repPos l x) hc (chFix D skSeed glo l (repPos l x))⟩ from Subtype.ext hqc]
    exact this
  · intro hall c hc
    rw [hOf_w D glo gm gw _ (memDw_ht D hht hl (repPos l x) hc _)]
    exact hall _ ((mem_QB D hht skSeed glo hl hx _).mpr ⟨c, hc, rfl⟩)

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
      HT_INST / 8 := by
  have hlayer : ∀ l, l < D_LAYERS →
      (Finset.univ.filter fun p : HTPos => layerFails (hOf D glo gm gw) skSeed l p).card ≤ HT_INST / 32 := by
    intro l hl
    have hsub : (Finset.univ.filter fun p : HTPos => layerFails (hOf D glo gm gw) skSeed l p) ⊆
        (badSet D hht skSeed glo gw l).biUnion (fun x => Finset.univ.filter fun p : HTPos => posPref l p = x) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_biUnion]
      have hx := posPref_lt hl p
      refine ⟨posPref l p, ?_, ?_⟩
      · unfold badSet; rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr hx, (layerFails_iff_QB D hht skSeed glo gm gw hl hx).mp ?_⟩
        exact (layerFails_congr_pref _ _ hl (posPref_repPos hl hx).symm).mp hp.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _
      (fun x _ => card_posPref_le l x hl))
    have hlt : (badSet D hht skSeed glo gw l).card < nL l / 32 := by
      by_contra hc; exact hE ⟨l, hl, by omega⟩
    have h32 : (nL l / 32) * bwL l = HT_INST / 32 := by
      have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    calc _ ≤ (badSet D hht skSeed glo gw l).card * bwL l := hcard
      _ ≤ (nL l / 32) * bwL l := Nat.mul_le_mul_right _ hlt.le
      _ = HT_INST / 32 := h32
  have hsub : (Finset.univ.filter fun p : HTPos => ∃ l, l < D_LAYERS ∧ layerFails (hOf D glo gm gw) skSeed l p) ⊆
      (Finset.range D_LAYERS).biUnion (fun l => Finset.univ.filter fun p : HTPos => layerFails (hOf D glo gm gw) skSeed l p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range] at hp ⊢
    exact hp
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.range D_LAYERS).card * (HT_INST / 32) :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun l hl => hlayer l (Finset.mem_range.mp hl))
    _ ≤ HT_INST / 8 := by rw [Finset.card_range]; decide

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
    HT_INST - HT_INST / 8 ≤ (Finset.univ.filter (goodPos D skSeed glo gw)).card := by
  have hc := badPos_card_le D hht skSeed glo (fun _ => 0) gw hE
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset HTPos)) (goodPos D skSeed glo gw)
  have heq : (Finset.univ.filter fun p : HTPos => ¬ goodPos D skSeed glo gw p) =
      (Finset.univ.filter fun p : HTPos => ∃ l, l < D_LAYERS ∧ layerFails (hOf D glo (fun _ => 0) gw) skSeed l p) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodPos, not_forall, not_not, exists_prop]
  rw [heq, Finset.card_univ, card_htPos] at hsplit
  omega

open Classical in
theorem card_good_ne_zero (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (gw : Dw D → BitVec 256) (hE : ¬ ConcBad32 D hht skSeed glo gw) :
    Fintype.card {u : BitVec 256 // DecPos (targetFnFix D skSeed glo) (goodPos D skSeed glo gw) u} ≠ 0 := by
  have h := card_decode_pos (targetFnFix D skSeed glo) (targetFnFix_lt D skSeed glo) (goodPos D skSeed glo gw)
  have hnat : Fintype.card {u : BitVec 256 // DecPos (targetFnFix D skSeed glo) (goodPos D skSeed glo gw) u} =
      HMSG_MULT * (Fintype.card BgsChoice * (Finset.univ.filter (goodPos D skSeed glo gw)).card) := by
    exact_mod_cast h
  rw [hnat, card_bgsChoice]
  have hg := good_card_ge D hht skSeed glo gw hE
  have hpos : 0 < HT_INST - HT_INST / 8 := by decide
  have hM : 0 < HMSG_MULT := by decide
  have hB : 0 < 2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL := by unfold BGS_N0 BGS_NM BGS_NL; positivity
  exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos hM (Nat.mul_pos hB (lt_of_lt_of_le hpos hg)))

open Classical in
theorem badM_fraction (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (gw : Dw D → BitVec 256) (hE : ¬ ConcBad32 D hht skSeed glo gw) :
    (Fintype.card {u : BitVec 256 // BadM D skSeed glo gw u} : ENNReal) / 2 ^ 256 ≤
      ENNReal.ofReal (1 - (7 : ℝ) / 8 * ((HMSG_PASS_174 : ℝ) / HMSG_DEN_174)) := by
  set nBad : Nat := Fintype.card {u : BitVec 256 // BadM D skSeed glo gw u}
  set nGood : Nat := Fintype.card {u : BitVec 256 // DecPos (targetFnFix D skSeed glo) (goodPos D skSeed glo gw) u}
  have hcomp : nBad + nGood = 2 ^ 256 := by
    dsimp only [nBad, nGood]
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (BadM D skSeed glo gw) =
        Finset.univ.filter (fun u : BitVec 256 => ¬ DecPos (targetFnFix D skSeed glo) (goodPos D skSeed glo gw) u) := by
      ext u; simp [BadM]
    rw [hfilt, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, card_bitVec_any]
  have hgoodC : nGood =
      HMSG_MULT * (Fintype.card BgsChoice * (Finset.univ.filter (goodPos D skSeed glo gw)).card) := by
    exact_mod_cast card_decode_pos (targetFnFix D skSeed glo) (targetFnFix_lt D skSeed glo) (goodPos D skSeed glo gw)
  have hg := good_card_ge D hht skSeed glo gw hE
  have h78 : 7 * HT_INST = 8 * (HT_INST - HT_INST / 8) := by decide
  have hlbNat : 7 * (2 ^ 82 * HMSG_PASS_174) ≤ 8 * nGood := by
    rw [hgoodC, card_bgsChoice, ← hmsg_pass_factor]
    calc 7 * (HT_INST * (2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL) * HMSG_MULT)
        = (7 * HT_INST) * ((2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL) * HMSG_MULT) := by ring
      _ = 8 * (HMSG_MULT * ((2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL) * (HT_INST - HT_INST / 8))) := by
          rw [h78]; ring
      _ ≤ 8 * (HMSG_MULT * ((2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL) *
            (Finset.univ.filter (goodPos D skSeed glo gw)).card)) := by gcongr
  have hbadNat : 8 * nBad + 7 * (2 ^ 82 * HMSG_PASS_174) ≤ 8 * 2 ^ 256 := by
    have hmul : 8 * nBad + 8 * nGood = 8 * 2 ^ 256 := by
      rw [← Nat.mul_add, hcomp]
    exact (Nat.add_le_add_left hlbNat _).trans (le_of_eq hmul)
  rw [show (nBad : ENNReal) / 2 ^ 256 = ENNReal.ofReal ((nBad : ℝ) / 2 ^ 256) by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]]
  apply ENNReal.ofReal_le_ofReal
  have hR : 8 * (nBad : ℝ) + 7 * ((2 : ℝ) ^ 82 * (HMSG_PASS_174 : ℝ)) ≤ 8 * (2 : ℝ) ^ 256 := by
    exact_mod_cast hbadNat
  have h256 : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 82 * (HMSG_DEN_174 : ℝ) := by
    unfold HMSG_DEN_174; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  rw [div_le_iff₀ (by positivity)]
  rw [sub_mul, one_mul, h256]
  have hden0 : (HMSG_DEN_174 : ℝ) ≠ 0 := by unfold HMSG_DEN_174; positivity
  have hsimp : (7 : ℝ) / 8 * ((HMSG_PASS_174 : ℝ) / (HMSG_DEN_174 : ℝ)) * ((2 : ℝ) ^ 82 * (HMSG_DEN_174 : ℝ)) =
      (7 : ℝ) / 8 * ((2 : ℝ) ^ 82 * (HMSG_PASS_174 : ℝ)) := by field_simp
  rw [hsimp]
  rw [h256] at hR
  set X : ℝ := (2 : ℝ) ^ 82 * (HMSG_PASS_174 : ℝ)
  set Y : ℝ := (2 : ℝ) ^ 82 * (HMSG_DEN_174 : ℝ)
  have h8 : 8 * (nBad : ℝ) ≤ 8 * (Y - (7 : ℝ) / 8 * X) := by
    rw [mul_sub, show (8 : ℝ) * ((7 : ℝ) / 8 * X) = 7 * X by ring]
    exact le_sub_iff_add_le.mpr hR
  exact le_of_mul_le_mul_left h8 (by norm_num)

open Classical in
theorem rr_le (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (gw : Dw D → BitVec 256) (hE : ¬ ConcBad32 D hht skSeed glo gw)
    (b : Nat × Nat) (hb : b ∈ Blocks) :
    (Fintype.card {u : BitVec 256 // DecPos (targetFnFix D skSeed glo) (hitPos D skSeed glo gw b) u} : ENNReal) /
        (Fintype.card {u : BitVec 256 // DecPos (targetFnFix D skSeed glo) (goodPos D skSeed glo gw) u} : ENNReal) ≤
      (if blockBad D hht skSeed glo gw b then (bw b : ENNReal) else 0) *
        ((HT_INST - HT_INST / 8 : Nat) : ENNReal)⁻¹ := by
  have hb' := mem_Blocks.mp hb
  rw [card_decode_pos (targetFnFix D skSeed glo) (targetFnFix_lt D skSeed glo),
    card_decode_pos (targetFnFix D skSeed glo) (targetFnFix_lt D skSeed glo), ← mul_assoc, ← mul_assoc]
  have hC0 : (HMSG_MULT : ENNReal) * (Fintype.card BgsChoice : ENNReal) ≠ 0 := by
    rw [card_bgsChoice]
    have hM : 0 < HMSG_MULT := by decide
    have hB : 0 < 2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL := by unfold BGS_N0 BGS_NM BGS_NL; positivity
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') (Nat.cast_ne_zero.mpr hB.ne')
  have hCt : (HMSG_MULT : ENNReal) * (Fintype.card BgsChoice : ENNReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  rw [ENNReal.mul_div_mul_left _ _ hC0 hCt, div_eq_mul_inv]
  apply mul_le_mul'
  · split_ifs with hbad
    · have hsub : Finset.univ.filter (hitPos D skSeed glo gw b) ⊆
          Finset.univ.filter (fun p : HTPos => posPref b.1 p = b.2) := by
        intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1
      unfold bw
      exact_mod_cast (Finset.card_le_card hsub).trans (card_posPref_le b.1 b.2 hb'.1)
    · have hempty : Finset.univ.filter (hitPos D skSeed glo gw b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ hhit
        apply hbad
        have hprefEq : posPref b.1 p = posPref b.1 (repPos b.1 b.2) :=
          hhit.1.trans (posPref_repPos hb'.1 hb'.2).symm
        have hrep : layerFails (hOf D glo (fun _ => 0) gw) skSeed b.1 (repPos b.1 b.2) :=
          (layerFails_congr_pref _ _ hb'.1 hprefEq).mp hhit.2
        exact (layerFails_iff_QB D hht skSeed glo (fun _ => 0) gw hb'.1 hb'.2).mp hrep
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  · apply ENNReal.inv_le_inv.mpr
    exact_mod_cast good_card_ge D hht skSeed glo gw hE

private def BadQ (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (S : Finset (Nat × Nat)) (q : Dw D) (u : BitVec 256) : Prop :=
  ∀ b ∈ S, q ∈ QB D hht skSeed glo b.1 b.2 →
    decodeHWotsTarget b.1 (carryFix D skSeed glo b.1 (repPos b.1 b.2)) u = none

open Classical in
theorem card_gw_allBad (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256)
    (β : List (Nat × Nat)) (hβ : ∀ b ∈ β, b ∈ Blocks) :
    (Fintype.card {gw : Dw D → BitVec 256 // ∀ b ∈ β, blockBad D hht skSeed glo gw b} : ENNReal) ≤
      (∏ b ∈ β.toFinset, qq b.1) * Fintype.card (Dw D → BitVec 256) := by
  have hS : ∀ b ∈ β.toFinset, b ∈ Blocks := fun b hb => hβ b (List.mem_toFinset.mp hb)
  have hsub : Fintype.card {gw : Dw D → BitVec 256 // ∀ b ∈ β, blockBad D hht skSeed glo gw b} ≤
      Fintype.card {gw : Dw D → BitVec 256 //
        ∀ q ∈ β.toFinset.biUnion (fun b => QB D hht skSeed glo b.1 b.2), BadQ D hht skSeed glo β.toFinset q (gw q)} := by
    apply Fintype.card_subtype_mono
    intro gw hgw q _ b hb hq
    exact hgw b (List.mem_toFinset.mp hb) q hq
  have hprod : ∏ q ∈ β.toFinset.biUnion (fun b => QB D hht skSeed glo b.1 b.2),
      (Fintype.card {u : BitVec 256 // BadQ D hht skSeed glo β.toFinset q u} : ENNReal) / 2 ^ 256 ≤
        ∏ b ∈ β.toFinset, qq b.1 := by
    rw [Finset.prod_biUnion (fun b hb b' hb' hne => QB_disj_all D hht skSeed glo (hS b hb) (hS b' hb') hne)]
    apply Finset.prod_le_prod'; intro b hb
    have hbB := mem_Blocks.mp (hS b hb)
    calc ∏ q ∈ QB D hht skSeed glo b.1 b.2,
          (Fintype.card {u : BitVec 256 // BadQ D hht skSeed glo β.toFinset q u} : ENNReal) / 2 ^ 256
        ≤ ∏ _q ∈ QB D hht skSeed glo b.1 b.2, failMass (decodeHWotsTarget b.1 0) := by
          apply Finset.prod_le_prod'; intro q hq
          rw [← failMass_decodeHWotsTarget_eq_zero b.1 _ (carryFix_lt D skSeed glo b.1 _), failMass_eq_card_subtype]
          apply ENNReal.div_le_div_right
          exact_mod_cast Fintype.card_subtype_mono _ _ (fun u (hu : BadQ D hht skSeed glo β.toFinset q u) => hu b hb hq)
      _ = failMass (decodeHWotsTarget b.1 0) ^ htMaxCtr b.1 := by rw [Finset.prod_const, QB_card D hht skSeed glo hbB.1 hbB.2]
      _ ≤ qq b.1 := fm_pow_le_qq hbB.1
  calc (Fintype.card {gw : Dw D → BitVec 256 // ∀ b ∈ β, blockBad D hht skSeed glo gw b} : ENNReal)
      ≤ Fintype.card {gw : Dw D → BitVec 256 //
          ∀ q ∈ β.toFinset.biUnion (fun b => QB D hht skSeed glo b.1 b.2), BadQ D hht skSeed glo β.toFinset q (gw q)} := by
        exact_mod_cast hsub
    _ = (∏ q ∈ β.toFinset.biUnion (fun b => QB D hht skSeed glo b.1 b.2),
          (Fintype.card {u : BitVec 256 // BadQ D hht skSeed glo β.toFinset q u} : ENNReal) / 2 ^ 256) *
          Fintype.card (Dw D → BitVec 256) := card_fun_forall_dep _ (BadQ D hht skSeed glo β.toFinset)
    _ ≤ (∏ b ∈ β.toFinset, qq b.1) * Fintype.card (Dw D → BitVec 256) := by gcongr

/-! ### 4. Trial Lists, `CapEv`, and `cap_link` -/

noncomputable def Smsg (hfts : Q_fts ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256) (msg : Message) :
    Finset (Dm D) :=
  (Finset.range M_FTS).attach.image fun c =>
    ⟨wireHMsg (rAt (rFix D sk glo msg) c.1) msg, memDm_fts D hfts sk glo msg (Finset.mem_range.mp c.2)⟩

private theorem rAt_inj' {r0 : RVal} {a b : Nat} (ha : a < 2 ^ R_BITS) (hb : b < 2 ^ R_BITS)
    (heq : rAt r0 a = rAt r0 b) : a = b := by
  unfold rAt at heq
  have h := congrArg (fun x => x - r0) heq
  simp only [add_sub_cancel_left] at h
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat
  exact hnat

theorem Smsg_card (hfts : Q_fts ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256) (msg : Message) :
    (Smsg D hfts sk glo msg).card = M_FTS := by
  unfold Smsg
  rw [Finset.card_image_of_injective _ ?_]
  · simp
  · rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq
    have hq := congrArg Subtype.val heq; dsimp only at hq
    exact Subtype.ext (rAt_inj' (lt_trans (Finset.mem_range.mp hc1) (by decide))
      (lt_trans (Finset.mem_range.mp hc2) (by decide)) (wireHMsg_inj hq).1)

noncomputable def qsm (hfts : Q_fts ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256) (msg : Message) :
    List (Dm D) :=
  (List.range' 0 M_FTS).pmap
    (fun c hc => (⟨wireHMsg (rAt (rFix D sk glo msg) c) msg, memDm_fts D hfts sk glo msg hc⟩ : Dm D))
    (fun c hc => by have := List.mem_range'_1.mp hc; omega)

theorem qsm_nodup (hfts : Q_fts ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256) (msg : Message) :
    (qsm D hfts sk glo msg).Nodup := by
  unfold qsm
  refine List.Nodup.pmap ?_ List.nodup_range'
  intro a ha b hb hab
  have hq := congrArg Subtype.val hab; dsimp only at hq
  exact rAt_inj' (lt_trans ha (by decide)) (lt_trans hb (by decide)) (wireHMsg_inj hq).1

private theorem pmap_eq_map_of {α β : Type} {p : α → Prop} (f : ∀ a, p a → β) (g : α → β)
    (hfg : ∀ a h, f a h = g a) : ∀ (l : List α) (H : ∀ a ∈ l, p a), l.pmap f H = l.map g
  | [], _ => rfl
  | a :: l, H => by simp only [List.pmap, List.map]; rw [hfg, pmap_eq_map_of f g hfg l]

theorem qsm_map (hfts : Q_fts ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256)
    (gm : Dm D → BitVec 256) (gw : Dw D → BitVec 256) (msg : Message) :
    (qsm D hfts sk glo msg).map gm =
      (List.range' 0 M_FTS).map (fun c => hOf D glo gm gw (wireHMsg (rAt (rFix D sk glo msg) c) msg)) := by
  unfold qsm
  rw [List.map_pmap]
  exact pmap_eq_map_of (p := fun c => c < M_FTS) _
    (fun c => hOf D glo gm gw (wireHMsg (rAt (rFix D sk glo msg) c) msg))
    (fun c hc => (hOf_m D glo gm gw _ (memDm_fts D hfts sk glo msg hc)).symm) _ _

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

theorem memoSoundFull_empty (h : Hash) (skSeed : BitVec 128) : MemoSoundFull h skSeed [] [] :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- **SIGN-CAP link.** A failed capped trial loop either meets no good answer in its range, or hits a valid
    pattern of `REJ_CAP + 1 - k` blocks, in order, before its first good answer. -/
theorem cap_link (sk : SecretKey) (glo : Dlo D → BitVec 256) (gm : Dm D → BitVec 256)
    (gw : Dw D → BitVec 256) (msg : Message) :
    ∀ fuel i k badL3 badL2, MemoSoundFull (hOf D glo gm gw) (skSeedOf sk) badL3 badL2 → k ≤ REJ_CAP →
      evalWithAnswerFn (hOf D glo gm gw)
        (signTryLoopMemo (skSeedOf sk) msg (l3Fix D (skSeedOf sk) glo) (rFix D sk glo msg) fuel i k badL3 badL2) = none →
      (∀ c, i ≤ c → c < i + fuel →
        ¬ DecPos (targetFnFix D (skSeedOf sk) glo) (goodPos D (skSeedOf sk) glo gw)
          (hOf D glo gm gw (wireHMsg (rAt (rFix D sk glo msg) c) msg))) ∨
      ∃ β ∈ Pats (memoOf badL3 badL2) (REJ_CAP + 1 - k),
        EB (DecPos (targetFnFix D (skSeedOf sk) glo) (goodPos D (skSeedOf sk) glo gw))
          (β.map (fun b => DecPos (targetFnFix D (skSeedOf sk) glo) (hitPos D (skSeedOf sk) glo gw b)))
          ((List.range' i fuel).map (fun c => hOf D glo gm gw (wireHMsg (rAt (rFix D sk glo msg) c) msg))) := by
  intro fuel
  induction fuel with
  | zero => intro i k _ _ _ _ _; left; intro c h1 h2; omega
  | succ fuel ih =>
    intro i k badL3 badL2 hm hk hnone
    set h := hOf D glo gm gw
    set skSeed := skSeedOf sk
    set tf := targetFnFix D skSeed glo
    have notGood : ∀ gd, decodeHMsgTarget tf (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) = some gd →
        (∃ l, l < D_LAYERS ∧ layerFails h skSeed l gd.htPos) →
        ¬ DecPos tf (goodPos D skSeed glo gw) (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) := by
      rintro gd hd ⟨l, hl, hf⟩ ⟨gd', hd', hgood⟩
      rw [hd] at hd'; cases hd'
      exact hgood l hl ((layerFails_hOf_m D glo gm (fun _ => 0) gw skSeed l gd.htPos).mp hf)
    have extL : ¬ DecPos tf (goodPos D skSeed glo gw) (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) →
        (∀ c, i + 1 ≤ c → c < i + 1 + fuel →
          ¬ DecPos tf (goodPos D skSeed glo gw) (h (wireHMsg (rAt (rFix D sk glo msg) c) msg))) →
        (∀ c, i ≤ c → c < i + (fuel + 1) →
          ¬ DecPos tf (goodPos D skSeed glo gw) (h (wireHMsg (rAt (rFix D sk glo msg) c) msg))) := by
      intro hnu hall c hc1 hc2; by_cases hci : c = i
      · rw [hci]; exact hnu
      · exact hall c (by omega) (by omega)
    have extR : ∀ β : List (Nat × Nat),
        ¬ DecPos tf (goodPos D skSeed glo gw) (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) →
        EB (DecPos tf (goodPos D skSeed glo gw))
          (β.map (fun b => DecPos tf (hitPos D skSeed glo gw b)))
          ((List.range' (i + 1) fuel).map (fun c => h (wireHMsg (rAt (rFix D sk glo msg) c) msg))) →
        EB (DecPos tf (goodPos D skSeed glo gw))
          (β.map (fun b => DecPos tf (hitPos D skSeed glo gw b)))
          (h (wireHMsg (rAt (rFix D sk glo msg) i) msg) ::
            (List.range' (i + 1) fuel).map (fun c => h (wireHMsg (rAt (rFix D sk glo msg) c) msg))) := by
      intro β hnu hE; cases β with | nil => trivial | cons b β => exact Or.inr ⟨hnu, hE⟩
    rw [List.range'_succ, List.map_cons]
    unfold signTryLoopMemo at hnone
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hnone
    cases hd : decodeHMsgTarget tf (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) with
    | none =>
      have hd' : decodeHMsgTarget (fun lf3 => (authTopStrip ((l3Fix D skSeed glo).topSib lf3)).2)
          (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) = none := hd
      rw [hd'] at hnone
      have hnu : ¬ DecPos tf (goodPos D skSeed glo gw) (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) := by
        rintro ⟨gd', hd0, _⟩; rw [hd] at hd0; cases hd0
      rcases ih (i + 1) k badL3 badL2 hm hk hnone with hall | ⟨β, hβ, hE⟩
      · exact Or.inl (extL hnu hall)
      · exact Or.inr ⟨β, hβ, extR β hnu hE⟩
    | some gd =>
      have hd' : decodeHMsgTarget (fun lf3 => (authTopStrip ((l3Fix D skSeed glo).topSib lf3)).2)
          (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) = some gd := hd
      rw [hd'] at hnone; dsimp only at hnone
      by_cases hs : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
      · rw [if_pos hs] at hnone
        have hfail : ∃ l, l < D_LAYERS ∧ layerFails h skSeed l gd.htPos := by
          simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hs
          rcases hs with h3 | h2
          · exact ⟨3, by decide, (layerFails_3_iff h skSeed gd.htPos).mpr (hm.1 _ h3).2⟩
          · exact ⟨2, by decide, (layerFails_2_iff h skSeed gd.htPos).mpr (hm.2 _ h2).2.2⟩
        have hnu := notGood gd hd hfail
        rcases ih (i + 1) k badL3 badL2 hm hk hnone with hall | ⟨β, hβ, hE⟩
        · exact Or.inl (extL hnu hall)
        · exact Or.inr ⟨β, hβ, extR β hnu hE⟩
      · rw [if_neg hs, evalWithAnswerFn_bind] at hnone
        have hl3Eq : l3Fix D skSeed glo = canonL3Heap h skSeed := (canonL3Heap_hOf D skSeed glo gm gw).symm
        rw [hl3Eq] at hnone
        cases ha : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) (rAt (rFix D sk glo msg) i) gd) with
        | inr sig => rw [ha] at hnone; simp at hnone
        | inl fl =>
          rw [ha] at hnone; dsimp only at hnone
          obtain ⟨hfl, hf⟩ := eval_signAttemptM_inl_spec h skSeed (rAt (rFix D sk glo msg) i) gd fl ha
          have hnu := notGood gd hd ⟨fl, hfl, hf⟩
          have hhit : DecPos tf (hitPos D skSeed glo gw (fl, posPref fl gd.htPos))
              (h (wireHMsg (rAt (rFix D sk glo msg) i) msg)) :=
            ⟨gd, hd, rfl, (layerFails_hOf_m D glo gm (fun _ => 0) gw skSeed fl gd.htPos).mp hf⟩
          have hB : (fl, posPref fl gd.htPos) ∈ Blocks := mem_Blocks.mpr ⟨hfl, posPref_lt hfl gd.htPos⟩
          have hok : okB (memoOf badL3 badL2) (fl, posPref fl gd.htPos) := by
            simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, not_or] at hs
            constructor
            · intro h2; subst h2; unfold memoOf
              simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
              intro p hp hpeq
              have hpR := hm.2 p hp
              have hg2 : gd.lf2.val < 512 := gd.lf2.isLt
              have hg3 : gd.lf3.val < 416 := gd.lf3.isLt
              simp only [GoodDigest.htPos, posPref] at hpeq
              have heq : p = (gd.lf3.val, gd.lf2.val) := Prod.ext (by omega) (by omega)
              exact hs.2 (heq ▸ hp)
            · intro h3; subst h3; unfold memoOf
              simp only [List.mem_toFinset, GoodDigest.htPos, posPref]
              exact hs.1
          by_cases hcap : k + 1 > REJ_CAP
          · rw [if_pos hcap] at hnone
            right
            refine ⟨[(fl, posPref fl gd.htPos)], ?_, Or.inl ⟨hhit, trivial⟩⟩
            rw [show REJ_CAP + 1 - k = 0 + 1 by omega, mem_Pats_cons]
            exact ⟨hB, hok, by rw [Pats]; exact Finset.mem_singleton_self _⟩
          · rw [if_neg hcap, ← hl3Eq] at hnone
            have hm' : MemoSoundFull h skSeed
                (if fl = 3 then gd.lf3.val :: badL3 else badL3)
                (if fl = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2) := by
              constructor
              · intro lf3 hmem; split_ifs at hmem with h3
                · rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact ⟨gd.lf3.isLt, (layerFails_3_iff h skSeed gd.htPos).mp (h3 ▸ hf)⟩
                  · exact hm.1 _ hmem'
                · exact hm.1 _ hmem
              · intro p hmem; split_ifs at hmem with h2
                · rcases List.mem_cons.mp hmem with rfl | hmem'
                  · exact ⟨gd.lf3.isLt, gd.lf2.isLt, (layerFails_2_iff h skSeed gd.htPos).mp (h2 ▸ hf)⟩
                  · exact hm.2 _ hmem'
                · exact hm.2 _ hmem
            rcases ih (i + 1) (k + 1) _ _ hm' (by omega) hnone with hall | ⟨β, hβ, hE'⟩
            · exact Or.inl (extL hnu hall)
            · right
              refine ⟨(fl, posPref fl gd.htPos) :: β, ?_, Or.inl ⟨hhit, hE'⟩⟩
              rw [show REJ_CAP + 1 - k = (REJ_CAP + 1 - (k + 1)) + 1 by omega, mem_Pats_cons, ← memoB_memoOf]
              exact ⟨hB, hok, hβ⟩

/-- Executing the common signing preamble under a fixed hash function.
The canonical heap at an exhausted address is only an analysis convention:
the program takes the none branch without calling the supplied loop. -/
theorem eval_signing_preamble (h : Hash) (sk : SecretKey) (msg : Message)
    (loop : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    evalWithAnswerFn h (signingOutput <$> withSigningHeap sk msg loop) =
      if evalWithAnswerFn h (padOK (skSeedOf sk)) then
        evalWithAnswerFn h (loop (canonL3Heap h (skSeedOf sk)) (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))))
      else none := by
  rw [eval_signingPreamble_search, eval_padOK]
  unfold canonL3Heap
  cases l3SearchResult h (skSeedOf sk) with
  | exhausted => rfl
  | found w =>
    rw [canonOfSearch, frozenL3Heap, ordinaryHeapEval_eq]
    rfl

theorem signIdeal_loop_none (h : Hash) (sk : SecretKey) (msg : Message)
    (hp : evalWithAnswerFn h (padOK (skSeedOf sk)) = true)
    (hn : evalWithAnswerFn h (signIdeal sk msg) = none) :
    evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk) msg (canonL3Heap h (skSeedOf sk))
      (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) M_FTS 0 0 [] []) = none := by
  simpa only [signIdeal, signIdealWithFuel, eval_signing_preamble, hp, ↓reduceIte] using hn

/-! ### 5. Unified Fiber Bounds (`fiber_conc_bound`, `fiber_cap_bound`, `fiber_comp_bound`) -/

open Classical in
theorem fiber_conc_gw_bound (hht : Q_ht ⊆ D) (skSeed : BitVec 128) (glo : Dlo D → BitVec 256) :
    ((Finset.univ.filter fun gw : Dw D → BitVec 256 => ConcBad32 D hht skSeed glo gw).card : ENNReal) ≤
      (D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 299) * Fintype.card (Dw D → BitVec 256)) := by
  set Bw := Fintype.card (Dw D → BitVec 256)
  have hlayer : ∀ l, l < D_LAYERS →
      ((Finset.univ.filter fun gw : Dw D → BitVec 256 => nL l / 32 ≤ (badSet D hht skSeed glo gw l).card).card : ENNReal) ≤
        ENNReal.ofReal ((1 / 2) ^ 299) * Bw := by
    intro l hl
    have h := ratio_count_ge_dep (α := Dw D) (nL l) (nL l / 32) (htMaxCtr l) (QB D hht skSeed glo l)
      (fun x hx => QB_card D hht skSeed glo hl hx) (QB_disj D hht skSeed glo hl)
      (fun x => decodeHWotsTarget l (carryFix D skSeed glo l (repPos l x)))
      (failMass (decodeHWotsTarget l 0))
      (fun x _ => le_of_eq (failMass_decodeHWotsTarget_eq_zero l _ (carryFix_lt D skSeed glo l _)))
      (fun gw => badSet D hht skSeed glo gw l)
      (fun gw x => by simp only [badSet, Finset.mem_filter, Finset.mem_range])
    exact le_trans h (mul_le_mul' (conc_tail32 hl) le_rfl)
  have hU : (Finset.univ.filter fun gw : Dw D → BitVec 256 => ConcBad32 D hht skSeed glo gw) ⊆
      (Finset.range D_LAYERS).biUnion (fun l => Finset.univ.filter
        fun gw : Dw D → BitVec 256 => nL l / 32 ≤ (badSet D hht skSeed glo gw l).card) := by
    intro gw hg
    obtain ⟨l, hl, hc⟩ := (Finset.mem_filter.mp hg).2
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  calc ((Finset.univ.filter fun gw : Dw D → BitVec 256 => ConcBad32 D hht skSeed glo gw).card : ENNReal)
      ≤ (((Finset.range D_LAYERS).biUnion (fun l => Finset.univ.filter
          fun gw : Dw D → BitVec 256 => nL l / 32 ≤ (badSet D hht skSeed glo gw l).card)).card : ENNReal) := by
        exact_mod_cast Finset.card_le_card hU
    _ ≤ ∑ l ∈ Finset.range D_LAYERS, ((Finset.univ.filter
          fun gw : Dw D → BitVec 256 => nL l / 32 ≤ (badSet D hht skSeed glo gw l).card).card : ENNReal) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ Finset.range D_LAYERS, ENNReal.ofReal ((1 / 2) ^ 299) * Bw :=
        Finset.sum_le_sum fun l hl => hlayer l (Finset.mem_range.mp hl)
    _ = (D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 299) * Bw) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

open Classical in
theorem fiber_cap_msg_bound (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) (sk : SecretKey)
    (glo : Dlo D → BitVec 256) (msg : Message) :
    ((Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
        ¬ ConcBad32 D hht (skSeedOf sk) glo p.2 ∧ CapEv D hfts sk glo msg p.1 p.2).card : ENNReal) ≤
      ((HT_INST - HT_INST / 8 : Nat) : ENNReal)⁻¹ ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) *
        ((Fintype.card (Dm D → BitVec 256) : ENNReal) * (Fintype.card (Dw D → BitVec 256) : ENNReal)) := by
  set A := Fintype.card (Dm D → BitVec 256)
  set Bw := Fintype.card (Dw D → BitVec 256)
  set G0inv : ENNReal := ((HT_INST - HT_INST / 8 : Nat) : ENNReal)⁻¹
  set skSeed := skSeedOf sk
  set tf := targetFnFix D skSeed glo
  rw [card_filter_prod, Nat.cast_sum]
  have hper : ∀ gw : Dw D → BitVec 256, ((Finset.univ.filter fun gm : Dm D → BitVec 256 =>
      ¬ ConcBad32 D hht skSeed glo (gm, gw).2 ∧ CapEv D hfts sk glo msg (gm, gw).1 (gm, gw).2).card : ENNReal) ≤
      ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1),
        (if ∀ b ∈ β, blockBad D hht skSeed glo gw b then (β.map (fun b => (bw b : ENNReal))).prod else 0) *
          (G0inv ^ (REJ_CAP + 1) * A) := by
    intro gw
    by_cases hC : ConcBad32 D hht skSeed glo gw
    · have : (Finset.univ.filter fun gm : Dm D → BitVec 256 =>
          ¬ ConcBad32 D hht skSeed glo (gm, gw).2 ∧ CapEv D hfts sk glo msg (gm, gw).1 (gm, gw).2) = ∅ := by
        ext gm; simp [hC]
      rw [this, Finset.card_empty, Nat.cast_zero]; exact bot_le
    · have hsubβ : (Finset.univ.filter fun gm : Dm D → BitVec 256 =>
          ¬ ConcBad32 D hht skSeed glo (gm, gw).2 ∧ CapEv D hfts sk glo msg (gm, gw).1 (gm, gw).2) ⊆
          (Pats MemoPR.empty (REJ_CAP + 1)).biUnion (fun β => Finset.univ.filter fun gm : Dm D → BitVec 256 =>
            EB (DecPos tf (goodPos D skSeed glo gw)) (β.map (fun b => DecPos tf (hitPos D skSeed glo gw b)))
              ((qsm D hfts sk glo msg).map gm)) := by
        intro gm hgm
        obtain ⟨β, hβ, hE⟩ := (Finset.mem_filter.mp hgm).2.2
        exact Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
      refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card hsubβ).trans Finset.card_biUnion_le)) ?_
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun β hβ => ?_
      obtain ⟨hlen, hβB⟩ := Pats_props _ _ β hβ
      rw [← Fintype.card_subtype]
      have hEB := card_EB_le (α := Dm D) (DecPos tf (goodPos D skSeed glo gw))
        (card_good_ne_zero D hht skSeed glo gw hC)
        (qsm D hfts sk glo msg) (qsm_nodup D hfts sk glo msg)
        (β.map (fun b => DecPos tf (hitPos D skSeed glo gw b)))
        (fun A' hA' u hu hg => by
          obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hA'
          obtain ⟨gd, hd, _, hf⟩ := hu
          obtain ⟨gd', hd', hgood⟩ := hg
          rw [hd] at hd'; cases hd'
          exact hgood b.1 (mem_Blocks.mp (hβB b hbm)).1 hf)
      rw [List.map_map] at hEB
      refine hEB.trans ?_
      have hprod := prod_ite_le' (blockBad D hht skSeed glo gw) (fun b => (bw b : ENNReal))
        ((fun A' => (Fintype.card {u : BitVec 256 // A' u} : ENNReal) /
          (Fintype.card {u : BitVec 256 // DecPos tf (goodPos D skSeed glo gw) u} : ENNReal)) ∘
            (fun b => DecPos tf (hitPos D skSeed glo gw b))) G0inv β (REJ_CAP + 1) hlen
        (fun b hb => rr_le D hht skSeed glo gw hC b (hβB b hb))
      calc _ ≤ ((if ∀ b ∈ β, blockBad D hht skSeed glo gw b then (β.map (fun b => (bw b : ENNReal))).prod else 0) *
            G0inv ^ (REJ_CAP + 1)) * A := mul_le_mul' hprod le_rfl
        _ = _ := by ring
  calc ∑ gw : Dw D → BitVec 256, ((Finset.univ.filter fun gm : Dm D → BitVec 256 =>
        ¬ ConcBad32 D hht skSeed glo (gm, gw).2 ∧ CapEv D hfts sk glo msg (gm, gw).1 (gm, gw).2).card : ENNReal)
      ≤ ∑ gw : Dw D → BitVec 256, ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1),
        (if ∀ b ∈ β, blockBad D hht skSeed glo gw b then (β.map (fun b => (bw b : ENNReal))).prod else 0) *
          (G0inv ^ (REJ_CAP + 1) * A) := Finset.sum_le_sum fun gw _ => hper gw
    _ = ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1), (β.map (fun b => (bw b : ENNReal))).prod *
          (G0inv ^ (REJ_CAP + 1) * A) *
            (Fintype.card {gw : Dw D → BitVec 256 // ∀ b ∈ β, blockBad D hht skSeed glo gw b} : ENNReal) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp_rw [ite_mul, zero_mul]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
        ring
    _ ≤ ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1), (β.map (fun b => (bw b : ENNReal))).prod *
          (G0inv ^ (REJ_CAP + 1) * A) * ((∏ b ∈ β.toFinset, qq b.1) * Bw) :=
        Finset.sum_le_sum fun β hβ => mul_le_mul' le_rfl (card_gw_allBad D hht skSeed glo β (Pats_props _ _ β hβ).2)
    _ = G0inv ^ (REJ_CAP + 1) * (A * Bw) * ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1),
          (β.map (fun b => (bw b : ENNReal))).prod * qpow ∅ β := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
        rw [qpow_eq β ∅, Finset.sdiff_empty]; ring
    _ ≤ G0inv ^ (REJ_CAP + 1) * (A * Bw) * (Ncap (REJ_CAP + 1) 0 : ENNReal) := by
        gcongr
        exact patsum_le (REJ_CAP + 1) MemoPR.empty ∅ 0 (by simp) (by simp) (by simp) (by simp [WD, REJ_CAP])
    _ = G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) * (A * Bw) := by ring

open Classical in
/-- **Reusable `CapReduce` fiber bound (`≤ 2^-145`)**: for any domain `D ⊇ Q_fts ∪ Q_ht` and fixed `glo`,
    the fraction of `(gm, gw)` where `ConcBad32` or `∃ msg, CapEv` holds is `≤ 2^-145`. -/
theorem fiber_cap_bound (hfts : Q_fts ⊆ D) (hht : Q_ht ⊆ D) (sk : SecretKey) (glo : Dlo D → BitVec 256) :
    (Fintype.card {p : (Dm D → BitVec 256) × (Dw D → BitVec 256) //
        ConcBad32 D hht (skSeedOf sk) glo p.2 ∨ ∃ msg : Message, CapEv D hfts sk glo msg p.1 p.2} : ENNReal) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) *
        ((Fintype.card (Dm D → BitVec 256) : ENNReal) * (Fintype.card (Dw D → BitVec 256) : ENNReal)) := by
  set A := Fintype.card (Dm D → BitVec 256)
  set Bw := Fintype.card (Dw D → BitVec 256)
  set G0inv : ENNReal := ((HT_INST - HT_INST / 8 : Nat) : ENNReal)⁻¹
  let CP : Message → Finset ((Dm D → BitVec 256) × (Dw D → BitVec 256)) := fun msg =>
    Finset.univ.filter fun p => ¬ ConcBad32 D hht (skSeedOf sk) glo p.2 ∧ CapEv D hfts sk glo msg p.1 p.2
  have hsub : (Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
      ConcBad32 D hht (skSeedOf sk) glo p.2 ∨ ∃ msg : Message, CapEv D hfts sk glo msg p.1 p.2) ⊆
      (Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) => ConcBad32 D hht (skSeedOf sk) glo p.2) ∪
      (Finset.univ : Finset Message).biUnion CP := by
    intro p hp; rw [Finset.mem_filter] at hp
    by_cases hc : ConcBad32 D hht (skSeedOf sk) glo p.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    · rcases hp.2 with h1 | ⟨msg, h2⟩
      · exact absurd h1 hc
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨msg, Finset.mem_univ _, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, h2⟩
  have hconc : ((Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
      ConcBad32 D hht (skSeedOf sk) glo p.2).card : ENNReal) ≤
      A * ((D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 299) * Bw)) := by
    rw [card_filter_prod]
    have hterm : ∀ gw : Dw D → BitVec 256,
        (Finset.univ.filter fun gm : Dm D → BitVec 256 => ConcBad32 D hht (skSeedOf sk) glo (gm, gw).2).card =
          if ConcBad32 D hht (skSeedOf sk) glo gw then A else 0 := by
      intro gw; by_cases h : ConcBad32 D hht (skSeedOf sk) glo gw <;> simp [h, A]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, Nat.cast_mul, mul_comm]
    exact mul_le_mul' le_rfl (fiber_conc_gw_bound D hht (skSeedOf sk) glo)
  have hcardMsg : ((Finset.univ : Finset Message).card : ENNReal) = 2 ^ 256 := by
    rw [Finset.card_univ, card_bitVec_any]; norm_num
  rw [Fintype.card_subtype]
  calc ((Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
        ConcBad32 D hht (skSeedOf sk) glo p.2 ∨ ∃ msg : Message, CapEv D hfts sk glo msg p.1 p.2).card : ENNReal)
      ≤ ((Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
          ConcBad32 D hht (skSeedOf sk) glo p.2).card : ENNReal) + ∑ msg : Message, ((CP msg).card : ENNReal) := by
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset Message)) (t := CP)
        have h3 := h1.trans (Nat.add_le_add_left h2 _)
        calc _ ≤ ((((Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
              ConcBad32 D hht (skSeedOf sk) glo p.2).card + ∑ msg : Message, (CP msg).card : Nat)) : ENNReal) := by
              exact_mod_cast h3
          _ = _ := by simp only [Nat.cast_add, Nat.cast_sum]
    _ ≤ A * ((D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 299) * Bw)) +
        ∑ _msg : Message, (G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) * (A * Bw)) :=
        add_le_add hconc (Finset.sum_le_sum fun msg _ => fiber_cap_msg_bound D hfts hht sk glo msg)
    _ = ((D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 299) +
          (2 : ENNReal) ^ 256 * (G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal))) * (A * Bw) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardMsg]; ring
    _ ≤ ((D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 299) + ENNReal.ofReal ((1 / 2) ^ 146)) * (A * Bw) := by
        gcongr; exact cap_tail32
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) * (A * Bw) := mul_le_mul' total_cap_tail le_rfl

end EagerDomain

/-! ### 6. Completeness Theorem (`completeness_core`) -/

/-- Check message failures on pad-good structures. On an exhausted structure
the masked experiment returns true, and its failure mass is zero. -/
noncomputable irreducible_def afterPad (sub : Submission) (sk : SecretKey) : OracleComp HashSpec Bool :=
  padOK (skSeedOf sk) >>= fun ok => if ok then sub.everyMessageSucceeds sk else pure true

/-- Kernel-opaque (as `afterPad`): no defeq check may unfold the footprint of the structural build. -/
noncomputable irreducible_def Dc (layout : Layout) (image : Program → Riscv.Image) (sk : SecretKey) :
    Finset Query :=
  footprint (afterPad (m167Sub layout image) sk) ∪ Q_fts ∪ Q_ht

theorem Q_fts_subset_Dc (layout : Layout) (image : Program → Riscv.Image) (sk : SecretKey) :
    Q_fts ⊆ Dc layout image sk := by
  rw [Dc_def]; exact Finset.subset_union_right.trans Finset.subset_union_left

theorem Q_ht_subset_Dc (layout : Layout) (image : Program → Riscv.Image) (sk : SecretKey) :
    Q_ht ⊆ Dc layout image sk := by
  rw [Dc_def]; exact Finset.subset_union_right

theorem footprint_afterPad_subset_Dc (layout : Layout) (image : Program → Riscv.Image) (sk : SecretKey) :
    footprint (afterPad (m167Sub layout image) sk) ⊆ Dc layout image sk := by
  rw [Dc_def]; exact Finset.subset_union_left.trans Finset.subset_union_left

theorem fail_cases {layout : Layout} {image : Program → Riscv.Image} (href : OutputRefines layout image)
    (sk : SecretKey) (glo : Dlo (Dc layout image sk) → BitVec 256)
    (gm : Dm (Dc layout image sk) → BitVec 256) (gw : Dw (Dc layout image sk) → BitVec 256)
    (hf : evalWithAnswerFn (hOf (Dc layout image sk) glo gm gw) (afterPad (m167Sub layout image) sk) = false) :
    ∃ msg : Message,
      (∀ q ∈ Smsg (Dc layout image sk) (Q_fts_subset_Dc layout image sk) sk glo msg,
        BadM (Dc layout image sk) (skSeedOf sk) glo gw (gm q)) ∨
      CapEv (Dc layout image sk) (Q_fts_subset_Dc layout image sk) sk glo msg gm gw := by
  have hfts := Q_fts_subset_Dc layout image sk
  rw [afterPad_def, evalWithAnswerFn_bind] at hf
  have hp : evalWithAnswerFn (hOf (Dc layout image sk) glo gm gw) (padOK (skSeedOf sk)) = true := by
    by_contra hn; simp [hn, evalWithAnswerFn_pure] at hf
  simp only [hp, ↓reduceIte] at hf
  by_contra hcon; push Not at hcon
  have htrue := evalWithAnswerFn_everyMessageSucceeds_of_good href (hOf (Dc layout image sk) glo gm gw) sk (fun msg => by
    cases hsome : evalWithAnswerFn (hOf (Dc layout image sk) glo gm gw) (signIdeal sk msg) with
    | some sig => rfl
    | none =>
      exfalso
      have hloop := signIdeal_loop_none (hOf (Dc layout image sk) glo gm gw) sk msg hp hsome
      have hr : rOfAns (hOf (Dc layout image sk) glo gm gw (wirePrfMsg (skPrfOf sk) msg)) =
          rFix (Dc layout image sk) sk glo msg := by
        rw [hOf_tag_lt3 (Dc layout image sk) glo gm gw _ (by rw [queryTag_wirePrfMsg]; decide)]; rfl
      rw [hr, canonL3Heap_hOf (Dc layout image sk) (skSeedOf sk) glo gm gw] at hloop
      rcases cap_link (Dc layout image sk) sk glo gm gw msg M_FTS 0 0 [] []
          (memoSoundFull_empty _ _) (Nat.zero_le _) hloop with
        hall | ⟨β, hβ, hE⟩
      · obtain ⟨q, hq, hnb⟩ := (hcon msg).1
        apply hnb
        obtain ⟨⟨c, hc⟩, _, rfl⟩ := Finset.mem_image.mp hq
        have hc' : c < M_FTS := Finset.mem_range.mp hc
        unfold BadM
        rw [← hOf_m (Dc layout image sk) glo gm gw _ (memDm_fts (Dc layout image sk) hfts sk glo msg hc')]
        exact hall c (Nat.zero_le _) (by omega)
      · exact (hcon msg).2 (by
          unfold CapEv
          exact ⟨β, by simpa [memoOf, MemoPR.empty] using hβ,
            by rw [qsm_map (Dc layout image sk) hfts sk glo gm gw msg]; exact hE⟩))
  rw [htrue] at hf; cases hf

open Classical in
theorem fiber_comp_bound {layout : Layout} {image : Program → Riscv.Image} (href : OutputRefines layout image)
    (sk : SecretKey) (glo : Dlo (Dc layout image sk) → BitVec 256) :
    (Fintype.card {p : (Dm (Dc layout image sk) → BitVec 256) × (Dw (Dc layout image sk) → BitVec 256) //
        evalWithAnswerFn (hOf (Dc layout image sk) glo p.1 p.2) (afterPad (m167Sub layout image) sk) = false} : ENNReal) ≤
      ENNReal.ofReal ((1/2 : ℝ)^145) * ((Fintype.card (Dm (Dc layout image sk) → BitVec 256) : ENNReal) *
        (Fintype.card (Dw (Dc layout image sk) → BitVec 256) : ENNReal)) := by
  let D := Dc layout image sk
  have hfts : Q_fts ⊆ D := Q_fts_subset_Dc layout image sk
  have hht : Q_ht ⊆ D := Q_ht_subset_Dc layout image sk
  set A := Fintype.card (Dm D → BitVec 256)
  set Bw := Fintype.card (Dw D → BitVec 256)
  set G0inv : ENNReal := ((HT_INST - HT_INST / 8 : Nat) : ENNReal)⁻¹
  let NG : Message → Finset ((Dm D → BitVec 256) × (Dw D → BitVec 256)) := fun msg =>
    Finset.univ.filter fun p => ¬ ConcBad32 D hht (skSeedOf sk) glo p.2 ∧
      ∀ q ∈ Smsg D hfts sk glo msg, BadM D (skSeedOf sk) glo p.2 (p.1 q)
  let CP : Message → Finset ((Dm D → BitVec 256) × (Dw D → BitVec 256)) := fun msg =>
    Finset.univ.filter fun p => ¬ ConcBad32 D hht (skSeedOf sk) glo p.2 ∧ CapEv D hfts sk glo msg p.1 p.2
  have hsub : (Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
      evalWithAnswerFn (hOf D glo p.1 p.2) (afterPad (m167Sub layout image) sk) = false) ⊆
      (Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) => ConcBad32 D hht (skSeedOf sk) glo p.2) ∪
      (Finset.univ : Finset Message).biUnion (fun msg => NG msg ∪ CP msg) := by
    intro p hp; rw [Finset.mem_filter] at hp
    by_cases hc : ConcBad32 D hht (skSeedOf sk) glo p.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    · obtain ⟨msg, hmsg⟩ := fail_cases href sk glo p.1 p.2 hp.2
      apply Finset.mem_union_right; rw [Finset.mem_biUnion]; refine ⟨msg, Finset.mem_univ _, ?_⟩
      rcases hmsg with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, h2⟩)
  have hconc : ((Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
      ConcBad32 D hht (skSeedOf sk) glo p.2).card : ENNReal) ≤
      A * ((D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 299) * Bw)) := by
    rw [card_filter_prod]
    have hterm : ∀ gw : Dw D → BitVec 256,
        (Finset.univ.filter fun gm : Dm D → BitVec 256 => ConcBad32 D hht (skSeedOf sk) glo (gm, gw).2).card =
          if ConcBad32 D hht (skSeedOf sk) glo gw then A else 0 := by
      intro gw; by_cases h : ConcBad32 D hht (skSeedOf sk) glo gw <;> simp [h, A]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, Nat.cast_mul, mul_comm]
    exact mul_le_mul' le_rfl (fiber_conc_gw_bound D hht (skSeedOf sk) glo)
  have hmsgPart : ∀ msg : Message, ((NG msg).card : ENNReal) ≤
      Bw * (A * ENNReal.ofReal (1 - (7 : ℝ) / 8 * ((HMSG_PASS_174 : ℝ) / HMSG_DEN_174)) ^ M_FTS) := by
    intro msg
    show ((Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
      ¬ ConcBad32 D hht (skSeedOf sk) glo p.2 ∧
        ∀ q ∈ Smsg D hfts sk glo msg, BadM D (skSeedOf sk) glo p.2 (p.1 q)).card : ENNReal) ≤ _
    rw [card_filter_prod, Nat.cast_sum]
    calc ∑ gw : Dw D → BitVec 256, ((Finset.univ.filter fun gm : Dm D → BitVec 256 =>
          ¬ ConcBad32 D hht (skSeedOf sk) glo (gm, gw).2 ∧
            ∀ q ∈ Smsg D hfts sk glo msg, BadM D (skSeedOf sk) glo (gm, gw).2 ((gm, gw).1 q)).card : ENNReal)
        ≤ ∑ _gw : Dw D → BitVec 256,
            A * ENNReal.ofReal (1 - (7 : ℝ) / 8 * ((HMSG_PASS_174 : ℝ) / HMSG_DEN_174)) ^ M_FTS := by
          refine Finset.sum_le_sum fun gw _ => ?_
          by_cases hC : ConcBad32 D hht (skSeedOf sk) glo gw
          · have : (Finset.univ.filter fun gm : Dm D → BitVec 256 =>
                ¬ ConcBad32 D hht (skSeedOf sk) glo (gm, gw).2 ∧
                  ∀ q ∈ Smsg D hfts sk glo msg, BadM D (skSeedOf sk) glo (gm, gw).2 ((gm, gw).1 q)) = ∅ := by
              ext gm; simp [hC]
            rw [this, Finset.card_empty, Nat.cast_zero]; exact bot_le
          · have hfe : (Finset.univ.filter fun gm : Dm D → BitVec 256 =>
                ¬ ConcBad32 D hht (skSeedOf sk) glo (gm, gw).2 ∧
                  ∀ q ∈ Smsg D hfts sk glo msg, BadM D (skSeedOf sk) glo (gm, gw).2 ((gm, gw).1 q)) =
                Finset.univ.filter fun gm : Dm D → BitVec 256 =>
                  ∀ q ∈ Smsg D hfts sk glo msg, BadM D (skSeedOf sk) glo gw (gm q) := by
              ext gm; simp [hC]
            rw [hfe, ← Fintype.card_subtype]
            have hr := ratio_fun_forall (Smsg D hfts sk glo msg) (BadM D (skSeedOf sk) glo gw)
            rw [Smsg_card] at hr
            have hb := le_of_eq_of_le hr (pow_le_pow_left' (badM_fraction D hht (skSeedOf sk) glo gw hC) M_FTS)
            rw [ENNReal.div_le_iff (card_fun_ne_zero _) (card_fun_ne_top _)] at hb
            rw [mul_comm]; exact hb
      _ = Bw * (A * ENNReal.ofReal (1 - (7 : ℝ) / 8 * ((HMSG_PASS_174 : ℝ) / HMSG_DEN_174)) ^ M_FTS) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardMsg : ((Finset.univ : Finset Message).card : ENNReal) = 2 ^ 256 := by
    rw [Finset.card_univ, card_bitVec_any]; norm_num
  rw [Fintype.card_subtype]
  calc ((Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
        evalWithAnswerFn (hOf D glo p.1 p.2) (afterPad (m167Sub layout image) sk) = false).card : ENNReal)
      ≤ ((Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
          ConcBad32 D hht (skSeedOf sk) glo p.2).card : ENNReal) +
        ∑ msg : Message, (((NG msg).card : ENNReal) + ((CP msg).card : ENNReal)) := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le
          (Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) => ConcBad32 D hht (skSeedOf sk) glo p.2)
          ((Finset.univ : Finset Message).biUnion (fun msg => NG msg ∪ CP msg))
        have h3 := Finset.card_biUnion_le (s := (Finset.univ : Finset Message)) (t := fun msg => NG msg ∪ CP msg)
        have h4 : ∑ msg : Message, (NG msg ∪ CP msg).card ≤ ∑ msg : Message, ((NG msg).card + (CP msg).card) :=
          Finset.sum_le_sum fun msg _ => Finset.card_union_le _ _
        have h5 := h1.trans (h2.trans (Nat.add_le_add_left (h3.trans h4) _))
        calc _ ≤ ((((Finset.univ.filter fun p : (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
              ConcBad32 D hht (skSeedOf sk) glo p.2).card + ∑ msg : Message, ((NG msg).card + (CP msg).card) : Nat)) : ENNReal) := by
              exact_mod_cast h5
          _ = _ := by simp only [Nat.cast_add, Nat.cast_sum]
    _ ≤ A * ((D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 299) * Bw)) +
        ∑ _msg : Message, (Bw * (A * ENNReal.ofReal (1 - (7 : ℝ) / 8 * ((HMSG_PASS_174 : ℝ) / HMSG_DEN_174)) ^ M_FTS) +
          G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) * (A * Bw)) :=
        add_le_add hconc (Finset.sum_le_sum fun msg _ => add_le_add (hmsgPart msg) (fiber_cap_msg_bound D hfts hht sk glo msg))
    _ = ((D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 299) +
          (2 : ENNReal) ^ 256 * ENNReal.ofReal (1 - (7 : ℝ) / 8 * ((HMSG_PASS_174 : ℝ) / HMSG_DEN_174)) ^ M_FTS +
          (2 : ENNReal) ^ 256 * (G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal))) * (A * Bw) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardMsg]; ring
    _ ≤ ((D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 299) + ENNReal.ofReal ((1 / 2) ^ 150) +
          ENNReal.ofReal ((1 / 2) ^ 146)) * (A * Bw) := by
        gcongr
        · exact msg_tail32
        · exact cap_tail32
    _ ≤ ENNReal.ofReal ((1/2 : ℝ)^145) * (A * Bw) := mul_le_mul' loop_comp_tail le_rfl

/-- Uniform fixed-structure fibers bound the masked all-message experiment. -/
theorem afterPad_failure {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (sk : SecretKey) :
    Pr[= false | withRandomOracle (afterPad (m167Sub layout image) sk)] ≤ ENNReal.ofReal ((1/2 : ℝ)^145) := by
  classical
  let sub := m167Sub layout image
  let D := Dc layout image sk
  have hfoot : footprint (afterPad sub sk) ⊆ D := footprint_afterPad_subset_Dc layout image sk
  have heager := hashEager (afterPad sub sk) D hfoot ∅
  have hprobEq : Pr[= false | withRandomOracle (afterPad sub sk)] =
      ((Fintype.card {g : D → BitVec 256 //
          evalWithAnswerFn (extend D ∅ g) (afterPad sub sk) = false} : ENNReal) /
        (Fintype.card (D → BitVec 256) : ENNReal)) := by
    rw [probOutput_def, withRandomOracle, heager, ← probOutput_def,
      ← probEvent_eq_eq_probOutput, probEvent_bind_eq_tsum]
    have hstep : ∀ g : D → BitVec 256,
        Pr[fun b => b = false | (pure (evalWithAnswerFn (extend D ∅ g)
            (afterPad sub sk)) : ProbComp Bool)] =
          if evalWithAnswerFn (extend D ∅ g) (afterPad sub sk) = false then 1 else 0 := by
      intro g; by_cases hb : evalWithAnswerFn (extend D ∅ g) (afterPad sub sk) = false <;> simp [hb]
    simp_rw [hstep]
    let _ : SampleableType (D → BitVec 256) := tableSampler D
    have hprobUnif : ∀ g : D → BitVec 256,
        Pr[= g | tableDraw D] = (Fintype.card (D → BitVec 256) : ENNReal)⁻¹ := by
      intro g; unfold tableDraw; rw [probOutput_uniformSample]
    simp_rw [hprobUnif]
    rw [tsum_fintype, Finset.sum_congr rfl (fun g _ => by rw [mul_ite, mul_one, mul_zero]),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv, ← Fintype.card_subtype]
  rw [hprobEq]
  have hfiber : ∀ glo : Dlo D → BitVec 256,
      (Fintype.card {ghi : Dhi D → BitVec 256 //
          evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi)))
            (afterPad sub sk) = false} : ENNReal) /
        (Fintype.card (Dhi D → BitVec 256) : ENNReal) ≤ ENNReal.ofReal ((1/2 : ℝ)^145) := by
    intro glo
    have hc : Fintype.card {ghi : Dhi D → BitVec 256 //
          evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi)))
            (afterPad sub sk) = false} =
        Fintype.card {p : (Dm D → BitVec 256) × (Dw D → BitVec 256) //
          evalWithAnswerFn (hOf D glo p.1 p.2) (afterPad sub sk) = false} :=
      Fintype.card_congr ((splitH D).subtypeEquiv (fun ghi => by
        simp only [hOf, Prod.mk.eta, Equiv.symm_apply_apply]))
    have hden : Fintype.card (Dhi D → BitVec 256) =
        Fintype.card (Dm D → BitVec 256) * Fintype.card (Dw D → BitVec 256) := by
      rw [Fintype.card_congr (splitH D), Fintype.card_prod]
    rw [hc, hden, Nat.cast_mul]
    exact ENNReal.div_le_of_le_mul (fiber_comp_bound href sk glo)
  let eAll : {g : D → BitVec 256 //
      evalWithAnswerFn (extend D ∅ g) (afterPad sub sk) = false} ≃
      (glo : Dlo D → BitVec 256) × {ghi : Dhi D → BitVec 256 //
        evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi)))
          (afterPad sub sk) = false} := {
    toFun := fun ⟨g, hg⟩ =>
      ⟨((splitD D) g).1, ⟨((splitD D) g).2, by simpa [(splitD D).symm_apply_apply] using hg⟩⟩
    invFun := fun ⟨glo, ⟨ghi, hgh⟩⟩ => ⟨(splitD D).symm (glo, ghi), hgh⟩
    left_inv := fun ⟨g, _⟩ => by apply Subtype.ext; exact (splitD D).symm_apply_apply g
    right_inv := fun ⟨glo, ⟨ghi, _⟩⟩ => by
      have h1 : ((splitD D) ((splitD D).symm (glo, ghi))).1 = glo :=
        congrArg Prod.fst ((splitD D).apply_symm_apply (glo, ghi))
      have h2 : ((splitD D) ((splitD D).symm (glo, ghi))).2 = ghi :=
        congrArg Prod.snd ((splitD D).apply_symm_apply (glo, ghi))
      exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [h1])).mpr h2) }
  have hcardAll :
      (Fintype.card {g : D → BitVec 256 //
          evalWithAnswerFn (extend D ∅ g) (afterPad sub sk) = false} : ENNReal) =
      ∑ glo : Dlo D → BitVec 256,
        (Fintype.card {ghi : Dhi D → BitVec 256 //
          evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi)))
            (afterPad sub sk) = false} : ENNReal) := by
    rw [Fintype.card_congr eAll, Fintype.card_sigma, Nat.cast_sum]
  have hcardDenom : (Fintype.card (D → BitVec 256) : ENNReal) =
      (Fintype.card (Dlo D → BitVec 256) : ENNReal) * (Fintype.card (Dhi D → BitVec 256) : ENNReal) := by
    rw [Fintype.card_congr (splitD D), Fintype.card_prod, Nat.cast_mul]
  have hloPos : (Fintype.card (Dlo D → BitVec 256) : ENNReal) ≠ 0 := card_fun_ne_zero _
  have hloTop : (Fintype.card (Dlo D → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hhiPos : (Fintype.card (Dhi D → BitVec 256) : ENNReal) ≠ 0 := card_fun_ne_zero _
  have hhiTop : (Fintype.card (Dhi D → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hcardAll, hcardDenom]
  have hsumDiv : (∑ glo : Dlo D → BitVec 256,
        (Fintype.card {ghi : Dhi D → BitVec 256 //
          evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi)))
            (afterPad sub sk) = false} : ENNReal)) /
        ((Fintype.card (Dlo D → BitVec 256) : ENNReal) * (Fintype.card (Dhi D → BitVec 256) : ENNReal)) =
      ∑ glo : Dlo D → BitVec 256,
        (Fintype.card {ghi : Dhi D → BitVec 256 //
          evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi)))
            (afterPad sub sk) = false} : ENNReal) /
        ((Fintype.card (Dlo D → BitVec 256) : ENNReal) * (Fintype.card (Dhi D → BitVec 256) : ENNReal)) := by
    rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]; simp_rw [← ENNReal.div_eq_inv_mul]
  rw [hsumDiv]
  calc ∑ glo : Dlo D → BitVec 256,
        (Fintype.card {ghi : Dhi D → BitVec 256 //
          evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi)))
            (afterPad sub sk) = false} : ENNReal) /
        ((Fintype.card (Dlo D → BitVec 256) : ENNReal) * (Fintype.card (Dhi D → BitVec 256) : ENNReal))
      = ∑ glo : Dlo D → BitVec 256,
        ((Fintype.card {ghi : Dhi D → BitVec 256 //
          evalWithAnswerFn (extend D ∅ ((splitD D).symm (glo, ghi)))
            (afterPad sub sk) = false} : ENNReal) /
          (Fintype.card (Dhi D → BitVec 256) : ENNReal)) /
        (Fintype.card (Dlo D → BitVec 256) : ENNReal) := by
          apply Finset.sum_congr rfl; intro glo _
          rw [mul_comm, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hhiPos) (Or.inl hhiTop),
            ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
    _ ≤ ∑ _glo : Dlo D → BitVec 256, ENNReal.ofReal ((1/2 : ℝ)^145) / (Fintype.card (Dlo D → BitVec 256) : ENNReal) :=
        Finset.sum_le_sum fun glo _ => ENNReal.div_le_div_right (hfiber glo) _
    _ = ENNReal.ofReal ((1/2 : ℝ)^145) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hloPos hloTop, one_mul]

/-- Count a structural miss once per secret, outside the union over messages.
The three evaluations below use a single eager table. -/
theorem completeness_core {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) : (m167Sub layout image).Completeness := by
  classical
  intro sk
  set sub := m167Sub layout image
  let D := (footprint (sub.everyMessageSucceeds sk) ∪ footprint (padOK (skSeedOf sk))) ∪
    footprint (afterPad sub sk)
  have hind (m : OracleComp HashSpec Bool) :
      Pr[= false | withRandomOracle m] =
        expectedValue (withRandomOracle m) (fun b : Bool => if b = false then (1 : ENNReal) else 0) := by
    rw [← probEvent_eq_eq_probOutput, ← expectedValue_ite_one]
  have hsplit : Pr[= false | withRandomOracle (sub.everyMessageSucceeds sk)] ≤
      Pr[= false | withRandomOracle (padOK (skSeedOf sk))] +
        Pr[= false | withRandomOracle (afterPad sub sk)] := by
    rw [hind (sub.everyMessageSucceeds sk), hind (padOK (skSeedOf sk)), hind (afterPad sub sk),
      expectedValue_eager (sub.everyMessageSucceeds sk) D
        (Finset.subset_union_left.trans Finset.subset_union_left),
      expectedValue_eager (padOK (skSeedOf sk)) D
        (Finset.subset_union_right.trans Finset.subset_union_left),
      expectedValue_eager (afterPad sub sk) D Finset.subset_union_right,
      ← expectedValue_add]
    apply expectedValue_mono; intro t
    have he : evalWithAnswerFn (extend D ∅ t) (afterPad sub sk) =
        if evalWithAnswerFn (extend D ∅ t) (padOK (skSeedOf sk)) then
          evalWithAnswerFn (extend D ∅ t) (sub.everyMessageSucceeds sk) else true := by
      rw [afterPad_def, evalWithAnswerFn_bind]
      cases evalWithAnswerFn (extend D ∅ t) (padOK (skSeedOf sk))
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, evalWithAnswerFn_pure]
      · rw [if_pos rfl, if_pos rfl]
    try dsimp only
    rw [he]
    cases evalWithAnswerFn (extend D ∅ t) (padOK (skSeedOf sk)) <;>
      cases evalWithAnswerFn (extend D ∅ t) (sub.everyMessageSucceeds sk) <;> simp
  have hfailBound : Pr[= false | withRandomOracle (sub.everyMessageSucceeds sk)] ≤ FAILURE :=
    hsplit.trans ((add_le_add (prob_pad_exhausted (skSeedOf sk)) (afterPad_failure href sk)).trans
      pilot_comp_tail)
  have hsum : Pr[= true | withRandomOracle (sub.everyMessageSucceeds sk)] +
      Pr[= false | withRandomOracle (sub.everyMessageSucceeds sk)] = 1 := by
    have hc := probEvent_compl (withRandomOracle (sub.everyMessageSucceeds sk)) (fun b : Bool => b = true)
    have hfail : Pr[⊥ | withRandomOracle (sub.everyMessageSucceeds sk)] = 0 := by simp
    have hne : (fun b : Bool => ¬ (b = true)) = (fun b : Bool => b = false) := by
      funext b; cases b <;> simp
    rw [hfail, tsub_zero, hne, probEvent_eq_eq_probOutput, probEvent_eq_eq_probOutput] at hc
    exact hc
  exact tsub_le_iff_right.mpr (by rw [← hsum]; exact add_le_add le_rfl hfailBound)

end ShrincsGolfCandidate.M167_2832.Budgets
