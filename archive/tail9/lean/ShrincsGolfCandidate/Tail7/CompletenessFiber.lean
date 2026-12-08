import ShrincsGolfCandidate.Bgs4.BudgetsCompleteness

/-!
# Tail7 completeness: the parent's fibre bound over any finite domain, for the ideal signer

A mechanical copy of sections `Eager` and `Eager2` of the parent's `Bgs4/BudgetsCompleteness.lean` (master #403,
`8de4a048`; first generated from #375, `c0bf98a5`, whose two sections differ from #403's only in the docstring of
`Smsg` and in `cap_tail`, which is not copied), with three changes and nothing else:

* the eager domain is a parameter: `sk : SkD` bundles the key with any finite domain `D ⊇ Q_fts ∪ Q_ht`, where the
  parent fixes `Dc sk = footprint (submission.everyMessageSucceeds sk) ∪ Q_fts ∪ Q_ht`;
* the failure event is the ideal signer's, `∃ msg, signIdeal (sk, msg) = none`, where the parent's is the machine
  experiment's (through `OutputRefines`); `fail_cases` is restated accordingly from the parent's inner argument;
* `fiber_bound` stops at the parent's tail sum `tailT = 4 · 2^-364 + 2^-150 + 2^-129`, before `total_tail` rounds it
  up to `FAILURE`, so the caller keeps the room `FAILURE - tailT`.

Declarations of the parent's sections that do not depend on the key (`nL`, `rep_lt`, `memoIdx_lt`, `fm_pow_le_qq`,
`signIdeal_loop_none`, `pmap_eq_map_of`, `card_fun_ne_zero`, `card_fun_ne_top`, `total_tail`, `cap_tail`) are not
copied; inside this namespace their names resolve to the parent's.
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets.Gen

set_option linter.constructorNameAsVariable false

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open scoped BigOperators ENNReal

/-- A key with an eager domain containing every `H_msg` trial query and every `H_wots` search query. -/
structure SkD where
  key : SecretKey
  D : Finset Query
  hfts : Q_fts ⊆ D
  hht : Q_ht ⊆ D

/-- The parent's tail sum, before rounding up to `FAILURE` (`total_tail`). -/
noncomputable def tailT : ENNReal :=
  (D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 364) + ENNReal.ofReal ((1 / 2) ^ 150) +
    ENNReal.ofReal ((1 / 2) ^ 129)

theorem tailT_le_failure : tailT ≤ FAILURE := total_tail

section Eager
variable (sk : SkD)

noncomputable def Dc : Finset Query := sk.D
noncomputable def Dlo : Finset Query := (Dc sk).filter (fun q => queryTag q < 3)
noncomputable def Dhi : Finset Query := (Dc sk).filter (fun q => ¬ queryTag q < 3)
noncomputable def Dm : Finset Query := (Dhi sk).filter (fun q => queryTag q = TAG_H_MSG)
noncomputable def Dw : Finset Query := (Dhi sk).filter (fun q => ¬ queryTag q = TAG_H_MSG)

noncomputable def splitD : (Dc sk → BitVec 256) ≃ (Dlo sk → BitVec 256) × (Dhi sk → BitVec 256) where
  toFun g := (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩, fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
  invFun p q :=
    if h : queryTag q.1 < 3 then p.1 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    else p.2 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
  left_inv g := by funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨glo, ghi⟩
    apply Prod.ext
    · funext ⟨q, hq⟩; dsimp only; rw [dif_pos (Finset.mem_filter.mp hq).2]
    · funext ⟨q, hq⟩; dsimp only; rw [dif_neg (Finset.mem_filter.mp hq).2]

noncomputable def splitH : (Dhi sk → BitVec 256) ≃ (Dm sk → BitVec 256) × (Dw sk → BitVec 256) where
  toFun g := (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩, fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
  invFun p q :=
    if h : queryTag q.1 = TAG_H_MSG then p.1 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    else p.2 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
  left_inv g := by funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨gm, gw⟩
    apply Prod.ext
    · funext ⟨q, hq⟩; dsimp only; rw [dif_pos (Finset.mem_filter.mp hq).2]
    · funext ⟨q, hq⟩; dsimp only; rw [dif_neg (Finset.mem_filter.mp hq).2]

/-- The oracle of an eager table split as `(structure answers, H_msg answers, H_wots answers)`. -/
noncomputable def hOf (glo : Dlo sk → BitVec 256) (gm : Dm sk → BitVec 256) (gw : Dw sk → BitVec 256) : Hash :=
  extend (Dc sk) ∅ ((splitD sk).symm (glo, (splitH sk).symm (gm, gw)))

theorem hOf_lo (glo : Dlo sk → BitVec 256) (gm gw) (q : Query) (hq : q ∈ Dlo sk) :
    hOf sk glo gm gw q = glo ⟨q, hq⟩ := by
  have hqD : q ∈ Dc sk := (Finset.mem_filter.mp hq).1
  have ht : queryTag q < 3 := (Finset.mem_filter.mp hq).2
  simp [hOf, extend, hqD, splitD, ht]

theorem hOf_m (glo : Dlo sk → BitVec 256) (gm gw) (q : Query) (hq : q ∈ Dm sk) :
    hOf sk glo gm gw q = gm ⟨q, hq⟩ := by
  have hqH : q ∈ Dhi sk := (Finset.mem_filter.mp hq).1
  have hqD : q ∈ Dc sk := (Finset.mem_filter.mp hqH).1
  have ht : ¬ queryTag q < 3 := (Finset.mem_filter.mp hqH).2
  have ht3 : queryTag q = TAG_H_MSG := (Finset.mem_filter.mp hq).2
  simp [hOf, extend, hqD, splitD, ht, splitH, ht3, TAG_H_MSG]

theorem hOf_w (glo : Dlo sk → BitVec 256) (gm gw) (q : Query) (hq : q ∈ Dw sk) :
    hOf sk glo gm gw q = gw ⟨q, hq⟩ := by
  have hqH : q ∈ Dhi sk := (Finset.mem_filter.mp hq).1
  have hqD : q ∈ Dc sk := (Finset.mem_filter.mp hqH).1
  have ht : ¬ queryTag q < 3 := (Finset.mem_filter.mp hqH).2
  have ht3 : ¬ queryTag q = TAG_H_MSG := (Finset.mem_filter.mp hq).2
  simp [hOf, extend, hqD, splitD, ht, splitH, ht3]

theorem hOf_out (glo : Dlo sk → BitVec 256) (gm gw) (q : Query) (hq : q ∉ Dc sk) : hOf sk glo gm gw q = 0 := by
  simp [hOf, extend, hq] <;> rfl

/-- `H_msg` answers never influence a path rejection. -/
theorem layerFails_hOf_m (glo gm gm' gw) {l pos : Nat} (hpos : pos < POS_LIMIT) :
    layerFails (hOf sk glo gm gw) (skSeedOf sk.key) l pos ↔ layerFails (hOf sk glo gm' gw) (skSeedOf sk.key) l pos := by
  refine layerFails_congr_hash (fun q hq => ?_) _ hpos
  by_cases hD : q ∈ Dc sk
  · by_cases hlo : queryTag q < 3
    · rw [hOf_lo sk glo gm gw q (Finset.mem_filter.mpr ⟨hD, hlo⟩), hOf_lo sk glo gm' gw q (Finset.mem_filter.mpr ⟨hD, hlo⟩)]
    · have hH : q ∈ Dhi sk := Finset.mem_filter.mpr ⟨hD, hlo⟩
      rw [hOf_w sk glo gm gw q (Finset.mem_filter.mpr ⟨hH, hq⟩), hOf_w sk glo gm' gw q (Finset.mem_filter.mpr ⟨hH, hq⟩)]
  · rw [hOf_out sk glo gm gw q hD, hOf_out sk glo gm' gw q hD]


/-- Structure-only oracle (circuit / `PRF` / `PRF_msg` answers). -/
noncomputable def hLo (glo : Dlo sk → BitVec 256) : Hash := fun q => if h : q ∈ Dlo sk then glo ⟨q, h⟩ else 0

theorem hOf_tag_lt3 (glo : Dlo sk → BitVec 256) (gm gw) (q : Query) (hq : queryTag q < 3) :
    hOf sk glo gm gw q = hLo sk glo q := by
  by_cases hD : q ∈ Dc sk
  · have hlo : q ∈ Dlo sk := Finset.mem_filter.mpr ⟨hD, hq⟩
    rw [hOf_lo sk glo gm gw q hlo]; simp [hLo, hlo]
  · have hlo : q ∉ Dlo sk := fun h => hD (Finset.mem_filter.mp h).1
    rw [hOf_out sk glo gm gw q hD]; simp [hLo, hlo]

/-- Canonical children are fixed by the structure answers. -/
noncomputable def chFix (glo : Dlo sk → BitVec 256) (l pos : Nat) : Node × Node :=
  canonCur (hLo sk glo) (skSeedOf sk.key) l pos

theorem canonCur_hOf (glo : Dlo sk → BitVec 256) (gm gw) {l pos : Nat} (hpos : pos < POS_LIMIT) :
    canonCur (hOf sk glo gm gw) (skSeedOf sk.key) l pos = chFix sk glo l pos :=
  canonCur_congr (fun q hq => hOf_tag_lt3 sk glo gm gw q (by omega)) _ hpos

/-- Canonical carry is fixed by the structure answers. -/
noncomputable def carryFix (glo : Dlo sk → BitVec 256) (l pos : Nat) : Nat :=
  canonCarry (hLo sk glo) (skSeedOf sk.key) l pos

theorem carryFix_lt (glo : Dlo sk → BitVec 256) (l pos : Nat) : carryFix sk glo l pos < htCarryT l :=
  auth0Carry_lt l _

theorem canonCarry_hOf (glo : Dlo sk → BitVec 256) (gm gw) (l pos : Nat) :
    canonCarry (hOf sk glo gm gw) (skSeedOf sk.key) l pos = carryFix sk glo l pos :=
  canonCarry_congr (fun q hq => hOf_tag_lt3 sk glo gm gw q (by omega)) _ l pos

/-- The upfront layer-3 Merkle cache is fixed by the structure answers (`tag < 2`). -/
noncomputable def l3Fix (glo : Dlo sk → BitVec 256) : MerkleTree :=
  evalWithAnswerFn (hLo sk glo) (buildL3CacheM (skSeedOf sk.key))

theorem buildL3CacheM_hOf (glo : Dlo sk → BitVec 256) (gm gw) :
    evalWithAnswerFn (hOf sk glo gm gw) (buildL3CacheM (skSeedOf sk.key)) = l3Fix sk glo :=
  evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_buildL3CacheM (skSeedOf sk.key))
    (fun q hq => hOf_tag_lt3 sk glo gm gw q (by omega))

theorem memQB {l x c : Nat} (hl : l < D_LAYERS) (hx : x < nL l) (hc : c < htMaxCtr l) (ch : Node × Node) :
    wireHWots l (htTree l (x * 2 ^ htBitOffset l)) (htLeaf l (x * 2 ^ htBitOffset l)) c ch.1 ch.2 ∈ Dw sk := by
  have hD : _ ∈ Dc sk := sk.hht (mem_Q_ht hl (rep_lt hl hx) hc ch.1 ch.2)
  have ht := queryTag_wireHWots l (htTree l (x * 2 ^ htBitOffset l)) (htLeaf l (x * 2 ^ htBitOffset l)) c ch.1 ch.2
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD, ?_⟩, ?_⟩
  · rw [ht]; unfold TAG_H_WOTS; omega
  · rw [ht]; unfold TAG_H_WOTS TAG_H_MSG; omega

/-- The `range_l` search queries of layer-`l` prefix `x` (on the canonical path). -/
noncomputable def QB (glo : Dlo sk → BitVec 256) (l x : Nat) : Finset (Dw sk) :=
  if h : l < D_LAYERS ∧ x < nL l then
    (Finset.range (htMaxCtr l)).attach.image fun c =>
      ⟨wireHWots l (htTree l (x * 2 ^ htBitOffset l)) (htLeaf l (x * 2 ^ htBitOffset l)) c.1
        (chFix sk glo l (x * 2 ^ htBitOffset l)).1 (chFix sk glo l (x * 2 ^ htBitOffset l)).2,
        memQB sk h.1 h.2 (Finset.mem_range.mp c.2) _⟩
  else ∅

theorem mem_QB {glo : Dlo sk → BitVec 256} {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) (q : Dw sk) :
    q ∈ QB sk glo l x ↔ ∃ c, c < htMaxCtr l ∧ q.1 = wireHWots l (htTree l (x * 2 ^ htBitOffset l))
      (htLeaf l (x * 2 ^ htBitOffset l)) c (chFix sk glo l (x * 2 ^ htBitOffset l)).1
      (chFix sk glo l (x * 2 ^ htBitOffset l)).2 := by
  unfold QB
  rw [dif_pos ⟨hl, hx⟩, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, hc⟩, _, rfl⟩; exact ⟨c, Finset.mem_range.mp hc, rfl⟩
  · rintro ⟨c, hc, hq⟩
    exact ⟨⟨c, Finset.mem_range.mpr hc⟩, Finset.mem_attach _ _, Subtype.ext hq.symm⟩

theorem QB_card (glo : Dlo sk → BitVec 256) {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    (QB sk glo l x).card = htMaxCtr l := by
  unfold QB
  rw [dif_pos ⟨hl, hx⟩, Finset.card_image_of_injective _ ?_]
  · simp
  · rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq
    have hq := congrArg Subtype.val heq
    dsimp only at hq
    have hl16 : l < 16 := lt_of_lt_of_le hl (by unfold D_LAYERS; decide)
    have hp := pos_lt_pow37 (rep_lt hl hx)
    exact Subtype.ext (wireHWots_inj hl16 hl16 (htTree_lt hp) (htTree_lt hp) (htLeaf_lt hl) (htLeaf_lt hl)
      (lt_trans (Finset.mem_range.mp hc1) (htMaxCtr_lt_pow24 l))
      (lt_trans (Finset.mem_range.mp hc2) (htMaxCtr_lt_pow24 l)) hq).2.2.2.1

theorem QB_disj (glo : Dlo sk → BitVec 256) {l : Nat} (hl : l < D_LAYERS) :
    ∀ x y, x < nL l → y < nL l → x ≠ y → Disjoint (QB sk glo l x) (QB sk glo l y) := by
  intro x y hx hy hxy
  rw [Finset.disjoint_left]
  intro q hqx hqy
  obtain ⟨c1, hc1, h1⟩ := (mem_QB sk hl hx q).mp hqx
  obtain ⟨c2, hc2, h2⟩ := (mem_QB sk hl hy q).mp hqy
  rw [h1] at h2
  have hl16 : l < 16 := lt_of_lt_of_le hl (by unfold D_LAYERS; decide)
  have hpx := pos_lt_pow37 (rep_lt hl hx)
  have hpy := pos_lt_pow37 (rep_lt hl hy)
  obtain ⟨-, htt, hlf, -⟩ := wireHWots_inj hl16 hl16 (htTree_lt hpx) (htTree_lt hpy) (htLeaf_lt hl) (htLeaf_lt hl)
    (lt_trans hc1 (htMaxCtr_lt_pow24 l)) (lt_trans hc2 (htMaxCtr_lt_pow24 l)) h2
  apply hxy
  have hpre := prefix_eq_tree_leaf l (x * 2 ^ htBitOffset l)
  have hpre' := prefix_eq_tree_leaf l (y * 2 ^ htBitOffset l)
  rw [rep_div] at hpre hpre'
  rw [hpre, hpre', htt, hlf]

/-- A path rejection at layer `l` of the representative of prefix `x` is "all of `QB x` misses". -/
theorem layerFails_iff_QB (glo : Dlo sk → BitVec 256) (gm gw) {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    layerFails (hOf sk glo gm gw) (skSeedOf sk.key) l (x * 2 ^ htBitOffset l) ↔
      ∀ q ∈ QB sk glo l x, decodeHWotsTarget l (carryFix sk glo l (x * 2 ^ htBitOffset l)) (gw q) = none := by
  rw [layerFails_iff, canonCur_hOf sk glo gm gw (rep_lt hl hx), canonCarry_hOf sk glo gm gw l _]
  constructor
  · intro hall q hq
    obtain ⟨c, hc, hqc⟩ := (mem_QB sk hl hx q).mp hq
    have := hall c hc
    rw [hOf_w sk glo gm gw _ (memQB sk hl hx hc _)] at this
    rw [show q = ⟨_, memQB sk hl hx hc (chFix sk glo l (x * 2 ^ htBitOffset l))⟩ from Subtype.ext hqc]
    exact this
  · intro hall c hc
    rw [hOf_w sk glo gm gw _ (memQB sk hl hx hc _)]
    exact hall _ ((mem_QB sk hl hx _).mpr ⟨c, hc, rfl⟩)

/-- Rejected layer-`l` prefixes. -/
noncomputable def badSet (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (l : Nat) : Finset Nat :=
  (Finset.range (nL l)).filter (fun x => ∀ q ∈ QB sk glo l x,
    decodeHWotsTarget l (carryFix sk glo l (x * 2 ^ htBitOffset l)) (gw q) = none)

/-- The concentration event: some layer has at least `n_l / 16` rejected prefixes. -/
def ConcBad (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) : Prop :=
  ∃ l, l < D_LAYERS ∧ nL l / 16 ≤ (badSet sk glo gw l).card

open Classical in
/-- Outside the concentration event at most a quarter of the positions are rejected on some layer. -/
theorem badPos_card_le (glo : Dlo sk → BitVec 256) (gm gw) (hE : ¬ ConcBad sk glo gw) :
    ((Finset.range POS_LIMIT).filter
      (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo gm gw) (skSeedOf sk.key) l pos)).card ≤ POS_LIMIT / 4 := by
  classical
  have hlayer : ∀ l, l < D_LAYERS →
      ((Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf sk glo gm gw) (skSeedOf sk.key) l pos)).card ≤
        POS_LIMIT / 16 := by
    intro l hl
    have hsub : (Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf sk glo gm gw) (skSeedOf sk.key) l pos) ⊆
        (badSet sk glo gw l).biUnion
          (fun x => (Finset.range POS_LIMIT).filter (fun pos => pos / 2 ^ htBitOffset l = x)) := by
      intro pos hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_biUnion]
      have hx : pos / 2 ^ htBitOffset l < nL l := by
        have h := nL_mul hl
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, h]; exact hp.1)
      refine ⟨pos / 2 ^ htBitOffset l, ?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, rfl⟩⟩
      unfold badSet
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr hx, (layerFails_iff_QB sk glo gm gw hl hx).mp ?_⟩
      refine (layerFails_congr _ _ ?_).mp hp.2
      rw [rep_div]
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _
      (fun x _ => card_prefix_class_le POS_LIMIT (htBitOffset l) x))
    have hlt : (badSet sk glo gw l).card < nL l / 16 := by
      by_contra hc; exact hE ⟨l, hl, by omega⟩
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    have hb : (nL l / 16) * 2 ^ htBitOffset l ≤ POS_LIMIT / 16 := by
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    calc _ ≤ (badSet sk glo gw l).card * 2 ^ htBitOffset l := hcard
      _ ≤ (nL l / 16) * 2 ^ htBitOffset l := Nat.mul_le_mul_right _ hlt.le
      _ ≤ POS_LIMIT / 16 := hb
  have hsub : (Finset.range POS_LIMIT).filter
      (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo gm gw) (skSeedOf sk.key) l pos) ⊆
      (Finset.range D_LAYERS).biUnion
        (fun l => (Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf sk glo gm gw) (skSeedOf sk.key) l pos)) := by
    intro pos hp
    rw [Finset.mem_filter] at hp
    obtain ⟨l, hl, hf⟩ := hp.2
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hl, Finset.mem_filter.mpr ⟨hp.1, hf⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.range D_LAYERS).card * (POS_LIMIT / 16) :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun l hl => hlayer l (Finset.mem_range.mp hl))
    _ ≤ POS_LIMIT / 4 := by rw [Finset.card_range]; unfold D_LAYERS POS_LIMIT HT_INST; omega


end Eager
section Eager2
variable (sk : SkD)

/-- A message's trial answer is useless if it does not decode, or decodes onto a rejected path. -/
def BadM (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (u : BitVec 256) : Prop :=
  ∀ gd, decodeHMsgTarget (l3CarryFn (l3Fix sk glo)) u = some gd →
    ∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo (fun _ => 0) gw) (skSeedOf sk.key) l gd.pos.toNat

open Classical in
theorem badM_fraction (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (hE : ¬ ConcBad sk glo gw) :
    (Fintype.card {u : BitVec 256 // BadM sk glo gw u} : ENNReal) / 2 ^ 256 ≤
      ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) := by
  have hpr : (Fintype.card {u : BitVec 256 // BadM sk glo gw u} : ENNReal) / 2 ^ 256 =
      expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun u => if BadM sk glo gw u then 1 else 0) := by
    rw [expectedValue_ite_one, probEvent_uniformSample, card_bitVec_any, Fintype.card_subtype, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hpr]
  refine le_trans (ev_decodeHMsgTarget_le (l3CarryFn (l3Fix sk glo)) (fun _ _ => auth38Carry_lt _) _ 1
    (fun pos => if ∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo (fun _ => 0) gw) (skSeedOf sk.key) l pos then 1 else 0)
    (fun u _ => by split_ifs <;> simp) (fun u gd hd => ?_)) ?_
  · by_cases hb : BadM sk glo gw u
    · rw [if_pos hb, if_pos (hb gd hd)]
    · rw [if_neg hb]; exact bot_le
  · rw [mul_one, Finset.sum_boole, failMass_decodeHMsgTarget_eq (l3CarryFn (l3Fix sk glo)) (fun _ _ => auth38Carry_lt _),
      posWeight_eq]
    have hc := badPos_card_le sk glo (fun _ => 0) gw hE
    calc ENNReal.ofReal fmMsgR + ENNReal.ofReal pwR *
          (((Finset.range POS_LIMIT).filter
            (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo (fun _ => 0) gw) (skSeedOf sk.key) l pos)).card : ENNReal)
        ≤ ENNReal.ofReal fmMsgR + ENNReal.ofReal pwR * ((POS_LIMIT / 4 : Nat) : ENNReal) := by
          gcongr
      _ = ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) := by
          rw [ENNReal.ofReal_add fmMsgR_nonneg (mul_nonneg pwR_nonneg (Nat.cast_nonneg _)),
            ENNReal.ofReal_mul pwR_nonneg, ENNReal.ofReal_natCast]


/-- `R_0` of message `msg` (fixed by the structure answers). -/
noncomputable def rFix (glo : Dlo sk → BitVec 256) (msg : Message) : RVal :=
  rOfAns (hLo sk glo (wirePrfMsg (skPrfOf sk.key) msg))

theorem memDm (glo : Dlo sk → BitVec 256) (msg : Message) {c : Nat} (hc : c < M_FTS) :
    wireHMsg (rAt (rFix sk glo msg) c) msg ∈ Dm sk := by
  have hD : wireHMsg (rAt (rFix sk glo msg) c) msg ∈ Dc sk :=
    sk.hfts (mem_Q_fts hc (rFix sk glo msg) msg)
  have ht := queryTag_wireHMsg (rAt (rFix sk glo msg) c) msg
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD, ?_⟩, ht⟩
  rw [ht]; unfold TAG_H_MSG; omega

/-- The `M_FTS = 2^26` trial queries of message `msg`. -/
noncomputable def Smsg (glo : Dlo sk → BitVec 256) (msg : Message) : Finset (Dm sk) :=
  (Finset.range M_FTS).attach.image fun c =>
    ⟨wireHMsg (rAt (rFix sk glo msg) c.1) msg, memDm sk glo msg (Finset.mem_range.mp c.2)⟩

theorem Smsg_card (glo : Dlo sk → BitVec 256) (msg : Message) : (Smsg sk glo msg).card = M_FTS := by
  unfold Smsg
  rw [Finset.card_image_of_injective _ ?_]
  · simp
  · rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq
    have hq := congrArg Subtype.val heq
    dsimp only at hq
    exact Subtype.ext (rAt_inj (lt_of_lt_of_le (Finset.mem_range.mp hc1) M_FTS_le27)
      (lt_of_lt_of_le (Finset.mem_range.mp hc2) M_FTS_le27) (wireHMsg_inj hq).1)


/-! #### SIGN-CAP: good / hit answers, the cap link and the per-message events -/

/-- Positions none of whose four layer searches fails (under the fixed `H_wots` table `gw`). -/
def goodPos (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (pos : Nat) : Prop :=
  ∀ l, l < D_LAYERS → ¬ layerFails (hOf sk glo (fun _ => 0) gw) (skSeedOf sk.key) l pos

/-- Positions under block `b = (l, x)` whose layer-`l` search fails. -/
def hitPos (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (b : Nat × Nat) (pos : Nat) : Prop :=
  memoIdx b.1 pos = b.2 ∧ layerFails (hOf sk glo (fun _ => 0) gw) (skSeedOf sk.key) b.1 pos

/-- Block `b` is rejected: every counter of its layer search misses. -/
def blockBad (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (b : Nat × Nat) : Prop :=
  ∀ q ∈ QB sk glo b.1 b.2, decodeHWotsTarget b.1 (carryFix sk glo b.1 (b.2 * 2 ^ htBitOffset b.1)) (gw q) = none

theorem badM_of_not_good (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) {u : BitVec 256}
    (h : ¬ DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw) u) : BadM sk glo gw u := by
  intro gd hd
  by_contra hno
  push_neg at hno
  exact h ⟨gd, hd, fun l hl hf => (hno l hl) hf⟩

open Classical in
theorem good_card_ge (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (hE : ¬ ConcBad sk glo gw) :
    POS_LIMIT - POS_LIMIT / 4 ≤ ((Finset.range POS_LIMIT).filter (goodPos sk glo gw)).card := by
  have hc := badPos_card_le sk glo (fun _ => 0) gw hE
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range POS_LIMIT) (goodPos sk glo gw)
  have heq : (Finset.range POS_LIMIT).filter (fun pos => ¬ goodPos sk glo gw pos) =
      (Finset.range POS_LIMIT).filter
        (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo (fun _ => 0) gw) (skSeedOf sk.key) l pos) := by
    ext pos
    simp only [Finset.mem_filter, goodPos, not_forall, not_not, exists_prop]
  rw [heq, Finset.card_range] at hsplit
  omega

open Classical in
theorem card_good (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) :
    Fintype.card {u : BitVec 256 // DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw) u} =
      HMSG_MULT * ((2 ^ 51 * BGS_NP ^ 8) * ((Finset.range POS_LIMIT).filter (goodPos sk glo gw)).card) := by
  have h := card_decode_pos (l3CarryFn (l3Fix sk glo)) (fun _ _ => auth38Carry_lt _) (goodPos sk glo gw)
  exact_mod_cast h

open Classical in
theorem card_good_ne_zero (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (hE : ¬ ConcBad sk glo gw) :
    Fintype.card {u : BitVec 256 // DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw) u} ≠ 0 := by
  rw [card_good]
  have hg := good_card_ge sk glo gw hE
  have hpos : 0 < POS_LIMIT - POS_LIMIT / 4 := by unfold POS_LIMIT HT_INST; norm_num
  have hM : 0 < HMSG_MULT := by unfold HMSG_MULT T_GATE BGS_Q4; norm_num
  have hC : 0 < 2 ^ 51 * BGS_NP ^ 8 := Nat.mul_pos (pow_pos (by norm_num) _)
    (pow_pos (by unfold BGS_NP; norm_num) _)
  exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos hM (Nat.mul_pos hC (lt_of_lt_of_le hpos hg)))

open Classical in
/-- **Per-block hit ratio**: `|hit(b)| / |good| ≤ [b rejected] · 2^offset / G0`, `G0 = 3/4 · POS_LIMIT`. -/
theorem rr_le (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (hE : ¬ ConcBad sk glo gw)
    (b : Nat × Nat) (hb : b ∈ Blocks) :
    (Fintype.card {u : BitVec 256 // DecPos (l3CarryFn (l3Fix sk glo)) (hitPos sk glo gw b) u} : ENNReal) /
        (Fintype.card {u : BitVec 256 // DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw) u} : ENNReal) ≤
      (if blockBad sk glo gw b then (bw b : ENNReal) else 0) * ((POS_LIMIT - POS_LIMIT / 4 : Nat) : ENNReal)⁻¹ := by
  have hb' := mem_Blocks.mp hb
  rw [card_decode_pos (l3CarryFn (l3Fix sk glo)) (fun _ _ => auth38Carry_lt _),
    card_decode_pos (l3CarryFn (l3Fix sk glo)) (fun _ _ => auth38Carry_lt _), ← mul_assoc, ← mul_assoc]
  have hC0 : (HMSG_MULT : ENNReal) * ((2 ^ 51 * BGS_NP ^ 8 : Nat) : ENNReal) ≠ 0 := by
    have hM : 0 < HMSG_MULT := by unfold HMSG_MULT T_GATE BGS_Q4; norm_num
    have hC : 0 < 2 ^ 51 * BGS_NP ^ 8 := Nat.mul_pos (pow_pos (by norm_num) _)
      (pow_pos (by unfold BGS_NP; norm_num) _)
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') (Nat.cast_ne_zero.mpr hC.ne')
  have hCt : (HMSG_MULT : ENNReal) * ((2 ^ 51 * BGS_NP ^ 8 : Nat) : ENNReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  rw [ENNReal.mul_div_mul_left _ _ hC0 hCt, div_eq_mul_inv]
  apply mul_le_mul'
  · split_ifs with hbad
    · have hsub : (Finset.range POS_LIMIT).filter (hitPos sk glo gw b) ⊆
          (Finset.range POS_LIMIT).filter (fun pos => pos / 2 ^ htBitOffset b.1 = b.2) := by
        intro pos hp
        simp only [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2.1⟩
      have := (Finset.card_le_card hsub).trans (card_prefix_class_le POS_LIMIT (htBitOffset b.1) b.2)
      unfold bw
      exact_mod_cast this
    · have hempty : (Finset.range POS_LIMIT).filter (hitPos sk glo gw b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro pos hpos hhit
        apply hbad
        have hx : pos / 2 ^ htBitOffset b.1 = b.2 * 2 ^ htBitOffset b.1 / 2 ^ htBitOffset b.1 := by
          rw [rep_div]; exact hhit.1
        have hrep := (layerFails_congr _ _ hx).mp hhit.2
        exact (layerFails_iff_QB sk glo (fun _ => 0) gw hb'.1 hb'.2).mp hrep
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  · apply ENNReal.inv_le_inv.mpr
    exact_mod_cast good_card_ge sk glo gw hE

theorem QB_disj_all (glo : Dlo sk → BitVec 256) {b b' : Nat × Nat} (hb : b ∈ Blocks) (hb' : b' ∈ Blocks)
    (hne : b ≠ b') : Disjoint (QB sk glo b.1 b.2) (QB sk glo b'.1 b'.2) := by
  obtain ⟨l1, x1⟩ := b
  obtain ⟨l2, x2⟩ := b'
  have hb1 := mem_Blocks.mp hb
  have hb2 := mem_Blocks.mp hb'
  dsimp only at hb1 hb2 ⊢
  rw [Finset.disjoint_left]
  intro q h1 h2
  obtain ⟨c1, hc1, e1⟩ := (mem_QB sk hb1.1 hb1.2 q).mp h1
  obtain ⟨c2, hc2, e2⟩ := (mem_QB sk hb2.1 hb2.2 q).mp h2
  rw [e1] at e2
  have hl16 : l1 < 16 := lt_of_lt_of_le hb1.1 (by unfold D_LAYERS; decide)
  have hl16' : l2 < 16 := lt_of_lt_of_le hb2.1 (by unfold D_LAYERS; decide)
  have hpx := pos_lt_pow37 (rep_lt hb1.1 hb1.2)
  have hpy := pos_lt_pow37 (rep_lt hb2.1 hb2.2)
  obtain ⟨hll, htt, hlf, -⟩ := wireHWots_inj hl16 hl16' (htTree_lt hpx) (htTree_lt hpy) (htLeaf_lt hb1.1)
    (htLeaf_lt hb2.1) (lt_trans hc1 (htMaxCtr_lt_pow24 _)) (lt_trans hc2 (htMaxCtr_lt_pow24 _)) e2
  subst hll
  apply hne
  have hpre := prefix_eq_tree_leaf l1 (x1 * 2 ^ htBitOffset l1)
  have hpre' := prefix_eq_tree_leaf l1 (x2 * 2 ^ htBitOffset l1)
  rw [rep_div] at hpre hpre'
  rw [hpre, hpre', htt, hlf]

/-- Per-query rejection predicate of a block set `S`. -/
def BadQ (glo : Dlo sk → BitVec 256) (S : Finset (Nat × Nat)) (q : Dw sk) (u : BitVec 256) : Prop :=
  ∀ b ∈ S, q ∈ QB sk glo b.1 b.2 →
    decodeHWotsTarget b.1 (carryFix sk glo b.1 (b.2 * 2 ^ htBitOffset b.1)) u = none

open Classical in
/-- **Annealing over the `H_wots` table**: all blocks of a pattern are rejected w.p. `≤ ∏_{b ∈ β.toFinset} qq b.1`. -/
theorem card_gw_allBad (glo : Dlo sk → BitVec 256) (β : List (Nat × Nat)) (hβ : ∀ b ∈ β, b ∈ Blocks) :
    (Fintype.card {gw : Dw sk → BitVec 256 // ∀ b ∈ β, blockBad sk glo gw b} : ENNReal) ≤
      (∏ b ∈ β.toFinset, qq b.1) * Fintype.card (Dw sk → BitVec 256) := by
  have hS : ∀ b ∈ β.toFinset, b ∈ Blocks := fun b hb => hβ b (List.mem_toFinset.mp hb)
  have hsub : Fintype.card {gw : Dw sk → BitVec 256 // ∀ b ∈ β, blockBad sk glo gw b} ≤
      Fintype.card {gw : Dw sk → BitVec 256 //
        ∀ q ∈ β.toFinset.biUnion (fun b => QB sk glo b.1 b.2), BadQ sk glo β.toFinset q (gw q)} := by
    apply Fintype.card_subtype_mono
    intro gw hgw q _ b hb hq
    exact hgw b (List.mem_toFinset.mp hb) q hq
  have hprod : ∏ q ∈ β.toFinset.biUnion (fun b => QB sk glo b.1 b.2),
      (Fintype.card {u : BitVec 256 // BadQ sk glo β.toFinset q u} : ENNReal) / 2 ^ 256 ≤
        ∏ b ∈ β.toFinset, qq b.1 := by
    rw [Finset.prod_biUnion (fun b hb b' hb' hne => QB_disj_all sk glo (hS b hb) (hS b' hb') hne)]
    apply Finset.prod_le_prod'
    intro b hb
    have hbB := mem_Blocks.mp (hS b hb)
    calc ∏ q ∈ QB sk glo b.1 b.2, (Fintype.card {u : BitVec 256 // BadQ sk glo β.toFinset q u} : ENNReal) / 2 ^ 256
        ≤ ∏ _q ∈ QB sk glo b.1 b.2, failMass (decodeHWotsTarget b.1 0) := by
          apply Finset.prod_le_prod'
          intro q hq
          rw [← failMass_decodeHWotsTarget_eq_zero b.1 _ (carryFix_lt sk glo b.1 _), failMass_eq_card_subtype]
          apply ENNReal.div_le_div_right
          exact_mod_cast Fintype.card_subtype_mono _ _ (fun u (hu : BadQ sk glo β.toFinset q u) => hu b hb hq)
      _ = failMass (decodeHWotsTarget b.1 0) ^ htMaxCtr b.1 := by rw [Finset.prod_const, QB_card sk glo hbB.1 hbB.2]
      _ ≤ qq b.1 := fm_pow_le_qq hbB.1
  calc (Fintype.card {gw : Dw sk → BitVec 256 // ∀ b ∈ β, blockBad sk glo gw b} : ENNReal)
      ≤ Fintype.card {gw : Dw sk → BitVec 256 //
          ∀ q ∈ β.toFinset.biUnion (fun b => QB sk glo b.1 b.2), BadQ sk glo β.toFinset q (gw q)} := by
        exact_mod_cast hsub
    _ = (∏ q ∈ β.toFinset.biUnion (fun b => QB sk glo b.1 b.2),
          (Fintype.card {u : BitVec 256 // BadQ sk glo β.toFinset q u} : ENNReal) / 2 ^ 256) *
          Fintype.card (Dw sk → BitVec 256) := card_fun_forall_dep _ (BadQ sk glo β.toFinset)
    _ ≤ (∏ b ∈ β.toFinset, qq b.1) * Fintype.card (Dw sk → BitVec 256) := by gcongr

/-- **SIGN-CAP link.** A failed capped trial loop either meets no good answer in its range, or hits a valid
    pattern of `REJ_CAP + 1 - k` blocks, in order, before its first good answer. -/
theorem cap_link (glo : Dlo sk → BitVec 256) (gm : Dm sk → BitVec 256) (gw : Dw sk → BitVec 256)
    (msg : Message) :
    ∀ fuel i m k, MemoSound (hOf sk glo gm gw) (skSeedOf sk.key) m → k ≤ REJ_CAP →
      evalWithAnswerFn (hOf sk glo gm gw) (signTryLoopMemo (skSeedOf sk.key) (rFix sk glo msg) msg (l3Fix sk glo) fuel i m k) = none →
      (∀ c, i ≤ c → c < i + fuel →
        ¬ DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw) (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg))) ∨
      ∃ β ∈ Pats m (REJ_CAP + 1 - k), EB (DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw))
        (β.map (fun b => DecPos (l3CarryFn (l3Fix sk glo)) (hitPos sk glo gw b)))
        ((List.range' i fuel).map (fun c => hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg))) := by
  intro fuel
  induction fuel with
  | zero => intro i m k _ _ _; left; intro c h1 h2; omega
  | succ fuel ih =>
    intro i m k hm hk hnone
    have notGood : ∀ gd, decodeHMsgTarget (l3CarryFn (l3Fix sk glo)) (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg)) = some gd →
        (∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo gm gw) (skSeedOf sk.key) l gd.pos.toNat) →
        ¬ DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw) (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg)) := by
      rintro gd hd ⟨l, hl, hf⟩ ⟨gd', hd', hgood⟩
      rw [hd] at hd'
      cases hd'
      exact hgood l hl ((layerFails_hOf_m sk glo gm (fun _ => 0) gw gd.inRange).mp hf)
    have extL : ¬ DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw) (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg)) →
        (∀ c, i + 1 ≤ c → c < i + 1 + fuel →
          ¬ DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw) (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg))) →
        (∀ c, i ≤ c → c < i + (fuel + 1) →
          ¬ DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw) (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg))) := by
      intro hnu hall c hc1 hc2
      by_cases hci : c = i
      · rw [hci]; exact hnu
      · exact hall c (by omega) (by omega)
    have extR : ∀ β : List (Nat × Nat),
        ¬ DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw) (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg)) →
        EB (DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw)) (β.map (fun b => DecPos (l3CarryFn (l3Fix sk glo)) (hitPos sk glo gw b)))
          ((List.range' (i + 1) fuel).map (fun c => hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg))) →
        EB (DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw)) (β.map (fun b => DecPos (l3CarryFn (l3Fix sk glo)) (hitPos sk glo gw b)))
          (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg) ::
            (List.range' (i + 1) fuel).map (fun c => hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg))) := by
      intro β hnu hE
      cases β with
      | nil => trivial
      | cons b β => exact Or.inr ⟨hnu, hE⟩
    rw [List.range'_succ, List.map_cons]
    unfold signTryLoopMemo at hnone
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hnone
    cases hd : decodeHMsgTarget (l3CarryFn (l3Fix sk glo)) (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg)) with
    | none =>
      rw [hd] at hnone
      have hnu : ¬ DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw) (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg)) := by
        rintro ⟨gd', hd', _⟩; rw [hd] at hd'; cases hd'
      rcases ih (i + 1) m k hm hk hnone with hall | ⟨β, hβ, hE⟩
      · exact Or.inl (extL hnu hall)
      · exact Or.inr ⟨β, hβ, extR β hnu hE⟩
    | some gd =>
      rw [hd] at hnone
      dsimp only at hnone
      by_cases hs : memoSkip m gd.pos.toNat = true
      · rw [if_pos hs] at hnone
        have hnu := notGood gd hd (hm _ hs)
        rcases ih (i + 1) m k hm hk hnone with hall | ⟨β, hβ, hE⟩
        · exact Or.inl (extL hnu hall)
        · exact Or.inr ⟨β, hβ, extR β hnu hE⟩
      · rw [if_neg hs] at hnone
        simp only [evalWithAnswerFn_bind] at hnone
        have hch := (evalWithAnswerFn_bgsSignFtsM_spec (hOf sk glo gm gw) (skSeedOf sk.key) gd).1
        generalize evalWithAnswerFn (hOf sk glo gm gw) (bgsSignFtsM (skSeedOf sk.key) gd) = res at hch hnone
        rcases res with ⟨children, fts⟩
        dsimp only at hch hnone
        have hc := signHtLoopE_root_canon (hOf sk glo gm gw) (skSeedOf sk.key) (l3Fix sk glo)
          (buildL3CacheM_hOf sk glo gm gw).symm gd.pos.toNat gd.inRange children hch
        cases hE : evalWithAnswerFn (hOf sk glo gm gw)
            (signHtLoopE (skSeedOf sk.key) (l3Fix sk glo) D_LAYERS gd.pos.toNat children [] [] [] []) with
        | inr r => rw [hE] at hnone; simp at hnone
        | inl l =>
          rw [hE] at hc hnone
          dsimp only at hnone
          obtain ⟨hl, hf⟩ := hc
          have hnu := notGood gd hd ⟨l, hl, hf⟩
          have hhit : DecPos (l3CarryFn (l3Fix sk glo)) (hitPos sk glo gw (l, memoIdx l gd.pos.toNat))
              (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg)) :=
            ⟨gd, hd, rfl, (layerFails_hOf_m sk glo gm (fun _ => 0) gw gd.inRange).mp hf⟩
          have hB : (l, memoIdx l gd.pos.toNat) ∈ Blocks := mem_Blocks.mpr ⟨hl, memoIdx_lt hl gd.inRange⟩
          have hok : okB m (l, memoIdx l gd.pos.toNat) := by
            simp only [memoSkip, Bool.or_eq_true, decide_eq_true_eq, not_or] at hs
            refine ⟨fun h2 => ?_, fun h3 => ?_⟩
            · dsimp only at h2 ⊢; subst h2; exact hs.2
            · dsimp only at h3 ⊢; subst h3; exact hs.1
          by_cases hkc : k = REJ_CAP
          · rw [if_pos hkc] at hnone
            right
            refine ⟨[(l, memoIdx l gd.pos.toNat)], ?_, Or.inl ⟨hhit, trivial⟩⟩
            rw [show REJ_CAP + 1 - k = 0 + 1 by omega, mem_Pats_cons]
            exact ⟨hB, hok, by rw [Pats]; exact Finset.mem_singleton_self _⟩
          · rw [if_neg hkc] at hnone
            rcases ih (i + 1) (memoAdd m l gd.pos.toNat) (k + 1) (memoSound_add hm hl hf) (by omega) hnone with
              hall | ⟨β, hβ, hE'⟩
            · exact Or.inl (extL hnu hall)
            · right
              refine ⟨(l, memoIdx l gd.pos.toNat) :: β, ?_, Or.inl ⟨hhit, hE'⟩⟩
              rw [show REJ_CAP + 1 - k = (REJ_CAP + 1 - (k + 1)) + 1 by omega, mem_Pats_cons, memoB_eq]
              exact ⟨hB, hok, hβ⟩

/-- The trial queries of message `msg`, in trial order. -/
noncomputable def qsm (glo : Dlo sk → BitVec 256) (msg : Message) : List (Dm sk) :=
  (List.range' 0 M_FTS).pmap (fun c hc => (⟨wireHMsg (rAt (rFix sk glo msg) c) msg, memDm sk glo msg hc⟩ : Dm sk))
    (fun c hc => by have := List.mem_range'_1.mp hc; omega)

theorem qsm_nodup (glo : Dlo sk → BitVec 256) (msg : Message) : (qsm sk glo msg).Nodup := by
  unfold qsm
  refine List.Nodup.pmap ?_ List.nodup_range'
  intro a ha b hb hab
  have hq := congrArg Subtype.val hab
  dsimp only at hq
  exact rAt_inj (lt_of_lt_of_le ha M_FTS_le27) (lt_of_lt_of_le hb M_FTS_le27) (wireHMsg_inj hq).1

theorem qsm_map (glo : Dlo sk → BitVec 256) (gm : Dm sk → BitVec 256) (gw : Dw sk → BitVec 256) (msg : Message) :
    (qsm sk glo msg).map gm =
      (List.range' 0 M_FTS).map (fun c => hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg)) := by
  unfold qsm
  rw [List.map_pmap]
  exact pmap_eq_map_of (p := fun c => c < M_FTS) _ (fun c => hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg))
    (fun (c : Nat) (hc : c < M_FTS) =>
      (hOf_m sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg) (memDm sk glo msg hc)).symm) _ _

attribute [irreducible] qsm

/-- The cap event of message `msg`: a valid 15-block pattern is hit before the first good answer. -/
def CapEv (glo : Dlo sk → BitVec 256) (msg : Message) (gm : Dm sk → BitVec 256) (gw : Dw sk → BitVec 256) : Prop :=
  ∃ β ∈ Pats MemoPR.empty (REJ_CAP + 1), EB (DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw))
    (β.map (fun b => DecPos (l3CarryFn (l3Fix sk glo)) (hitPos sk glo gw b))) ((qsm sk glo msg).map gm)

/-- A failed ideal signer on some message: that message has no good trial answer, or its cap event holds. -/
theorem fail_cases (glo : Dlo sk → BitVec 256) (gm : Dm sk → BitVec 256)
    (gw : Dw sk → BitVec 256)
    (hf : ∃ msg, evalWithAnswerFn (hOf sk glo gm gw) (signIdeal (sk.key, msg)) = none) :
    ∃ msg, (∀ q ∈ Smsg sk glo msg, BadM sk glo gw (gm q)) ∨ CapEv sk glo msg gm gw := by
  obtain ⟨msg, hsome⟩ := hf
  refine ⟨msg, ?_⟩
  have hloop := signIdeal_loop_none (hOf sk glo gm gw) sk.key msg hsome
  have hr : rOfAns (hOf sk glo gm gw (wirePrfMsg (skPrfOf sk.key) msg)) = rFix sk glo msg := by
    rw [hOf_tag_lt3 sk glo gm gw _ (by rw [queryTag_wirePrfMsg]; decide)]; rfl
  rw [hr, buildL3CacheM_hOf sk glo gm gw] at hloop
  rcases cap_link sk glo gm gw msg M_FTS 0 MemoPR.empty 0 (memoSound_empty _ _) (Nat.zero_le _) hloop with
    hall | ⟨β, hβ, hE⟩
  · left
    intro q hq
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := Finset.mem_image.mp hq
    have hc' : c < M_FTS := Finset.mem_range.mp hc
    apply badM_of_not_good
    rw [← hOf_m sk glo gm gw _ (memDm sk glo msg hc')]
    exact hall c (Nat.zero_le _) (by omega)
  · right
    unfold CapEv
    exact ⟨β, hβ, by rw [qsm_map sk glo gm gw msg]; exact hE⟩

open Classical in
/-- **Fixed structure answers**: the failing `(H_msg, H_wots)` tables are at most a `FAILURE` fraction. -/
theorem fiber_bound (glo : Dlo sk → BitVec 256) :
    (Fintype.card {p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) //
        ∃ msg, evalWithAnswerFn (hOf sk glo p.1 p.2) (signIdeal (sk.key, msg)) = none} : ENNReal) ≤
      tailT * ((Fintype.card (Dm sk → BitVec 256) : ENNReal) * (Fintype.card (Dw sk → BitVec 256) : ENNReal)) := by
  set A := Fintype.card (Dm sk → BitVec 256) with hA
  set Bw := Fintype.card (Dw sk → BitVec 256) with hBw
  set G0inv : ENNReal := ((POS_LIMIT - POS_LIMIT / 4 : Nat) : ENNReal)⁻¹ with hG0inv
  let NG : Message → Finset ((Dm sk → BitVec 256) × (Dw sk → BitVec 256)) := fun msg =>
    Finset.univ.filter fun p => ¬ ConcBad sk glo p.2 ∧ ∀ q ∈ Smsg sk glo msg, BadM sk glo p.2 (p.1 q)
  let CP : Message → Finset ((Dm sk → BitVec 256) × (Dw sk → BitVec 256)) := fun msg =>
    Finset.univ.filter fun p => ¬ ConcBad sk glo p.2 ∧ CapEv sk glo msg p.1 p.2
  have hsub : (Finset.univ.filter fun p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) =>
      ∃ msg, evalWithAnswerFn (hOf sk glo p.1 p.2) (signIdeal (sk.key, msg)) = none) ⊆
      (Finset.univ.filter fun p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) => ConcBad sk glo p.2) ∪
      (Finset.univ : Finset Message).biUnion (fun msg => NG msg ∪ CP msg) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    by_cases hc : ConcBad sk glo p.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    · obtain ⟨msg, hmsg⟩ := fail_cases sk glo p.1 p.2 hp.2
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨msg, Finset.mem_univ _, ?_⟩
      rcases hmsg with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, h2⟩)
  -- concentration part (per-prefix carry predicate, uniform fail rate = failMass (decodeHWotsTarget l 0))
  have hlayer : ∀ l, l < D_LAYERS →
      ((Finset.univ.filter fun gw : Dw sk → BitVec 256 => nL l / 16 ≤ (badSet sk glo gw l).card).card : ENNReal) ≤
        ENNReal.ofReal ((1 / 2) ^ 364) * Bw := by
    intro l hl
    have h := ratio_count_ge_dep (α := Dw sk) (nL l) (nL l / 16) (htMaxCtr l) (QB sk glo l)
      (fun x hx => QB_card sk glo hl hx) (QB_disj sk glo hl)
      (fun x => decodeHWotsTarget l (carryFix sk glo l (x * 2 ^ htBitOffset l)))
      (failMass (decodeHWotsTarget l 0))
      (fun x _ => le_of_eq (failMass_decodeHWotsTarget_eq_zero l _ (carryFix_lt sk glo l _)))
      (fun gw => badSet sk glo gw l)
      (fun gw x => by simp only [badSet, Finset.mem_filter, Finset.mem_range])
    exact le_trans h (mul_le_mul' (conc_tail hl) le_rfl)
  have hconcGw : ((Finset.univ.filter fun gw : Dw sk → BitVec 256 => ConcBad sk glo gw).card : ENNReal) ≤
      (D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 364) * Bw) := by
    have hU : (Finset.univ.filter fun gw : Dw sk → BitVec 256 => ConcBad sk glo gw) ⊆
        (Finset.range D_LAYERS).biUnion (fun l => Finset.univ.filter
          fun gw : Dw sk → BitVec 256 => nL l / 16 ≤ (badSet sk glo gw l).card) := by
      intro gw hg
      obtain ⟨l, hl, hc⟩ := (Finset.mem_filter.mp hg).2
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    calc ((Finset.univ.filter fun gw : Dw sk → BitVec 256 => ConcBad sk glo gw).card : ENNReal)
        ≤ (((Finset.range D_LAYERS).biUnion (fun l => Finset.univ.filter
            fun gw : Dw sk → BitVec 256 => nL l / 16 ≤ (badSet sk glo gw l).card)).card : ENNReal) := by
          exact_mod_cast Finset.card_le_card hU
      _ ≤ ∑ l ∈ Finset.range D_LAYERS, ((Finset.univ.filter
            fun gw : Dw sk → BitVec 256 => nL l / 16 ≤ (badSet sk glo gw l).card).card : ENNReal) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ Finset.range D_LAYERS, ENNReal.ofReal ((1 / 2) ^ 364) * Bw :=
          Finset.sum_le_sum fun l hl => hlayer l (Finset.mem_range.mp hl)
      _ = (D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 364) * Bw) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hconc : ((Finset.univ.filter fun p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) =>
      ConcBad sk glo p.2).card : ENNReal) ≤ A * ((D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 364) * Bw)) := by
    rw [card_filter_prod]
    have hterm : ∀ gw : Dw sk → BitVec 256,
        (Finset.univ.filter fun gm : Dm sk → BitVec 256 => ConcBad sk glo (gm, gw).2).card =
          if ConcBad sk glo gw then A else 0 := by
      intro gw
      by_cases h : ConcBad sk glo gw
      · simp [h, hA]
      · simp [h]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, Nat.cast_mul, mul_comm]
    exact mul_le_mul' le_rfl hconcGw
  -- no-good-trial part
  have hmsgPart : ∀ msg : Message, ((NG msg).card : ENNReal) ≤
      Bw * (A * ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) ^ M_FTS) := by
    intro msg
    show ((Finset.univ.filter fun p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) =>
      ¬ ConcBad sk glo p.2 ∧ ∀ q ∈ Smsg sk glo msg, BadM sk glo p.2 (p.1 q)).card : ENNReal) ≤ _
    rw [card_filter_prod, Nat.cast_sum]
    calc ∑ gw : Dw sk → BitVec 256, ((Finset.univ.filter fun gm : Dm sk → BitVec 256 =>
          ¬ ConcBad sk glo (gm, gw).2 ∧ ∀ q ∈ Smsg sk glo msg, BadM sk glo (gm, gw).2 ((gm, gw).1 q)).card : ENNReal)
        ≤ ∑ _gw : Dw sk → BitVec 256, A * ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) ^ M_FTS := by
          refine Finset.sum_le_sum fun gw _ => ?_
          by_cases hC : ConcBad sk glo gw
          · have : (Finset.univ.filter fun gm : Dm sk → BitVec 256 =>
                ¬ ConcBad sk glo (gm, gw).2 ∧ ∀ q ∈ Smsg sk glo msg, BadM sk glo (gm, gw).2 ((gm, gw).1 q)) = ∅ := by
              ext gm; simp [hC]
            rw [this, Finset.card_empty, Nat.cast_zero]; exact bot_le
          · have hfe : (Finset.univ.filter fun gm : Dm sk → BitVec 256 =>
                ¬ ConcBad sk glo (gm, gw).2 ∧ ∀ q ∈ Smsg sk glo msg, BadM sk glo (gm, gw).2 ((gm, gw).1 q)) =
                Finset.univ.filter fun gm : Dm sk → BitVec 256 => ∀ q ∈ Smsg sk glo msg, BadM sk glo gw (gm q) := by
              ext gm; simp [hC]
            rw [hfe, ← Fintype.card_subtype]
            have hr := ratio_fun_forall (Smsg sk glo msg) (BadM sk glo gw)
            rw [Smsg_card] at hr
            have hb := le_of_eq_of_le hr (pow_le_pow_left' (badM_fraction sk glo gw hC) M_FTS)
            rw [ENNReal.div_le_iff (card_fun_ne_zero _) (card_fun_ne_top _)] at hb
            rw [mul_comm]; exact hb
      _ = Bw * (A * ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) ^ M_FTS) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- cap part
  have hcapPart : ∀ msg : Message, ((CP msg).card : ENNReal) ≤
      G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) * (A * Bw) := by
    intro msg
    show ((Finset.univ.filter fun p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) =>
      ¬ ConcBad sk glo p.2 ∧ CapEv sk glo msg p.1 p.2).card : ENNReal) ≤ _
    rw [card_filter_prod, Nat.cast_sum]
    have hper : ∀ gw : Dw sk → BitVec 256, ((Finset.univ.filter fun gm : Dm sk → BitVec 256 =>
        ¬ ConcBad sk glo (gm, gw).2 ∧ CapEv sk glo msg (gm, gw).1 (gm, gw).2).card : ENNReal) ≤
        ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1),
          (if ∀ b ∈ β, blockBad sk glo gw b then (β.map (fun b => (bw b : ENNReal))).prod else 0) *
            (G0inv ^ (REJ_CAP + 1) * A) := by
      intro gw
      by_cases hC : ConcBad sk glo gw
      · have : (Finset.univ.filter fun gm : Dm sk → BitVec 256 =>
            ¬ ConcBad sk glo (gm, gw).2 ∧ CapEv sk glo msg (gm, gw).1 (gm, gw).2) = ∅ := by
          ext gm; simp [hC]
        rw [this, Finset.card_empty, Nat.cast_zero]; exact bot_le
      · have hsubβ : (Finset.univ.filter fun gm : Dm sk → BitVec 256 =>
            ¬ ConcBad sk glo (gm, gw).2 ∧ CapEv sk glo msg (gm, gw).1 (gm, gw).2) ⊆
            (Pats MemoPR.empty (REJ_CAP + 1)).biUnion (fun β => Finset.univ.filter fun gm : Dm sk → BitVec 256 =>
              EB (DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw)) (β.map (fun b => DecPos (l3CarryFn (l3Fix sk glo)) (hitPos sk glo gw b)))
                ((qsm sk glo msg).map gm)) := by
          intro gm hgm
          have hcap := (Finset.mem_filter.mp hgm).2.2
          unfold CapEv at hcap
          obtain ⟨β, hβ, hE⟩ := hcap
          exact Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
        refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card hsubβ).trans Finset.card_biUnion_le)) ?_
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun β hβ => ?_
        obtain ⟨hlen, hβB⟩ := Pats_props _ _ β hβ
        rw [← Fintype.card_subtype]
        have hEB := card_EB_le (α := Dm sk) (DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw)) (card_good_ne_zero sk glo gw hC)
          (qsm sk glo msg) (qsm_nodup sk glo msg) (β.map (fun b => DecPos (l3CarryFn (l3Fix sk glo)) (hitPos sk glo gw b)))
          (fun A' hA' u hu hg => by
            obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hA'
            obtain ⟨gd, hd, _, hf⟩ := hu
            obtain ⟨gd', hd', hgood⟩ := hg
            rw [hd] at hd'; cases hd'
            exact hgood b.1 (mem_Blocks.mp (hβB b hbm)).1 hf)
        rw [List.map_map] at hEB
        refine hEB.trans ?_
        have hprod := prod_ite_le' (blockBad sk glo gw) (fun b => (bw b : ENNReal))
          ((fun A' => (Fintype.card {u : BitVec 256 // A' u} : ENNReal) /
            (Fintype.card {u : BitVec 256 // DecPos (l3CarryFn (l3Fix sk glo)) (goodPos sk glo gw) u} : ENNReal)) ∘
              (fun b => DecPos (l3CarryFn (l3Fix sk glo)) (hitPos sk glo gw b))) G0inv β (REJ_CAP + 1) hlen
          (fun b hb => rr_le sk glo gw hC b (hβB b hb))
        calc _ ≤ ((if ∀ b ∈ β, blockBad sk glo gw b then (β.map (fun b => (bw b : ENNReal))).prod else 0) *
              G0inv ^ (REJ_CAP + 1)) * A := mul_le_mul' hprod le_rfl
          _ = _ := by ring
    calc ∑ gw : Dw sk → BitVec 256, ((Finset.univ.filter fun gm : Dm sk → BitVec 256 =>
          ¬ ConcBad sk glo (gm, gw).2 ∧ CapEv sk glo msg (gm, gw).1 (gm, gw).2).card : ENNReal)
        ≤ ∑ gw : Dw sk → BitVec 256, ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1),
          (if ∀ b ∈ β, blockBad sk glo gw b then (β.map (fun b => (bw b : ENNReal))).prod else 0) *
            (G0inv ^ (REJ_CAP + 1) * A) := Finset.sum_le_sum fun gw _ => hper gw
      _ = ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1), (β.map (fun b => (bw b : ENNReal))).prod *
            (G0inv ^ (REJ_CAP + 1) * A) *
              (Fintype.card {gw : Dw sk → BitVec 256 // ∀ b ∈ β, blockBad sk glo gw b} : ENNReal) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          simp_rw [ite_mul, zero_mul]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            Fintype.card_subtype]
          ring
      _ ≤ ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1), (β.map (fun b => (bw b : ENNReal))).prod *
            (G0inv ^ (REJ_CAP + 1) * A) * ((∏ b ∈ β.toFinset, qq b.1) * Bw) := by
          refine Finset.sum_le_sum fun β hβ => ?_
          exact mul_le_mul' le_rfl (card_gw_allBad sk glo β (Pats_props _ _ β hβ).2)
      _ = G0inv ^ (REJ_CAP + 1) * (A * Bw) * ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1),
            (β.map (fun b => (bw b : ENNReal))).prod * qpow ∅ β := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [qpow_eq β ∅, Finset.sdiff_empty]
          ring
      _ ≤ G0inv ^ (REJ_CAP + 1) * (A * Bw) * (Ncap (REJ_CAP + 1) 0 : ENNReal) := by
          gcongr
          exact patsum_le (REJ_CAP + 1) MemoPR.empty ∅ 0 (by simp) (by simp) (by simp)
            (by simp [WD, REJ_CAP])
      _ = G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) * (A * Bw) := by ring
  -- assemble
  have hcardMsg : ((Finset.univ : Finset Message).card : ENNReal) = 2 ^ 256 := by
    rw [Finset.card_univ, card_bitVec_any]; norm_num
  rw [Fintype.card_subtype]
  calc ((Finset.univ.filter fun p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) =>
        ∃ msg, evalWithAnswerFn (hOf sk glo p.1 p.2) (signIdeal (sk.key, msg)) = none).card : ENNReal)
      ≤ ((Finset.univ.filter fun p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) => ConcBad sk glo p.2).card : ENNReal) +
        ∑ msg : Message, (((NG msg).card : ENNReal) + ((CP msg).card : ENNReal)) := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le
          (Finset.univ.filter fun p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) => ConcBad sk glo p.2)
          ((Finset.univ : Finset Message).biUnion (fun msg => NG msg ∪ CP msg))
        have h3 := Finset.card_biUnion_le (s := (Finset.univ : Finset Message)) (t := fun msg => NG msg ∪ CP msg)
        have h4 : ∑ msg : Message, (NG msg ∪ CP msg).card ≤ ∑ msg : Message, ((NG msg).card + (CP msg).card) :=
          Finset.sum_le_sum fun msg _ => Finset.card_union_le _ _
        have h5 := h1.trans (h2.trans (Nat.add_le_add_left (h3.trans h4) _))
        calc _ ≤ ((((Finset.univ.filter fun p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) =>
              ConcBad sk glo p.2).card + ∑ msg : Message, ((NG msg).card + (CP msg).card) : Nat)) : ENNReal) := by
              exact_mod_cast h5
          _ = _ := by simp only [Nat.cast_add, Nat.cast_sum]
    _ ≤ A * ((D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 364) * Bw)) +
        ∑ _msg : Message, (Bw * (A * ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) ^ M_FTS) +
          G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) * (A * Bw)) :=
        add_le_add hconc (Finset.sum_le_sum fun msg _ => add_le_add (hmsgPart msg) (hcapPart msg))
    _ = ((D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 364) +
          (2 : ENNReal) ^ 256 * ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) ^ M_FTS +
          (2 : ENNReal) ^ 256 * (G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal))) * (A * Bw) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardMsg]; ring
    _ ≤ ((D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 364) + ENNReal.ofReal ((1 / 2) ^ 150) +
          ENNReal.ofReal ((1 / 2) ^ 129)) * (A * Bw) := by
        gcongr
        · exact msg_tail
        · exact cap_tail
    _ = tailT * (A * Bw) := rfl

end Eager2

open Classical in
/-- `fiber_bound` with `Nat.card` (no decidability instance in the statement). -/
theorem fiber_bound_natCard (sk : SkD) (glo : Dlo sk → BitVec 256) :
    (Nat.card {p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) //
        ∃ msg, evalWithAnswerFn (hOf sk glo p.1 p.2) (signIdeal (sk.key, msg)) = none} : ENNReal) ≤
      tailT * (Nat.card ((Dm sk → BitVec 256) × (Dw sk → BitVec 256)) : ENNReal) := by
  have h := fiber_bound sk glo
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod, Nat.cast_mul]
  convert h

end ShrincsGolfCandidate.Bgs4.Budgets.Gen
