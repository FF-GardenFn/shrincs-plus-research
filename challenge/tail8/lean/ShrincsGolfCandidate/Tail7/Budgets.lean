import ShrincsGolfCandidate.Tail7.Scheme
import ShrincsGolfCandidate.Bgs4.BudgetsSignMain
import ShrincsGolfCandidate.Bgs4.Security.WaveD.SiteMass2899

/-!
# Tail7: compression budgets of key generation and signing (package B, budgets)

The contract's `CompressionBudgets` for the Tail7 submission `⟨sizes7, layout, image⟩`, under the
machine refinement hypothesis `CompRefines7` alone (the images spend exactly `compBlocks` of
`idealProgram7`). Key generation can now fail (search cap), so its budget is an expectation, not a
pointwise bound; signing is the parent's moment with the search inserted.

* §1 wire facts: the three frames of a trial are distinct, each family is injective; word 1 (the tree word)
  of every query of the parent's top-tree build is `0`, so a handle query with counter `c ≥ 1` is fresh.
* §2 cache counting: `cnt F c` counts the cached points of an injective node family; one oracle step adds at
  most one, a run of `B` blocks at most `B` (`cnt_roRun_le`).
* §3 masses: `Pr[f7 (merkleNodeOf y) = f7 t] = 1/256` exactly (`prob_hit`; `f7` = node bits `88..95`), and a
  uniform answer's `merkleNodeOf` (radix `130·2^120`, low `120` answer bits kept verbatim) lands on a cached
  point of a family with probability `≤ cnt / 2^120` (`prob_cached_le`).
* §4 the trial loop: `V_matchLoop_le` (counters `c ≥ 1`, every first query fresh) and
  `V_matchLoop_zero_le` (counter `0` charged in the worst case), for any continuation bounded by `K`, any
  potential `W ≥ K` with `z³ (K/256 + 255/256 W + 2 ε W) ≤ W`, `ε = M / 2^120`.
* §5 numerics, §6 the two programs (`V_keygenIdeal7_le`, `V_signIdeal7_le`), §7 the contract statement
  (`compressionBudgets7`).
-/

namespace ShrincsGolfCandidate.Tail7.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Budgets
open ShrincsGolfCandidate.Bgs4.Security.WaveD
open ShrincsGolfCandidate.Tail7
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000

/-! ### 1. Wire facts -/

/-- Word 1 of a query: the tree word of a circuit frame, `word1` of a PRF frame. -/
def word1 (q : Query) : BitVec 64 := unpackWord q.2 1

theorem word1_mkQuery (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) :
    word1 (mkQuery b hb w) = w 1 :=
  query_word b hb w (by omega)

theorem word1_wireCircuit (b : Nat) (hb : 1 ≤ b) (kind layer w1 idx1 idx2 step : Nat) (ns : List Node) :
    word1 (wireCircuit b hb kind layer w1 idx1 idx2 step ns) = BitVec.ofNat 64 w1 := by
  unfold wireCircuit
  rw [word1_mkQuery]
  simp

theorem word1_wirePrf (isBgs : Bool) (layer w1 idx1 idx2 : Nat) (sk : BitVec 128) :
    word1 (wirePrf isBgs layer w1 idx1 idx2 sk) = BitVec.ofNat 64 w1 := by
  unfold wirePrf
  rw [word1_mkQuery]
  simp

theorem queryTag_wireH (layer tree idx h : Nat) (l r : Node) :
    queryTag (wireH layer tree idx h l r) = TAG_CIRCUIT := by
  unfold wireH; exact queryTag_wireCircuit _ _ _ _ _ _ _ _ _

theorem word1_wireH (layer tree idx h : Nat) (l r : Node) :
    word1 (wireH layer tree idx h l r) = BitVec.ofNat 64 tree := by
  unfold wireH; exact word1_wireCircuit _ _ _ _ _ _ _ _ _

theorem word1_q1_ne {c : Nat} (h1 : 1 ≤ c) (h2 : c < 2 ^ 64) (kl kr : Node) :
    word1 (wireH 3 c 7 5 kl kr) ≠ 0 := by
  rw [word1_wireH]
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at this
  simp at this
  omega

theorem wireH_inj {l1 l2 t1 t2 i1 i2 h1 h2 : Nat} {a1 b1 a2 b2 : Node}
    (hl1 : l1 < 16) (hl2 : l2 < 16) (ht1 : t1 < 2 ^ 64) (ht2 : t2 < 2 ^ 64)
    (hi1 : i1 < 4096) (hi2 : i2 < 4096) (hh1 : h1 < 32) (hh2 : h2 < 32)
    (h : wireH l1 t1 i1 h1 a1 b1 = wireH l2 t2 i2 h2 a2 b2) :
    l1 = l2 ∧ t1 = t2 ∧ i1 = i2 ∧ h1 = h2 ∧ a1 = a2 ∧ b1 = b2 := by
  unfold wireH at h
  obtain ⟨_, _, hl, ht, hi, hh, _, hns⟩ := wireCircuit_inj (b1 := 1) (b2 := 1) (k1 := KIND_H_HT)
    (k2 := KIND_H_HT) (s1 := 0) (s2 := 0) (ns1 := [a1, b1]) (ns2 := [a2, b2])
    (by unfold KIND_H_HT; omega) (by unfold KIND_H_HT; omega) hl1 hl2 ht1 ht2
    hi1 hi2 hh1 hh2 (by omega) (by omega) rfl (by show 2 ≤ 24; omega) (by show 2 + 2 * 2 ≤ 8 * 1; omega) h
  simp only [List.cons.injEq, and_true] at hns
  exact ⟨hl, ht, hi, hh, hns.1, hns.2⟩

theorem wireH_ne_idx {l1 l2 t1 t2 i1 i2 h1 h2 : Nat} {a1 b1 a2 b2 : Node}
    (hl1 : l1 < 16) (hl2 : l2 < 16) (ht1 : t1 < 2 ^ 64) (ht2 : t2 < 2 ^ 64)
    (hi1 : i1 < 4096) (hi2 : i2 < 4096) (hh1 : h1 < 32) (hh2 : h2 < 32) (hne : i1 ≠ i2) :
    wireH l1 t1 i1 h1 a1 b1 ≠ wireH l2 t2 i2 h2 a2 b2 :=
  fun h => hne (wireH_inj hl1 hl2 ht1 ht2 hi1 hi2 hh1 hh2 h).2.2.1

/-- The handle frame with counter `c` is not the frame of node `3` at height field `6`. -/
theorem q1_ne_q2 {c : Nat} (hc : c < 2 ^ 64) (kl kr s x : Node) :
    wireH 3 c 7 5 kl kr ≠ wireH 3 0 3 6 s x :=
  wireH_ne_idx (by norm_num) (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The handle frame with counter `c` is not the frame of the right root child. -/
theorem q1_ne_q3 {c : Nat} (hc : c < 2 ^ 64) (kl kr s x : Node) :
    wireH 3 c 7 5 kl kr ≠ wireH 3 0 1 7 s x :=
  wireH_ne_idx (by norm_num) (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem q2_ne_q3 (s x s' x' : Node) : wireH 3 0 3 6 s x ≠ wireH 3 0 1 7 s' x' :=
  wireH_ne_idx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem q1_ne_q1 {c c' : Nat} (hc : c < 2 ^ 64) (hc' : c' < 2 ^ 64) (hne : c ≠ c') (kl kr : Node) :
    wireH 3 c 7 5 kl kr ≠ wireH 3 c' 7 5 kl kr :=
  fun h => hne (wireH_inj (by norm_num) (by norm_num) hc hc' (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h).2.1

theorem q2_inj (s : Node) : Function.Injective (wireH 3 0 3 6 s) := fun _ _ h =>
  (wireH_inj (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h).2.2.2.2.2

theorem q3_inj (s : Node) : Function.Injective (wireH 3 0 1 7 s) := fun _ _ h =>
  (wireH_inj (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h).2.2.2.2.2

/-! #### Every query of the parent's top-tree build has tag `< 2` and tree word `0` -/

/-- Tag `< 2` and word 1 equal to `0`: the queries of the layer-3 tree (tree index `0`). -/
def P0 (q : Query) : Prop := queryTag q < 2 ∧ word1 q = 0

theorem P0_wireCircuit (b : Nat) (hb : 1 ≤ b) (kind layer idx1 idx2 step : Nat) (ns : List Node) :
    P0 (wireCircuit b hb kind layer 0 idx1 idx2 step ns) :=
  ⟨by rw [queryTag_wireCircuit]; decide, by rw [word1_wireCircuit]; rfl⟩

theorem P0_wirePrfHt (layer leaf p : Nat) (sk : BitVec 128) : P0 (wirePrfHt layer 0 leaf p sk) :=
  ⟨by rw [queryTag_wirePrfHt]; decide, by unfold wirePrfHt; rw [word1_wirePrf]; rfl⟩

theorem onlyP0_chainM (layer leaf chain : Nat) :
    ∀ steps start nd, OnlyQueries P0 (chainM layer 0 leaf chain start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [chainM]
  | succ steps ih =>
    intro start nd
    unfold chainM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery]; unfold wireF; exact P0_wireCircuit _ _ _ _ _ _ _ _
    · intro ans; exact ih (start + 1) (chainRed start ans)

theorem onlyP0_chainWithSave (layer leaf ci maxStep : Nat) (saveV : Option (Nat → Nat)) (s : Node) :
    OnlyQueries P0 (chainWithSave layer 0 leaf ci maxStep saveV s) := by
  unfold chainWithSave
  cases saveV with
  | none => exact onlyQueries_bind (onlyP0_chainM _ _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
  | some vf =>
    exact onlyQueries_bind (onlyP0_chainM _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyP0_chainM _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem onlyP0_leafM (skSeed : BitVec 128) (layer leaf : Nat) (saveV : Option (Nat → Nat)) :
    OnlyQueries P0 (leafM skSeed layer 0 leaf saveV) := by
  unfold leafM
  dsimp only
  have hgo : ∀ pair rem ends saved,
      OnlyQueries P0
        (leafM.goPairs skSeed layer 0 leaf saveV (htL layer) (htW layer - 1) pair rem ends saved) := by
    intro pair rem
    induction rem generalizing pair with
    | zero => intro _ _; simp [leafM.goPairs]
    | succ rem ih =>
      intro ends saved
      unfold leafM.goPairs
      apply onlyQueries_bind
      · rw [onlyQueries_hQuery]; exact P0_wirePrfHt _ _ _ _
      · intro ans
        apply onlyQueries_bind
        · exact onlyP0_chainWithSave _ _ _ _ _ _
        · intro r0
          rcases r0 with ⟨e0, sv0⟩
          by_cases hci : 2 * pair + 1 < htL layer
          · simp only [hci, ↓reduceIte]
            apply onlyQueries_bind
            · exact onlyP0_chainWithSave _ _ _ _ _ _
            · intro r1
              rcases r1 with ⟨e1, sv1⟩
              exact ih _ _ _
          · simp only [hci, ↓reduceIte]
            exact ih _ _ _
  apply onlyQueries_bind (hgo 0 _ _ _)
  intro res
  apply onlyQueries_bind
  · rw [onlyQueries_hQuery]; unfold wireWotsLeaf; exact P0_wireCircuit _ _ _ _ _ _ _ _
  · intro _; exact onlyQueries_pure _ _

theorem onlyP0_buildTreeCacheM (skSeed : BitVec 128) (layer : Nat) :
    ∀ height base, OnlyQueries P0 (buildTreeCacheM skSeed layer 0 height base) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold buildTreeCacheM
    split_ifs
    · exact onlyQueries_bind (onlyP0_leafM _ _ _ _) fun _ => onlyQueries_pure _ _
    · unfold padLeafM
      refine onlyQueries_bind (onlyQueries_bind ?_ fun _ => ?_) (fun _ => onlyQueries_pure _ _)
      · rw [onlyQueries_hQuery]; exact P0_wirePrfHt _ _ _ _
      · rw [onlyQueries_hQuery]; unfold wireWotsLeaf; exact P0_wireCircuit _ _ _ _ _ _ _ _
  | succ height ih =>
    intro base
    unfold buildTreeCacheM
    refine onlyQueries_bind (ih _) fun _ => onlyQueries_bind (ih _) fun _ =>
      onlyQueries_bind ?_ fun _ => onlyQueries_pure _ _
    rw [onlyQueries_hQuery]; unfold wireH; exact P0_wireCircuit _ _ _ _ _ _ _ _

theorem onlyP0_buildL3CacheM (skSeed : BitVec 128) : OnlyQueries P0 (buildL3CacheM skSeed) :=
  onlyP0_buildTreeCacheM skSeed 3 (htHeight 3) 0

/-! ### 2. Cache steps and counting -/

/-- One oracle step on `q` leaves the cache as it was or caches `q`. -/
def Ext (q : Query) (c c' : RCache) : Prop := c' = c ∨ ∃ u : BitVec 256, c' = c.cacheQuery q u

theorem ext_of_mem_support {q : Query} {c : RCache} {y : BitVec 256 × RCache}
    (hy : y ∈ support ((HashSpec.randomOracle q).run c)) : Ext q c y.2 := by
  rcases mem_support_ro q c y hy with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨y.1, h⟩

theorem Ext.apply_ne {q q' : Query} {c c' : RCache} (h : Ext q c c') (hne : q' ≠ q) : c' q' = c q' := by
  rcases h with rfl | ⟨u, rfl⟩
  · rfl
  · exact QueryCache.cacheQuery_of_ne c u hne

theorem Ext.inv {I : RCache → Prop}
    (hI : ∀ c q u, I c → queryTag q = TAG_CIRCUIT → I (c.cacheQuery q u))
    {q : Query} (hq : queryTag q = TAG_CIRCUIT) {c c' : RCache} (h : Ext q c c') (hc : I c) : I c' := by
  rcases h with rfl | ⟨u, rfl⟩
  · exact hc
  · exact hI c q u hc hq

/-- Number of points `x` whose query `F x` is cached in `c`. -/
noncomputable def cnt (F : Node → Query) (c : RCache) : Nat :=
  (Finset.univ.filter fun x : Node => (c (F x)).isSome = true).card

theorem cnt_empty (F : Node → Query) : cnt F ∅ = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  simp [QueryCache.empty_apply]

theorem cnt_cacheQuery_le (F : Node → Query) (hF : Function.Injective F) (c : RCache) (q : Query)
    (u : BitVec 256) : cnt F (c.cacheQuery q u) ≤ cnt F c + 1 := by
  classical
  unfold cnt
  have hsub : (Finset.univ.filter fun x : Node => ((c.cacheQuery q u) (F x)).isSome = true) ⊆
      (Finset.univ.filter fun x : Node => (c (F x)).isSome = true) ∪
        (Finset.univ.filter fun x : Node => F x = q) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    by_cases hq : F x = q
    · exact Or.inr hq
    · left; rwa [QueryCache.cacheQuery_of_ne c u hq] at hx
  have h1 : (Finset.univ.filter fun x : Node => F x = q).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hF (hx.trans hy.symm)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left h1 _

theorem cnt_cacheQuery_eq (F : Node → Query) (c : RCache) (q : Query) (u : BitVec 256)
    (hq : ∀ x, F x ≠ q) : cnt F (c.cacheQuery q u) = cnt F c := by
  unfold cnt
  exact congrArg Finset.card (Finset.filter_congr fun x _ => by
    rw [QueryCache.cacheQuery_of_ne c u (hq x)])

theorem Ext.cnt_le {F : Node → Query} (hF : Function.Injective F) {q : Query} {c c' : RCache}
    (h : Ext q c c') : cnt F c' ≤ cnt F c + 1 := by
  rcases h with rfl | ⟨u, rfl⟩
  · omega
  · exact cnt_cacheQuery_le F hF c q u

theorem Ext.cnt_eq {F : Node → Query} {q : Query} {c c' : RCache} (hq : ∀ x, F x ≠ q)
    (h : Ext q c c') : cnt F c' = cnt F c := by
  rcases h with rfl | ⟨u, rfl⟩
  · rfl
  · exact cnt_cacheQuery_eq F c q u hq

/-- Along a counted lazy-oracle run, a family's cached count grows by at most the blocks spent. -/
theorem cnt_roRun_count (F : Node → Query) (hF : Function.Injective F) {α : Type}
    (oa : OracleComp HashSpec α) :
    ∀ (c : RCache) (x : (α × Nat) × RCache), x ∈ support (roRun (countBlocks oa) c) →
      cnt F x.2 ≤ cnt F c + x.1.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c x hx
    simp only [countBlocks, countWith_pure, roRun_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; simp
  | query_bind q k ih =>
    intro c x hx
    change x ∈ support (roRun (countBlocks (hQuery q >>= k)) c) at hx
    have hcb : countBlocks (hQuery q >>= k) =
        hQuery q >>= fun a => (fun r => (r.1, q.blocks + r.2)) <$> countBlocks (k a) := by
      unfold countBlocks
      rw [countWith_bind, countWith_hQuery, bind_map_left]
    rw [hcb, roRun_bind, support_bind] at hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨y, hy, hx'⟩ := hx
    rw [roRun_map, support_map] at hx'
    obtain ⟨r, hr, rfl⟩ := hx'
    rw [roRun_hQuery] at hy
    have h1 := ih y.1 y.2 r hr
    have h2 := (ext_of_mem_support hy).cnt_le hF
    have h3 : 1 ≤ q.blocks := by unfold Query.blocks; omega
    simp only
    omega

/-- A run whose blocks are at most `B` on every oracle adds at most `B` cached points to a family. -/
theorem cnt_roRun_le (F : Node → Query) (hF : Function.Injective F) {α : Type}
    (oa : OracleComp HashSpec α) (B : Nat) (hB : ∀ h : Hash, compBlocks h oa ≤ B)
    (c : RCache) (x : α × RCache) (hx : x ∈ support (roRun oa c)) : cnt F x.2 ≤ cnt F c + B := by
  have h : roRun oa c = (fun p => (p.1.1, p.2)) <$> roRun (countBlocks oa) c := by
    conv_lhs => rw [← fst_countWith Query.blocks oa]
    rw [roRun_map]
    rfl
  rw [h, support_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have h1 := cnt_roRun_count F hF oa c p hp
  have hmem : ∃ cache', (p.1, cache') ∈
      support ((simulateQ HashSpec.randomOracle (countBlocks oa)).run c) := ⟨p.2, hp⟩
  obtain ⟨h, _, hh⟩ :=
    (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support (countBlocks oa) c p.1).mpr hmem
  have h2 : p.1.2 ≤ B := by
    have := hB h
    rw [← hh, evalWithAnswerFn_countBlocks]
    exact this
  simp only
  omega

/-! ### 3. Masses of a uniform answer -/

theorem toNat_extract' {w : Nat} (x : BitVec w) (s l : Nat) :
    (x.extractLsb' s l).toNat = x.toNat / 2 ^ s % 2 ^ l := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

/-- The agreed bits of a Merkle node are raw answer bits `88..95` (the node keeps answer bits `0..119`). -/
theorem f7_merkleNodeOf_toNat (y : BitVec 256) :
    (f7 (merkleNodeOf y)).toNat = y.toNat / 2 ^ 88 % 256 := by
  unfold f7
  rw [toNat_extract', merkleNodeOf_toNat, toNat_extract', toNat_extract']
  simp only [pow_zero, Nat.div_one]
  generalize y.toNat = n
  generalize n / 2 ^ 128 % 2 ^ 64 % 130 = H
  have e1 : n % 2 ^ 120 + H * 2 ^ 120 = n % 2 ^ 120 + (H * 2 ^ 32) * 2 ^ 88 := by ring
  rw [e1, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 88)]
  have e2 : H * 2 ^ 32 = (H * 2 ^ 24) * 2 ^ 8 := by ring
  rw [e2, Nat.add_mul_mod_self_right]
  rw [show (2 : ℕ) ^ 120 = 2 ^ 88 * 2 ^ 32 by norm_num, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 8 ∣ 2 ^ 32)]
  norm_num

theorem card_hit (T : Nat) (hT : T < 256) :
    ((Finset.range (2 ^ 256)).filter (fun n => n / 2 ^ 88 % 256 = T)).card = 2 ^ 248 := by
  have h1 := SiteMass.card_range_mul_filter (2 ^ 88) (fun _ => True) (fun m => m % 256 = T) (2 ^ 168)
  have h2 := SiteMass.card_range_mul_filter 256 (fun r => r = T) (fun _ => True) (2 ^ 160)
  rw [show (2 : ℕ) ^ 88 * 2 ^ 168 = 2 ^ 256 by norm_num] at h1
  rw [show (256 : ℕ) * 2 ^ 160 = 2 ^ 168 by norm_num] at h2
  simp only [true_and, and_true, SiteMass.card_true] at h1 h2
  rw [h1, h2, Finset.filter_eq' (Finset.range 256) T, if_pos (Finset.mem_range.mpr hT),
    Finset.card_singleton]
  norm_num

/-- A trial whose last query is fresh succeeds with probability exactly `1/256`. -/
theorem prob_hit (t : Node) :
    Pr[fun y : BitVec 256 => f7 (merkleNodeOf y) = f7 t | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ENNReal.ofReal (1 / 256) := by
  have hev : (fun y : BitVec 256 => f7 (merkleNodeOf y) = f7 t) =
      fun y : BitVec 256 => y.toNat / 2 ^ 88 % 256 = (f7 t).toNat := by
    funext y
    rw [← f7_merkleNodeOf_toNat]
    exact propext BitVec.toNat_inj.symm
  rw [hev]
  have h := SiteMass.probEvent_uniform_toNat 256 (fun n => n / 2 ^ 88 % 256 = (f7 t).toNat)
  have e : (((2 ^ 248 : ℕ) : ℝ) / ((2 ^ 256 : ℕ) : ℝ)) = 1 / 256 := by
    push_cast; rw [div_eq_div_iff (by positivity) (by positivity)]; norm_num
  rw [h, card_hit _ (lt_of_lt_of_le (f7 t).isLt (by norm_num)), Kernel.fr,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity), e]

theorem prob_miss (t : Node) :
    Pr[fun y : BitVec 256 => ¬ f7 (merkleNodeOf y) = f7 t | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ENNReal.ofReal (255 / 256) := by
  rw [probEvent_not_uniform, prob_hit, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

theorem card_mod_mem_le (T : Finset Nat) :
    ((Finset.range (2 ^ 256)).filter (fun n => n % 2 ^ 120 ∈ T)).card ≤ T.card * 2 ^ 136 := by
  rw [← Finset.card_range (2 ^ 136), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun n => (n % 2 ^ 120, n / 2 ^ 120))
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_range,
      Set.mem_ofPred_eq, Finset.mem_product] at hn ⊢
    refine ⟨hn.2, ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc n < 2 ^ 256 := hn.1
      _ = 2 ^ 136 * 2 ^ 120 := by norm_num
  · intro n _ m _ hnm
    simp only [Prod.mk.injEq] at hnm
    rw [← Nat.mod_add_div n (2 ^ 120), ← Nat.mod_add_div m (2 ^ 120), hnm.1, hnm.2]

/-- A uniform answer's Merkle node is a point of a family already cached with probability
    `≤ cnt / 2^120` (the node keeps answer bits `0..119`). -/
theorem prob_cached_le (F : Node → Query) (c : RCache) :
    Pr[fun a : BitVec 256 => (c (F (merkleNodeOf a))).isSome = true |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ ENNReal.ofReal ((cnt F c : ℝ) / 2 ^ 120) := by
  classical
  let X := Finset.univ.filter fun x : Node => (c (F x)).isSome = true
  let T : Finset Nat := X.image (fun x : Node => x.toNat % 2 ^ 120)
  refine (SiteMass.probEvent_uniform_toNat_le 256 (fun n => n % 2 ^ 120 ∈ T) _ ?_).trans ?_
  · intro a ha
    refine Finset.mem_image.mpr ⟨merkleNodeOf a, ?_, ?_⟩
    · simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]; exact ha
    · exact ((SiteMass.frac_red_fields 130 120 a (merkleNodeOf a) (merkleNodeOf_toNat a)).1).symm
  · have hT : T.card ≤ cnt F c := Finset.card_image_le
    have hcard := (card_mod_mem_le T).trans (Nat.mul_le_mul_right (2 ^ 136) hT)
    refine (Kernel.fr_le_fr (by positivity) (by positivity)
      (Nat.mul_le_mul_right (2 ^ 256) hcard)).trans (le_of_eq ?_)
    have e : (((cnt F c * 2 ^ 136 : ℕ) : ℝ) / ((2 ^ 256 : ℕ) : ℝ)) = (cnt F c : ℝ) / 2 ^ 120 := by
      push_cast; rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [Kernel.fr, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos (by positivity), e]

/-- `ε M = M / 2^120`. -/
noncomputable def epsM (M : Nat) : ℝ≥0∞ := ENNReal.ofReal ((M : ℝ) / 2 ^ 120)

theorem prob_cached_le_M (F : Node → Query) (c : RCache) (M : Nat) (h : cnt F c ≤ M) :
    Pr[fun a : BitVec 256 => (c (F (merkleNodeOf a))).isSome = true |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ epsM M :=
  (prob_cached_le F c).trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)))

/-! ### 4. The trial loop -/

theorem V_hQuery_le (z : ℝ≥0∞) (hz : 1 ≤ z) (q : Query) (c : RCache) : V z (hQuery q) c ≤ z ^ q.blocks :=
  V_of_compBlocks_le z hz (hQuery q) q.blocks (fun h => by rw [compBlocks_hQuery]) c

/-- One query, every outcome bounded by `b` (no freshness). -/
theorem V_query_worst (z : ℝ≥0∞) (hz : 1 ≤ z) {γ : Type} (q : Query) (c : RCache)
    (f : BitVec 256 → OracleComp HashSpec γ) (b : ℝ≥0∞)
    (hf : ∀ u c', Ext q c c' → V z (f u) c' ≤ b) :
    V z (hQuery q >>= f) c ≤ z ^ q.blocks * b := by
  refine (V_bind_le z (hQuery q) f c b fun x hx => ?_).trans
    (mul_le_mul' (V_hQuery_le z hz q c) le_rfl)
  rw [roRun_hQuery] at hx
  exact hf x.1 x.2 (ext_of_mem_support hx)

/-- One fresh query: the answer is uniform. -/
theorem V_query_fresh (z : ℝ≥0∞) {γ : Type} (q : Query) (c : RCache) (hc : c q = none)
    (f : BitVec 256 → OracleComp HashSpec γ) (P : BitVec 256 → Prop) [DecidablePred P] (x y : ℝ≥0∞)
    (hf : ∀ u, V z (f u) (c.cacheQuery q u) ≤ if P u then x else y) :
    V z (hQuery q >>= f) c ≤ z ^ q.blocks *
      (Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * x +
        Pr[fun u => ¬ P u | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * y) := by
  rw [V_query, expectedValue_ro_fresh q c hc]
  exact mul_le_mul' le_rfl (ev_ite_le P x y _ hf)

/-- The trial potential's first part: `K/256 + 255/256 · W` (a fresh last query decides the trial). -/
noncomputable def Aw (K W : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (1 / 256) * K + ENNReal.ofReal (255 / 256) * W

theorem Aw_le {K W : ℝ≥0∞} (h : K ≤ W) : Aw K W ≤ W := by
  unfold Aw
  calc ENNReal.ofReal (1 / 256) * K + ENNReal.ofReal (255 / 256) * W
      ≤ ENNReal.ofReal (1 / 256) * W + ENNReal.ofReal (255 / 256) * W := by gcongr
    _ = W := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

/-- Invariants carried from one trial to the next: what the continuation needs, the first queries of the
    later trials uncached, and the two counts within `M` with room for the remaining trials. -/
theorem chain_inv (InvK : RCache → Prop)
    (hInvK : ∀ c q u, InvK c → queryTag q = TAG_CIRCUIT → InvK (c.cacheQuery q u))
    (kl kr s6 s7 : Node) (M fuel c : Nat) (hcb : c + 1 + fuel ≤ 2 ^ 64)
    {cache c1 c2 c3 : RCache} {x x' : Node}
    (e1 : Ext (wireH 3 c 7 5 kl kr) cache c1) (e2 : Ext (wireH 3 0 3 6 s6 x) c1 c2)
    (e3 : Ext (wireH 3 0 1 7 s7 x') c2 c3) (hK : InvK cache)
    (hq1 : ∀ c', c + 1 ≤ c' → c' < c + 1 + fuel → cache (wireH 3 c' 7 5 kl kr) = none)
    (hc2 : cnt (wireH 3 0 3 6 s6) cache + (fuel + 1) ≤ M)
    (hc3 : cnt (wireH 3 0 1 7 s7) cache + (fuel + 1) ≤ M) :
    InvK c3 ∧ (∀ c', c + 1 ≤ c' → c' < c + 1 + fuel → c3 (wireH 3 c' 7 5 kl kr) = none) ∧
      cnt (wireH 3 0 3 6 s6) c3 + fuel ≤ M ∧ cnt (wireH 3 0 1 7 s7) c3 + fuel ≤ M := by
  have hc : c < 2 ^ 64 := by omega
  refine ⟨e3.inv hInvK (queryTag_wireH _ _ _ _ _ _) (e2.inv hInvK (queryTag_wireH _ _ _ _ _ _)
    (e1.inv hInvK (queryTag_wireH _ _ _ _ _ _) hK)), ?_, ?_, ?_⟩
  · intro c' h1 h2
    have hc' : c' < 2 ^ 64 := by omega
    rw [e3.apply_ne (q1_ne_q3 hc' _ _ _ _), e2.apply_ne (q1_ne_q2 hc' _ _ _ _),
      e1.apply_ne (q1_ne_q1 hc' hc (by omega) _ _)]
    exact hq1 c' h1 h2
  · have a1 := e1.cnt_eq (F := wireH 3 0 3 6 s6) (fun y => (q1_ne_q2 hc _ _ _ _).symm)
    have a2 := e2.cnt_le (q2_inj s6)
    have a3 := e3.cnt_eq (F := wireH 3 0 3 6 s6) (fun y => q2_ne_q3 _ _ _ _)
    omega
  · have a1 := e1.cnt_eq (F := wireH 3 0 1 7 s7) (fun y => (q1_ne_q3 hc _ _ _ _).symm)
    have a2 := e2.cnt_eq (F := wireH 3 0 1 7 s7) (fun y => (q2_ne_q3 _ _ _ _).symm)
    have a3 := e3.cnt_le (q3_inj s7)
    omega

/-- **The trial loop, counters `c ≥ 1`.** Every trial costs three blocks. Its first query is fresh (no
    earlier query has its tree word `c`); its second and third queries are fresh unless a uniform answer's
    Merkle node falls on one of at most `M` cached points (`ε = M/2^120` each); a fresh third query decides
    the trial with probability exactly `1/256`. For a continuation bounded by `K` and a potential `W ≥ K`
    with `z³ (K/256 + 255/256 W + 2 ε W) ≤ W`, the loop's moment is at most `W`, whatever the cache, as
    long as the cache invariants hold. -/
theorem V_matchLoop_le {β : Type} (kl kr s6 s7 xL : Node)
    (k : Option (BitVec 256 × BitVec 256 × BitVec 256) → OracleComp HashSpec β)
    (InvK : RCache → Prop)
    (hInvK : ∀ c q u, InvK c → queryTag q = TAG_CIRCUIT → InvK (c.cacheQuery q u))
    (z K W : ℝ≥0∞) (M : Nat) (hz : 1 ≤ z) (hKW : K ≤ W)
    (hk : ∀ r c, InvK c → V z (k r) c ≤ K)
    (hW : z ^ 3 * (Aw K W + 2 * epsM M * W) ≤ W) :
    ∀ fuel c (cache : RCache), 1 ≤ c → c + fuel ≤ 2 ^ 64 → InvK cache →
      (∀ c', c ≤ c' → c' < c + fuel → cache (wireH 3 c' 7 5 kl kr) = none) →
      cnt (wireH 3 0 3 6 s6) cache + fuel ≤ M → cnt (wireH 3 0 1 7 s7) cache + fuel ≤ M →
      V z (matchLoop kl kr s6 s7 xL fuel c >>= k) cache ≤ W := by
  have hAW : Aw K W ≤ W := Aw_le hKW
  intro fuel
  induction fuel with
  | zero =>
    intro c cache _ _ hK _ _ _
    simp only [matchLoop, pure_bind]
    exact (hk none cache hK).trans hKW
  | succ fuel ih =>
    intro c cache hc1 hcb hK hq1 hc2 hc3
    have hc64 : c < 2 ^ 64 := by omega
    -- the branch after the third answer
    have hbr : ∀ (a b : BitVec 256) (x x' : Node) (c1 c2 : RCache) (y : BitVec 256) (c3 : RCache),
        Ext (wireH 3 c 7 5 kl kr) cache c1 → Ext (wireH 3 0 3 6 s6 x) c1 c2 →
        Ext (wireH 3 0 1 7 s7 x') c2 c3 →
        V z ((if f7 (merkleNodeOf y) = f7 xL then pure (some (a, b, y))
          else matchLoop kl kr s6 s7 xL fuel (c + 1)) >>= k) c3 ≤
          (if f7 (merkleNodeOf y) = f7 xL then K else W) := by
      intro a b x x' c1 c2 y c3 e1 e2 e3
      obtain ⟨i1, i2, i3, i4⟩ := chain_inv InvK hInvK kl kr s6 s7 M fuel c (by omega) e1 e2 e3 hK
        (fun c' h1 h2 => hq1 c' (by omega) (by omega)) hc2 hc3
      split_ifs with hy
      · rw [pure_bind]; exact hk _ _ i1
      · exact ih (c + 1) c3 (by omega) (by omega) i1 i2 i3 i4
    -- the third query
    have hLy : ∀ (a b : BitVec 256) (x : Node) (c1 c2 : RCache),
        Ext (wireH 3 c 7 5 kl kr) cache c1 → Ext (wireH 3 0 3 6 s6 x) c1 c2 →
        V z (hQuery (wireH 3 0 1 7 s7 (merkleNodeOf b)) >>= fun y =>
          (if f7 (merkleNodeOf y) = f7 xL then pure (some (a, b, y))
            else matchLoop kl kr s6 s7 xL fuel (c + 1)) >>= k) c2 ≤
          z * (if (c2 (wireH 3 0 1 7 s7 (merkleNodeOf b))).isSome = true then W else Aw K W) := by
      intro a b x c1 c2 e1 e2
      split_ifs with hs
      · refine (V_query_worst z hz _ c2 _ W fun y c3 e3 =>
          (hbr a b x (merkleNodeOf b) c1 c2 y c3 e1 e2 e3).trans ?_).trans (le_of_eq ?_)
        · split_ifs
          · exact hKW
          · exact le_rfl
        · rw [blocks_wireH, pow_one]
      · have hnone : c2 (wireH 3 0 1 7 s7 (merkleNodeOf b)) = none :=
          Option.not_isSome_iff_eq_none.mp hs
        refine (V_query_fresh z _ c2 hnone _ (fun y => f7 (merkleNodeOf y) = f7 xL) K W
          (fun y => hbr a b x (merkleNodeOf b) c1 c2 y _ e1 e2 (Or.inr ⟨y, rfl⟩))).trans (le_of_eq ?_)
        rw [blocks_wireH, pow_one, prob_hit, prob_miss]
        rfl
    -- the second query
    have hLb : ∀ (a : BitVec 256) (c1 : RCache), Ext (wireH 3 c 7 5 kl kr) cache c1 →
        V z (hQuery (wireH 3 0 3 6 s6 (merkleNodeOf a)) >>= fun b =>
          hQuery (wireH 3 0 1 7 s7 (merkleNodeOf b)) >>= fun y =>
            (if f7 (merkleNodeOf y) = f7 xL then pure (some (a, b, y))
              else matchLoop kl kr s6 s7 xL fuel (c + 1)) >>= k) c1 ≤
          z ^ 2 * (if (c1 (wireH 3 0 3 6 s6 (merkleNodeOf a))).isSome = true then W
            else Aw K W + epsM M * W) := by
      intro a c1 e1
      have hcnt3 : cnt (wireH 3 0 1 7 s7) c1 ≤ M := by
        have := e1.cnt_eq (F := wireH 3 0 1 7 s7) (fun y => (q1_ne_q3 hc64 _ _ _ _).symm)
        omega
      split_ifs with hs
      · refine (V_query_worst z hz _ c1 _ (z * W) fun b c2 e2 =>
          (hLy a b (merkleNodeOf a) c1 c2 e1 e2).trans ?_).trans (le_of_eq ?_)
        · refine mul_le_mul' le_rfl ?_
          split_ifs
          · exact le_rfl
          · exact hAW
        · rw [blocks_wireH, pow_one]; ring
      · have hnone : c1 (wireH 3 0 3 6 s6 (merkleNodeOf a)) = none :=
          Option.not_isSome_iff_eq_none.mp hs
        refine (V_query_fresh z _ c1 hnone _
          (fun b => (c1 (wireH 3 0 1 7 s7 (merkleNodeOf b))).isSome = true) (z * W) (z * Aw K W)
          (fun b => ?_)).trans ?_
        · have h := hLy a b (merkleNodeOf a) c1 _ e1 (Or.inr ⟨b, rfl⟩)
          rw [QueryCache.cacheQuery_of_ne c1 b (q2_ne_q3 _ _ _ _).symm] at h
          by_cases hb : (c1 (wireH 3 0 1 7 s7 (merkleNodeOf b))).isSome = true
          · rw [if_pos hb] at h ⊢; exact h
          · rw [if_neg hb] at h ⊢; exact h
        · rw [blocks_wireH, pow_one]
          refine (mul_le_mul' le_rfl (add_le_add
            (mul_le_mul' (prob_cached_le_M (wireH 3 0 1 7 s7) c1 M hcnt3) le_rfl)
            (mul_le_mul' probEvent_le_one le_rfl))).trans (le_of_eq ?_)
          ring
    -- the first query (fresh)
    have hq1c : cache (wireH 3 c 7 5 kl kr) = none := hq1 c le_rfl (by omega)
    simp only [matchLoop, bind_assoc]
    refine (V_query_fresh z _ cache hq1c _
      (fun a => (cache (wireH 3 0 3 6 s6 (merkleNodeOf a))).isSome = true) (z ^ 2 * W)
      (z ^ 2 * (Aw K W + epsM M * W)) (fun a => ?_)).trans ?_
    · have h := hLb a _ (Or.inr ⟨a, rfl⟩)
      rw [QueryCache.cacheQuery_of_ne cache a (q1_ne_q2 hc64 _ _ _ _).symm] at h
      by_cases ha : (cache (wireH 3 0 3 6 s6 (merkleNodeOf a))).isSome = true
      · rw [if_pos ha] at h ⊢; exact h
      · rw [if_neg ha] at h ⊢; exact h
    · rw [blocks_wireH, pow_one]
      refine (mul_le_mul' le_rfl (add_le_add
        (mul_le_mul' (prob_cached_le_M (wireH 3 0 3 6 s6) cache M (by omega)) le_rfl)
        (mul_le_mul' probEvent_le_one le_rfl))).trans (le_of_eq_of_le ?_ hW)
      ring

/-- **The trial loop from counter `0`.** The first trial repeats queries of the cache build: it is charged
    its three blocks in the worst case, then the loop from counter `1` is bounded by `V_matchLoop_le`. -/
theorem V_matchLoop_zero_le {β : Type} (kl kr s6 s7 xL : Node)
    (k : Option (BitVec 256 × BitVec 256 × BitVec 256) → OracleComp HashSpec β)
    (InvK : RCache → Prop)
    (hInvK : ∀ c q u, InvK c → queryTag q = TAG_CIRCUIT → InvK (c.cacheQuery q u))
    (z K W : ℝ≥0∞) (M : Nat) (hz : 1 ≤ z) (hKW : K ≤ W)
    (hk : ∀ r c, InvK c → V z (k r) c ≤ K)
    (hW : z ^ 3 * (Aw K W + 2 * epsM M * W) ≤ W)
    (fuel : Nat) (cache : RCache) (hcb : fuel + 1 ≤ 2 ^ 64) (hK : InvK cache)
    (hq1 : ∀ c', 1 ≤ c' → c' < 1 + fuel → cache (wireH 3 c' 7 5 kl kr) = none)
    (hc2 : cnt (wireH 3 0 3 6 s6) cache + (fuel + 1) ≤ M)
    (hc3 : cnt (wireH 3 0 1 7 s7) cache + (fuel + 1) ≤ M) :
    V z (matchLoop kl kr s6 s7 xL (fuel + 1) 0 >>= k) cache ≤ z ^ 3 * W := by
  have hmain := V_matchLoop_le kl kr s6 s7 xL k InvK hInvK z K W M hz hKW hk hW
  simp only [matchLoop, bind_assoc]
  refine (V_query_worst z hz _ cache _ (z ^ 2 * W) fun a c1 e1 => ?_).trans (le_of_eq ?_)
  · refine (V_query_worst z hz _ c1 _ (z * W) fun b c2 e2 => ?_).trans (le_of_eq ?_)
    · refine (V_query_worst z hz _ c2 _ W fun y c3 e3 => ?_).trans (le_of_eq ?_)
      · obtain ⟨i1, i2, i3, i4⟩ := chain_inv InvK hInvK kl kr s6 s7 M fuel 0 (by omega) e1 e2 e3 hK
          (fun c' h1 h2 => hq1 c' (by omega) (by omega)) hc2 hc3
        split_ifs with hy
        · rw [pure_bind]; exact (hk _ _ i1).trans hKW
        · exact hmain fuel 1 c3 le_rfl (by omega) i1 i2 i3 i4
      · rw [blocks_wireH, pow_one]
    · rw [blocks_wireH, pow_one]; ring
  · rw [blocks_wireH, pow_one]; ring

/-- **The search** on a built top tree, from a cache that holds no first query of a counter `≥ 1` and at
    most `392,640` points of any injective family: moment `≤ z³ · W`. -/
theorem V_matchSearch_le {β : Type} (t : MerkleTree) (kk : Option MerkleTree → OracleComp HashSpec β)
    (InvK : RCache → Prop)
    (hInvK : ∀ c q u, InvK c → queryTag q = TAG_CIRCUIT → InvK (c.cacheQuery q u))
    (z K W : ℝ≥0∞) (hz : 1 ≤ z) (hKW : K ≤ W)
    (hW : z ^ 3 * (Aw K W + 2 * epsM 524288 * W) ≤ W)
    (hkk : ∀ r c, InvK c → V z (kk r) c ≤ K)
    (cache : RCache) (hK : InvK cache)
    (hfresh : ∀ q, queryTag q = TAG_CIRCUIT → word1 q ≠ 0 → cache q = none)
    (hcnt : ∀ F : Node → Query, Function.Injective F → cnt F cache ≤ 392640) :
    V z (matchSearch t >>= kk) cache ≤ z ^ 3 * W := by
  rcases hsp : spineOf t with _ | sp
  · simp only [matchSearch, hsp, pure_bind]
    exact (hkk none cache hK).trans (hKW.trans (le_mul_of_one_le_left' (one_le_pow₀ hz)))
  · simp only [matchSearch, hsp, bind_assoc]
    rw [show SEARCH_CAP = 28671 + 1 from rfl]
    refine V_matchLoop_zero_le sp.kl sp.kr sp.s6 sp.s7 sp.xL _ InvK hInvK z K W 524288 hz hKW ?_ hW
      28671 cache (by norm_num) hK ?_ ?_ ?_
    · intro r c hc
      rcases r with _ | ⟨a, b, y⟩
      · simp only [pure_bind]; exact hkk _ _ hc
      · simp only [pure_bind]; exact hkk _ _ hc
    · intro c' h1 h2
      exact hfresh _ (queryTag_wireH _ _ _ _ _ _)
        (word1_q1_ne h1 (lt_of_lt_of_le (by omega : c' < 28672) (by norm_num)) _ _)
    · have := hcnt _ (q2_inj sp.s6); omega
    · have := hcnt _ (q3_inj sp.s7); omega

/-! ### 5. Numerics -/

theorem rpow_two_ge (t : ℝ) (ht : 0 ≤ t) : 1 + t * 0.6931471803 ≤ (2 : ℝ) ^ t := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h1 := Real.add_one_le_exp (Real.log 2 * t)
  have h2 := Real.log_two_gt_d9
  nlinarith

theorem rpow_two_le (t : ℝ) (ht0 : 0 ≤ t) (ht : t * 0.6931471808 < 1) :
    (2 : ℝ) ^ t ≤ 1 / (1 - t * 0.6931471808) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hl := Real.log_two_lt_d9
  have hs1 : Real.log 2 * t ≤ t * 0.6931471808 := by nlinarith
  have hpos : 0 < 1 - t * 0.6931471808 := by linarith
  have he := Real.add_one_le_exp (-(Real.log 2 * t))
  have hexp : Real.exp (Real.log 2 * t) * Real.exp (-(Real.log 2 * t)) = 1 := by
    rw [← Real.exp_add]; simp
  have hes := Real.exp_pos (Real.log 2 * t)
  rw [le_div_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hs1 hes.le, mul_le_mul_of_nonneg_left he hes.le]

/-- Key-generation moment base `z_K = 2^(16 / BUDGET_KEYGEN)`. -/
noncomputable def zKey : ℝ≥0∞ := (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_KEYGEN)

theorem zKey_eq_ofReal : zKey = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_KEYGEN)) := by
  unfold zKey COMPRESSION_TAIL_PARAMETER
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp

theorem one_le_zKey : 1 ≤ zKey := by
  unfold zKey
  calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (0 : ℝ) := by simp
    _ ≤ (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_KEYGEN) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
          (by unfold COMPRESSION_TAIL_PARAMETER BUDGET_KEYGEN; positivity)

theorem zKey_pow (n : Nat) :
    zKey ^ n = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_KEYGEN * n)) := by
  rw [zKey_eq_ofReal, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]

/-- `z_K ≤ 1.0000281`. -/
noncomputable def xrK : ℝ := 10000281 / 10000000

theorem zKey_le : zKey ≤ ENNReal.ofReal xrK := by
  rw [zKey_eq_ofReal]
  apply ENNReal.ofReal_le_ofReal
  have hB : (BUDGET_KEYGEN : ℝ) = 395263 := by unfold BUDGET_KEYGEN; norm_num
  rw [hB]
  refine (rpow_two_le _ (by positivity) (by norm_num)).trans ?_
  unfold xrK; norm_num

/-- Key generation, numerically: `z_K^392642 · 1.0000281 · 1.023 ≤ 2^16` (exponent `15.8939 + 0.0328 = 15.9268`,
    margin `0.0732`). -/
theorem key_num :
    (2 : ℝ) ^ ((16 : ℝ) / BUDGET_KEYGEN * ((392642 : ℕ) : ℝ)) * (xrK * (1023 / 1000)) ≤ 2 ^ 16 := by
  have hB : (BUDGET_KEYGEN : ℝ) = 395263 := by unfold BUDGET_KEYGEN; norm_num
  rw [hB]
  have hsplit : (2 : ℝ) ^ ((16 : ℝ) / 395263 * ((392642 : ℕ) : ℝ)) *
      (2 : ℝ) ^ ((16 : ℝ) - (16 : ℝ) / 395263 * ((392642 : ℕ) : ℝ)) = 2 ^ 16 := by
    rw [← Real.rpow_add (by norm_num)]
    have e : (16 : ℝ) / 395263 * ((392642 : ℕ) : ℝ) +
        ((16 : ℝ) - (16 : ℝ) / 395263 * ((392642 : ℕ) : ℝ)) = ((16 : ℕ) : ℝ) := by
      push_cast; ring
    rw [e, Real.rpow_natCast]
  have hd : xrK * (1023 / 1000) ≤ (2 : ℝ) ^ ((16 : ℝ) - (16 : ℝ) / 395263 * ((392642 : ℕ) : ℝ)) := by
    refine le_trans ?_ (rpow_two_ge _ ?_)
    · unfold xrK; norm_num
    · norm_num
  calc (2 : ℝ) ^ ((16 : ℝ) / 395263 * ((392642 : ℕ) : ℝ)) * (xrK * (1023 / 1000))
      ≤ (2 : ℝ) ^ ((16 : ℝ) / 395263 * ((392642 : ℕ) : ℝ)) *
          (2 : ℝ) ^ ((16 : ℝ) - (16 : ℝ) / 395263 * ((392642 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = 2 ^ 16 := hsplit

/-- The fixed-point condition of the loop from real bounds: `z ≤ zr` and
    `zr³ (k/256 + 255/256 w + 2 ε w) ≤ w`, `ε = 524288 / 2^120`. -/
theorem hW_of_real (z : ℝ≥0∞) (zr k w : ℝ) (hz : z ≤ ENNReal.ofReal zr) (hzr : 0 ≤ zr)
    (hk : 0 ≤ k) (hw : 0 ≤ w)
    (hreal : zr ^ 3 * (1 / 256 * k + 255 / 256 * w + 2 * (((524288 : ℕ) : ℝ) / 2 ^ 120) * w) ≤ w) :
    z ^ 3 * (Aw (ENNReal.ofReal k) (ENNReal.ofReal w) + 2 * epsM 524288 * ENNReal.ofReal w) ≤
      ENNReal.ofReal w := by
  have hc : (0 : ℝ) ≤ ((524288 : ℕ) : ℝ) / 2 ^ 120 := by positivity
  have h1 : (0 : ℝ) ≤ 1 / 256 := by norm_num
  have h2 : (0 : ℝ) ≤ 255 / 256 := by norm_num
  have h4 : 0 ≤ 1 / 256 * k := mul_nonneg h1 hk
  have h5 : 0 ≤ 255 / 256 * w := mul_nonneg h2 hw
  have h6 : (0 : ℝ) ≤ 2 * (((524288 : ℕ) : ℝ) / 2 ^ 120) := mul_nonneg (by norm_num) hc
  have h7 : 0 ≤ 2 * (((524288 : ℕ) : ℝ) / 2 ^ 120) * w := mul_nonneg h6 hw
  have h8 : 0 ≤ 1 / 256 * k + 255 / 256 * w := add_nonneg h4 h5
  have e : ENNReal.ofReal (zr ^ 3 * (1 / 256 * k + 255 / 256 * w +
        2 * (((524288 : ℕ) : ℝ) / 2 ^ 120) * w)) =
      ENNReal.ofReal zr ^ 3 *
        (Aw (ENNReal.ofReal k) (ENNReal.ofReal w) + 2 * epsM 524288 * ENNReal.ofReal w) := by
    unfold Aw epsM
    rw [ENNReal.ofReal_mul (pow_nonneg hzr 3), ENNReal.ofReal_pow hzr, ENNReal.ofReal_add h8 h7,
      ENNReal.ofReal_add h4 h5, ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h6,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  calc z ^ 3 * (Aw (ENNReal.ofReal k) (ENNReal.ofReal w) + 2 * epsM 524288 * ENNReal.ofReal w)
      ≤ ENNReal.ofReal zr ^ 3 *
          (Aw (ENNReal.ofReal k) (ENNReal.ofReal w) + 2 * epsM 524288 * ENNReal.ofReal w) := by
        gcongr
    _ = _ := e.symm
    _ ≤ ENNReal.ofReal w := ENNReal.ofReal_le_ofReal hreal

/-- Key generation's loop potential: `K = 1.0000281` (one root hash), `W = 1.023 K` (a 3-block trial at
    probability `1/256` needs `W/K ≥ 1.02203`). -/
theorem hW_key : zKey ^ 3 * (Aw (ENNReal.ofReal xrK) (ENNReal.ofReal (xrK * (1023 / 1000))) +
    2 * epsM 524288 * ENNReal.ofReal (xrK * (1023 / 1000))) ≤ ENNReal.ofReal (xrK * (1023 / 1000)) :=
  hW_of_real zKey xrK _ _ zKey_le (by unfold xrK; norm_num) (by unfold xrK; norm_num)
    (by unfold xrK; norm_num) (by unfold xrK; norm_num)

/-- Signing's loop potential: `K = Ujt 0` (the parent's proven moment of the rest of signing),
    `W = 1.003 K` (the trial at probability `1/256` needs `W/K ≥ 1.00228`). -/
theorem hW_sign : zSign ^ 3 * (Aw (ENNReal.ofReal (Ujt 0)) (ENNReal.ofReal (Ujt 0 * (1003 / 1000))) +
    2 * epsM 524288 * ENNReal.ofReal (Ujt 0 * (1003 / 1000))) ≤ ENNReal.ofReal (Ujt 0 * (1003 / 1000)) :=
  hW_of_real zSign zrR _ _ zSign_le_zr (by unfold zrR; norm_num) (by simp only [Ujt]; norm_num)
    (by simp only [Ujt]; norm_num) (by simp only [zrR, Ujt]; norm_num)

/-- Signing, numerically: `zL3r · zrR³ · Ujt 0 · 1.003 ≤ 2^16` (about `64,659 = 2^15.9806`; the parent's
    `zL3r · Ujt 0` is `64,465 = 2^15.9762`). -/
theorem sign_num : zL3r * zrR ^ 3 * (Ujt 0 * (1003 / 1000)) ≤ 2 ^ 16 := by
  simp only [zL3r, zrR, Ujt]; norm_num

/-! ### 6. The two budgeted programs -/

/-- **Key-generation moment**: `E_RO[2^(16 N / BUDGET_KEYGEN)] ≤ 2^16` for `keygenIdeal7`, every key. -/
theorem V_keygenIdeal7_le (sk : SecretKey) : V zKey (keygenIdeal7 sk) ∅ ≤ (2 : ℝ≥0∞) ^ 16 := by
  unfold keygenIdeal7
  refine (V_bind_le zKey _ _ ∅ (zKey ^ 3 * ENNReal.ofReal (xrK * (1023 / 1000))) fun x hx => ?_).trans ?_
  · refine V_matchSearch_le x.1 _ (fun _ => True) (fun _ _ _ _ _ => trivial) zKey (ENNReal.ofReal xrK)
      (ENNReal.ofReal (xrK * (1023 / 1000))) one_le_zKey
      (ENNReal.ofReal_le_ofReal (by unfold xrK; norm_num)) hW_key ?_ x.2 trivial ?_ ?_
    · intro r c _
      rcases r with _ | t
      · simp only [V_pure]
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by unfold xrK; norm_num)
      · dsimp only
        refine (V_bind_le zKey _ _ c 1 (fun _ _ => by simp only [V_pure, le_refl])).trans ?_
        rw [mul_one]
        refine (V_hQuery_le zKey one_le_zKey _ c).trans ?_
        rw [blocks_wireH, pow_one]
        exact zKey_le
    · intro q _ hw
      exact roRun_preserves_fresh (onlyP0_buildL3CacheM _) (fun h => hw h.2) ∅ rfl x hx
    · intro F hF
      have := cnt_roRun_le F hF _ KEYGEN_PAD_BLOCKS (fun h => (compBlocks_buildL3CacheM h _).le) ∅ x hx
      rw [cnt_empty] at this
      unfold KEYGEN_PAD_BLOCKS at this
      omega
  · calc V zKey (buildL3CacheM (skSeedOf sk)) ∅ * (zKey ^ 3 * ENNReal.ofReal (xrK * (1023 / 1000)))
        ≤ zKey ^ KEYGEN_PAD_BLOCKS * (zKey ^ 3 * ENNReal.ofReal (xrK * (1023 / 1000))) :=
          mul_le_mul' (V_of_compBlocks_le zKey one_le_zKey _ _
            (fun h => (compBlocks_buildL3CacheM h _).le) ∅) le_rfl
      _ = zKey ^ 392642 * ENNReal.ofReal (xrK * (1023 / 1000)) := by
          rw [← mul_assoc, ← pow_add]; unfold KEYGEN_PAD_BLOCKS; norm_num
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_KEYGEN * ((392642 : ℕ) : ℝ)) *
            (xrK * (1023 / 1000))) := by
          rw [zKey_pow, ENNReal.ofReal_mul
            (p := (2 : ℝ) ^ ((16 : ℝ) / BUDGET_KEYGEN * ((392642 : ℕ) : ℝ))) (by positivity)]
      _ ≤ ENNReal.ofReal (2 ^ 16) := ENNReal.ofReal_le_ofReal key_num
      _ = (2 : ℝ≥0∞) ^ 16 := by rw [ENNReal.ofReal_pow (by norm_num)]; simp

/-- Cache invariant of the parent's signing loop (`loopInv_init_l3`): only tag-`< 2` and `PRF_msg` points
    are cached. The search caches tag-`0` points only, so it keeps it. -/
def InvS (c : RCache) : Prop := ∀ q, ¬ (queryTag q < 2 ∨ queryTag q = TAG_PRF_MSG) → c q = none

theorem invS_cacheQuery (c : RCache) (q : Query) (u : BitVec 256) (hc : InvS c)
    (hq : queryTag q = TAG_CIRCUIT) : InvS (c.cacheQuery q u) := by
  intro q' hq'
  have hne : q' ≠ q := fun e => hq' (Or.inl (by rw [e, hq]; decide))
  rw [QueryCache.cacheQuery_of_ne c u hne]
  exact hc q' hq'

/-- The parent's `loopInv_init_l3` (private there), restated. -/
theorem loopInv_init_l3' (r0 : RVal) (msg : Message) (c : RCache) (hc : InvS c) :
    LoopInv r0 msg c MemoPR.empty 0 0 where
  hmsg k _ _ := hc _ (by rw [queryTag_wireHMsg]; decide)
  hskip pos _ l _ _ q hq hne := absurd (hc q (by rw [queryTag_of_covL hq]; decide)) hne
  hdanger := by
    have : dangerSet c MemoPR.empty = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun pos hmem => ?_
      obtain ⟨_, _, l, _, q, hq, hne⟩ := mem_dangerSet.mp hmem
      exact hne (hc q (by rw [queryTag_of_covL hq]; decide))
    rw [this]; simp
  hmemo := by simp [MemoPR.empty]

/-- **Signing moment**: `E_RO[2^(16 N / BUDGET_SIGN)] ≤ 2^16` for `signIdeal7`, every key and message. -/
theorem V_signIdeal7_le (sk : SecretKey) (msg : Message) :
    V zSign (signIdeal7 (sk, msg)) ∅ ≤ (2 : ℝ≥0∞) ^ 16 := by
  unfold signIdeal7
  dsimp only
  have hprfOnly : OnlyQueries (fun q => queryTag q < 2 ∨ queryTag q = TAG_PRF_MSG)
      (hQuery (wirePrfMsg (skPrfOf sk) msg)) :=
    (onlyQueries_hQuery _ _).mpr (Or.inr (queryTag_wirePrfMsg _ _))
  have hprfMsg : OnlyQueries (fun q => queryTag q = TAG_PRF_MSG) (hQuery (wirePrfMsg (skPrfOf sk) msg)) :=
    (onlyQueries_hQuery _ _).mpr (queryTag_wirePrfMsg _ _)
  have hl3Only : OnlyQueries (fun q => queryTag q < 2 ∨ queryTag q = TAG_PRF_MSG)
      (buildL3CacheM (skSeedOf sk)) :=
    onlyQueries_mono (fun _ h => Or.inl h) (onlyQueries_buildL3CacheM (skSeedOf sk))
  have hU0 : 1 ≤ Ujt 0 := (levelOK_all 0 (by unfold JJ; omega)).2
  refine (V_bind_le zSign _ _ ∅
    (zSign ^ KEYGEN_PAD_BLOCKS * (zSign ^ 3 * ENNReal.ofReal (Ujt 0 * (1003 / 1000))))
    fun x hx => ?_).trans ?_
  · have hcx : InvS x.2 := fun q hq => roRun_preserves_fresh hprfOnly hq ∅ rfl x hx
    have hcx0 : ∀ q, queryTag q = TAG_CIRCUIT → x.2 q = none := fun q hq =>
      roRun_preserves_fresh hprfMsg (by rw [hq]; decide) ∅ rfl x hx
    have hcntx : ∀ F : Node → Query, Function.Injective F → cnt F x.2 ≤ 1 := fun F hF => by
      have := cnt_roRun_le F hF _ 1 (fun h => by rw [compBlocks_hQuery, blocks_wirePrfMsg]) ∅ x hx
      rw [cnt_empty] at this
      omega
    refine (V_bind_le zSign _ _ x.2 (zSign ^ 3 * ENNReal.ofReal (Ujt 0 * (1003 / 1000)))
      fun y hy => ?_).trans
      (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ KEYGEN_PAD_BLOCKS
        (fun h => (compBlocks_buildL3CacheM h _).le) x.2) le_rfl)
    refine V_matchSearch_le y.1 _ InvS invS_cacheQuery zSign (ENNReal.ofReal (Ujt 0))
      (ENNReal.ofReal (Ujt 0 * (1003 / 1000))) one_le_zSign
      (ENNReal.ofReal_le_ofReal (by linarith)) hW_sign ?_ y.2
      (fun q hq => roRun_preserves_fresh hl3Only hq x.2 (hcx q hq) y hy) ?_ ?_
    · intro r c hc
      rcases r with _ | l3Cache
      · simp only [V_pure]
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hU0
      · dsimp only
        refine (V_bind_le zSign _ _ c 1 fun z' _ => ?_).trans ?_
        · rcases z' with ⟨res, c'⟩
          dsimp only
          split <;> simp only [V_pure, le_refl]
        · rw [mul_one]
          have hW0 : Wpot M_FTS 0 = ENNReal.ofReal (Ujt 0) := by
            unfold Wpot; rw [if_pos (by unfold JJ; omega)]
          rw [← hW0]
          exact V_loop_bound (skSeedOf sk) _ msg l3Cache M_FTS 0 c MemoPR.empty 0 0
            (loopInv_init_l3' _ _ _ hc) (by omega)
    · intro q hq hw
      exact roRun_preserves_fresh (onlyP0_buildL3CacheM _) (fun h => hw h.2) x.2 (hcx0 q hq) y hy
    · intro F hF
      have h1 := cnt_roRun_le F hF _ KEYGEN_PAD_BLOCKS
        (fun h => (compBlocks_buildL3CacheM h _).le) x.2 y hy
      have h2 := hcntx F hF
      unfold KEYGEN_PAD_BLOCKS at h1
      omega
  · have hz3 : zSign ^ 3 ≤ ENNReal.ofReal (zrR ^ 3) := by
      rw [ENNReal.ofReal_pow (by unfold zrR; norm_num)]
      exact pow_le_pow_left₀ (by positivity) zSign_le_zr 3
    calc V zSign (hQuery (wirePrfMsg (skPrfOf sk) msg)) ∅ *
          (zSign ^ KEYGEN_PAD_BLOCKS * (zSign ^ 3 * ENNReal.ofReal (Ujt 0 * (1003 / 1000))))
        ≤ zSign ^ 1 * (zSign ^ KEYGEN_PAD_BLOCKS *
            (zSign ^ 3 * ENNReal.ofReal (Ujt 0 * (1003 / 1000)))) :=
          mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ 1
            (fun h => by rw [compBlocks_hQuery, blocks_wirePrfMsg]) ∅) le_rfl
      _ = zSign ^ (1 + KEYGEN_PAD_BLOCKS) * zSign ^ 3 * ENNReal.ofReal (Ujt 0 * (1003 / 1000)) := by
          rw [pow_add]; ring
      _ ≤ ENNReal.ofReal zL3r * ENNReal.ofReal (zrR ^ 3) * ENNReal.ofReal (Ujt 0 * (1003 / 1000)) :=
          mul_le_mul' (mul_le_mul' zL3_le hz3) le_rfl
      _ = ENNReal.ofReal (zL3r * zrR ^ 3 * (Ujt 0 * (1003 / 1000))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg zL3r_nonneg (by unfold zrR; norm_num)),
            ENNReal.ofReal_mul zL3r_nonneg]
      _ ≤ ENNReal.ofReal (2 ^ 16) := ENNReal.ofReal_le_ofReal sign_num
      _ = (2 : ℝ≥0∞) ^ 16 := by rw [ENNReal.ofReal_pow (by norm_num)]; simp

/-! ### 7. The contract statement -/

/-- The images spend exactly `compBlocks` of the Tail7 ideal programs (the machine package's obligation). -/
def CompRefines7 (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input sizes7 p),
    (evalWithAnswerFn h ((⟨sizes7, layout, image⟩ : Submission).run p input)).compressions =
      compBlocks h (idealProgram7 p input)

/-- The images return the Tail7 ideal programs' outputs (not needed by the budgets). -/
def OutputRefines7 (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input sizes7 p),
    (evalWithAnswerFn h ((⟨sizes7, layout, image⟩ : Submission).run p input)).output =
      evalWithAnswerFn h (idealProgram7 p input)

/-- The honest experiment charges key generation exactly its run's blocks, failed or not. -/
theorem honest_keygen_comp (sub : Submission) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .keygen =
      (evalWithAnswerFn h (sub.run .keygen sk)).compressions := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  cases hkgOut : kgRes.output with
  | none =>
    simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte]
  | some pk =>
    dsimp only
    rw [evalWithAnswerFn_bind]
    generalize evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    cases hsgOut : sgRes.output with
    | none =>
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte]
    | some sig =>
      dsimp only
      rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte]

/-- The honest experiment charges signing at most its run's blocks (`0` when key generation failed). -/
theorem honest_sign_comp_le (sub : Submission) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign ≤
      (evalWithAnswerFn h (sub.run .sign (sk, msg))).compressions := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  cases hkgOut : kgRes.output with
  | none =>
    simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, Nat.zero_le]
  | some pk =>
    dsimp only
    rw [evalWithAnswerFn_bind]
    generalize evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    cases hsgOut : sgRes.output with
    | none =>
      simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, le_refl]
    | some sig =>
      dsimp only
      rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, le_refl]

/-- An expectation under the lazy random oracle is the average over a uniform table on any finite
    superset of the footprint (from the parent's `hashEager`). -/
theorem ev_withRandomOracle_eq_table {α : Type} (p : OracleComp HashSpec α) (D : Finset Query)
    (hD : footprint p ⊆ D) (f : α → ℝ≥0∞) :
    expectedValue (withRandomOracle p) f =
      expectedValue (tableDraw D) (fun g => f (evalWithAnswerFn (extend D ∅ g) p)) := by
  have h1 : expectedValue (withRandomOracle p) f =
      expectedValue (do let g ← tableDraw D; pure (evalWithAnswerFn (extend D ∅ g) p)) f := by
    apply ev_congr
    intro x
    rw [probOutput_def, probOutput_def]
    unfold withRandomOracle
    rw [hashEager p D hD]
  rw [h1, ev_bind]
  simp only [ev_pure]

/-- Monotone form of the parent's `expectedValue_withRandomOracle_congr`. -/
theorem expectedValue_withRandomOracle_mono {α β : Type} (p : OracleComp HashSpec α)
    (q : OracleComp HashSpec β) (f : α → ℝ≥0∞) (g : β → ℝ≥0∞)
    (hle : ∀ h : Hash, f (evalWithAnswerFn h p) ≤ g (evalWithAnswerFn h q)) :
    expectedValue (withRandomOracle p) f ≤ expectedValue (withRandomOracle q) g := by
  classical
  rw [ev_withRandomOracle_eq_table p (footprint p ∪ footprint q) Finset.subset_union_left,
    ev_withRandomOracle_eq_table q (footprint p ∪ footprint q) Finset.subset_union_right]
  exact expectedValue_mono _ fun t => hle _

/-- **Compression budgets of Tail7** (`CompressionBudgets` of `⟨sizes7, layout, image⟩`) from the block
    refinement alone: key generation `E[2^(16 N / 395,263)] ≤ 2^16` although it may fail at the search cap;
    signing `E[2^(16 N / 3,744,996)] ≤ 2^16`. -/
theorem compressionBudgets7 (layout : Layout) (image : Program → Riscv.Image)
    (hcomp : CompRefines7 layout image) :
    (⟨sizes7, layout, image⟩ : Submission).CompressionBudgets := by
  intro sk program budget hbudget
  rw [ev_bind]
  apply expectedValue_le_of_le
  intro msg
  cases program with
  | verify => simp [Program.budget] at hbudget
  | keygen =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat,
        (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_KEYGEN) = zKey ^ n := by
      intro n
      unfold zKey
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    refine (expectedValue_withRandomOracle_mono _ (countBlocks (keygenIdeal7 sk))
      (fun r : HonestResult => zKey ^ (r.compressions .keygen)) (fun x => zKey ^ x.2) (fun h => ?_)).trans
      (le_of_eq_of_le ?_ (V_keygenIdeal7_le sk))
    · rw [evalWithAnswerFn_countBlocks]
      dsimp only
      rw [honest_keygen_comp, hcomp h .keygen sk]
      exact le_rfl
    · rw [withRandomOracle, StateT.run'_eq, ev_map]
      rfl
  | sign =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat,
        (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_SIGN) = zSign ^ n := by
      intro n
      unfold zSign
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    refine (expectedValue_withRandomOracle_mono _ (countBlocks (signIdeal7 (sk, msg)))
      (fun r : HonestResult => zSign ^ (r.compressions .sign)) (fun x => zSign ^ x.2) (fun h => ?_)).trans
      (le_of_eq_of_le ?_ (V_signIdeal7_le sk msg))
    · rw [evalWithAnswerFn_countBlocks]
      dsimp only
      exact pow_le_pow_right₀ one_le_zSign
        ((honest_sign_comp_le _ h sk msg).trans (le_of_eq (hcomp h .sign (sk, msg))))
    · rw [withRandomOracle, StateT.run'_eq, ev_map]
      rfl

end ShrincsGolfCandidate.Tail7.Budgets
