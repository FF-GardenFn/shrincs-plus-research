import ShrincsGolfCandidate.Tail7.Security.TailDef

/-!
# Tail7 security, package `Tail`: frames of the tail queries, and T1, T2, T3

The definitions (`tailComp`, `Omega`, the fixed-oracle reading `tailVal`) are in `TailDef.lean`.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Tail7
open scoped ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] footprint tableDraw extend

/-! ### 4. Header words of `wireH`, frames of the tail queries -/

-- Named `tl_…` because `StaticSwap.lean` states the same fact in another form under the plain name (lead, 2026-12-05).
theorem tl_packHdr0_toNat (t k l i j s h : Nat) :
    (packHdr0 t k l i j s h).toNat =
      t % 256 + (k % 16) * 256 + (l % 16) * 4096 + (i % 4096) * 65536 + (j % 32) * 268435456 +
        (s % 128) * 8589934592 + (h % 16777216) * 1099511627776 := by
  simp only [packHdr0, BitVec.toNat_ofNat, Nat.reducePow]
  omega

theorem wireH_word0 (l t i h : Nat) (a b : Node) :
    unpackWord (wireH l t i h a b).2 0 = packHdr0 TAG_CIRCUIT KIND_H_HT l i h 0 (hiMaskOf [a, b]) := by
  unfold wireH wireCircuit
  rw [query_word 1 (by decide) _ (by decide)]
  rfl

theorem wireH_word1 (l t i h : Nat) (a b : Node) :
    unpackWord (wireH l t i h a b).2 1 = BitVec.ofNat 64 t := by
  unfold wireH wireCircuit
  rw [query_word 1 (by decide) _ (by decide)]
  rfl

/-- Two equal `wireH` queries have equal node-index and height fields. -/
theorem wireH_fields_eq {l t i h l' t' i' h' : Nat} {a b a' b' : Node}
    (he : wireH l t i h a b = wireH l' t' i' h' a' b') :
    i % 4096 = i' % 4096 ∧ h % 32 = h' % 32 := by
  have h0 := congrArg (fun q : Query => (unpackWord q.2 0).toNat) he
  simp only [wireH_word0, tl_packHdr0_toNat, TAG_CIRCUIT, KIND_H_HT] at h0
  omega

/-- The tree word is read modulo `2 ^ 64`. -/
theorem wireH_tree_mod (l t i h : Nat) (a b : Node) :
    wireH l t i h a b = wireH l (t % 2 ^ 64) i h a b := by
  have e : BitVec.ofNat 64 t = BitVec.ofNat 64 (t % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    simp
  unfold wireH wireCircuit
  rw [e]

/-- A handle-shaped query with a nonzero tree word has no circuit frame (`htTreeBits 3 = 0`). -/
theorem frame_wireH_handle_none (j : Nat) (hj : j % 2 ^ 64 ≠ 0) (a b : Node) :
    frame (wireH 3 j 7 5 a b) = none := by
  have hW := tl_packHdr0_toNat TAG_CIRCUIT KIND_H_HT 3 7 5 0 (hiMaskOf [a, b])
  have e1 : ((packHdr0 TAG_CIRCUIT KIND_H_HT 3 7 5 0 (hiMaskOf [a, b])).toNat / 2 ^ 8) % 16 = 2 := by
    rw [hW]; simp only [TAG_CIRCUIT, KIND_H_HT, Nat.reducePow]; omega
  have e2 : ((packHdr0 TAG_CIRCUIT KIND_H_HT 3 7 5 0 (hiMaskOf [a, b])).toNat / 2 ^ 12) % 16 = 3 := by
    rw [hW]; simp only [TAG_CIRCUIT, KIND_H_HT, Nat.reducePow]; omega
  have e3 : ((packHdr0 TAG_CIRCUIT KIND_H_HT 3 7 5 0 (hiMaskOf [a, b])).toNat / 2 ^ 16) % 4096 = 7 := by
    rw [hW]; simp only [TAG_CIRCUIT, KIND_H_HT, Nat.reducePow]; omega
  have e4 : ((packHdr0 TAG_CIRCUIT KIND_H_HT 3 7 5 0 (hiMaskOf [a, b])).toNat / 2 ^ 28) % 32 = 5 := by
    rw [hW]; simp only [TAG_CIRCUIT, KIND_H_HT, Nat.reducePow]; omega
  have hj' : ¬ (j % 2 ^ 64 < 2 ^ htTreeBits 3) := by
    simp only [htTreeBits, pow_zero]; omega
  unfold frame
  dsimp only
  rw [wireH_word0, wireH_word1, BitVec.toNat_ofNat, e1, e2, e3, e4]
  unfold frameFromFields
  simp only [KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, show ¬ ((2 : Nat) = 0) by decide,
    show ¬ ((2 : Nat) = 1) by decide, ↓reduceIte, show (3 : Nat) < D_LAYERS by decide, ↓reduceDIte, hj']

theorem frame_wireH_sP (x z : Node) : frame (wireH 3 0 3 6 x z) = some (sP, [x, z]) :=
  frame_siteQuery sP [x, z] rfl

theorem frame_wireH_sXR (x z : Node) : frame (wireH 3 0 1 7 x z) = some (sXR, [x, z]) :=
  frame_siteQuery sXR [x, z] rfl

theorem frame_wireH_sHd (x z : Node) : frame (wireH 3 0 7 5 x z) = some (sHd, [x, z]) :=
  frame_siteQuery sHd [x, z] rfl

/-! ### 5. Which tail queries are answered from `v` -/

theorem canon_of_frame (v : CircuitVals) {r : Query} {s : Site} {xs : List Node}
    (hf : frame r = some (s, xs)) :
    canon v r = if xs = (parents s).map (labelNode v) then some (v.av s) else none := by
  unfold canon
  simp only [hf]

theorem canon_of_frame_none (v : CircuitVals) {r : Query} (hf : frame r = none) : canon v r = none := by
  unfold canon
  simp only [hf]

theorem frame_wireH_handle_zero {j : Nat} (hj : j % 2 ^ 64 = 0) (a b : Node) :
    frame (wireH 3 j 7 5 a b) = some (sHd, [a, b]) := by
  rw [wireH_tree_mod, hj]
  exact frame_wireH_sHd a b

theorem planted_hd_list (v : CircuitVals) :
    [(spineV v).kl, (spineV v).kr] = (parents sHd).map (labelNode v) := rfl

theorem planted_p_list (v : CircuitVals) :
    [(spineV v).s6, labelNode v (.inr sHd)] = (parents sP).map (labelNode v) := rfl

theorem planted_xr_list (v : CircuitVals) :
    [(spineV v).s7, labelNode v (.inr sP)] = (parents sXR).map (labelNode v) := rfl

/-- Candidate query 1 is answered from `v` exactly when its tree word is `0` modulo `2 ^ 64` (the parent's
    own handle query); for `1 ≤ j < 2 ^ 64` it always goes to the oracle. -/
theorem canon_q1 (v : CircuitVals) (j : Nat) :
    canon v (wireH 3 j 7 5 (spineV v).kl (spineV v).kr) =
      if j % 2 ^ 64 = 0 then some (v.av sHd) else none := by
  by_cases hj : j % 2 ^ 64 = 0
  · rw [if_pos hj, canon_of_frame v (frame_wireH_handle_zero hj _ _), if_pos (planted_hd_list v)]
  · rw [if_neg hj, canon_of_frame_none v (frame_wireH_handle_none j hj _ _)]

/-- Candidate query 2 is answered from `v` exactly when its right input is the planted handle node. -/
theorem canon_q2 (v : CircuitVals) (z : Node) :
    canon v (wireH 3 0 3 6 (spineV v).s6 z) =
      if z = labelNode v (.inr sHd) then some (v.av sP) else none := by
  rw [canon_of_frame v (frame_wireH_sP _ _)]
  by_cases hz : z = labelNode v (.inr sHd)
  · subst hz
    rw [if_pos (planted_p_list v), if_pos rfl]
  · rw [if_neg hz, if_neg]
    intro he
    exact hz (congrArg (fun l : List Node => l.getD 1 0) he)

/-- Candidate query 3 is answered from `v` exactly when its right input is the planted node of `sP`. -/
theorem canon_q3 (v : CircuitVals) (z : Node) :
    canon v (wireH 3 0 1 7 (spineV v).s7 z) =
      if z = labelNode v (.inr sP) then some (v.av sXR) else none := by
  rw [canon_of_frame v (frame_wireH_sXR _ _)]
  by_cases hz : z = labelNode v (.inr sP)
  · subst hz
    rw [if_pos (planted_xr_list v), if_pos rfl]
  · rw [if_neg hz, if_neg]
    intro he
    exact hz (congrArg (fun l : List Node => l.getD 1 0) he)

/-- The canonical query of the right root child is answered from `v`. -/
theorem canon_q3_planted (v : CircuitVals) :
    canon v (wireH 3 0 1 7 (spineV v).s7 (labelNode v (.inr sP))) = some (v.av sXR) := by
  rw [canon_of_frame v (frame_wireH_sXR _ _), if_pos (planted_xr_list v)]

/-! ### 6. Updating the fixed oracle at one point -/

theorem tans_update (v : CircuitVals) (h : Hash) (q : Query) (y : BitVec 256) (r : Query) :
    tans v (Function.update h q y) r = if r = q ∧ canon v r = none then y else tans v h r := by
  unfold tans
  cases hc : canon v r with
  | some a => simp
  | none =>
    by_cases hr : r = q
    · subst hr; simp
    · simp [hr]

theorem tans_of_canon {v : CircuitVals} {r : Query} {a : BitVec 256} (h : canon v r = some a) (hsh : Hash) :
    tans v hsh r = a := by
  unfold tans; rw [h]

theorem merkleNode_xR (v : CircuitVals) : merkleNodeOf (v.av sXR) = xRV v := rfl

theorem node_of_matchesSite_sP {v : CircuitVals} {y : BitVec 256} (hm : matchesSite v sP y) :
    merkleNodeOf y = labelNode v (.inr sP) := by
  unfold matchesSite at hm
  rw [if_neg sP_ne_top] at hm
  exact hm

theorem node_of_matchesSite_sXR {v : CircuitVals} {y : BitVec 256} (hm : matchesSite v sXR y) :
    merkleNodeOf y = xRV v := by
  unfold matchesSite at hm
  rw [if_neg sXR_ne_top] at hm
  exact hm

theorem q1_ne_q2 {j : Nat} {a b c d : Node} : wireH 3 j 7 5 a b ≠ wireH 3 0 3 6 c d := fun he => by
  have := (wireH_fields_eq he).1; omega

theorem q1_ne_q3 {j : Nat} {a b c d : Node} : wireH 3 j 7 5 a b ≠ wireH 3 0 1 7 c d := fun he => by
  have := (wireH_fields_eq he).1; omega

theorem q2_ne_q3 {a b c d : Node} : wireH 3 0 3 6 a b ≠ wireH 3 0 1 7 c d := fun he => by
  have := (wireH_fields_eq he).1; omega

/-- T2, pointwise: a point outside the three shapes does not change any candidate. -/
theorem trialVal_update_irrel (v : CircuitVals) (h : Hash) (q : Query) (y : BitVec 256) (j : Nat)
    (h1 : q ≠ wireH 3 j 7 5 (spineV v).kl (spineV v).kr)
    (h2 : ∀ z, q ≠ wireH 3 0 3 6 (spineV v).s6 z) (h3 : ∀ z, q ≠ wireH 3 0 1 7 (spineV v).s7 z) :
    trialVal v (Function.update h q y) j = trialVal v h j := by
  unfold trialVal
  rw [tans_update v h q y (wireH 3 j 7 5 _ _), if_neg (fun hc => h1 hc.1.symm)]
  rw [tans_update v h q y (wireH 3 0 3 6 _ _), if_neg (fun hc => h2 _ hc.1.symm)]
  rw [tans_update v h q y (wireH 3 0 1 7 _ _), if_neg (fun hc => h3 _ hc.1.symm)]

theorem loopVal_update_irrel (v : CircuitVals) (h : Hash) (q : Query) (y : BitVec 256)
    (h2 : ∀ z, q ≠ wireH 3 0 3 6 (spineV v).s6 z) (h3 : ∀ z, q ≠ wireH 3 0 1 7 (spineV v).s7 z) :
    ∀ n j, (∀ j', j ≤ j' → j' < j + n → q ≠ wireH 3 j' 7 5 (spineV v).kl (spineV v).kr) →
      loopVal v (Function.update h q y) n j = loopVal v h n j
  | 0, _, _ => rfl
  | n + 1, j, h1 => by
    simp only [loopVal]
    rw [trialVal_update_irrel v h q y j (h1 j le_rfl (by omega)) h2 h3,
      loopVal_update_irrel v h q y h2 h3 n (j + 1) (fun j' hj1 hj2 => h1 j' (by omega) (by omega))]

/-- T3, pointwise, at the handle's parent: a candidate that does not hit under the updated oracle has the
    same last answer under the original one. -/
theorem trialVal_update_q2 (v : CircuitVals) (h : Hash) (z : Node) (y : BitVec 256) (j : Nat)
    (hxr : f7 (xRV v) = f7 (spineV v).xL) (hm : merkleNodeOf y = labelNode v (.inr sP))
    (hnot : ¬ f7 (merkleNodeOf (trialVal v (Function.update h (wireH 3 0 3 6 (spineV v).s6 z) y) j)) =
      f7 (spineV v).xL) :
    trialVal v (Function.update h (wireH 3 0 3 6 (spineV v).s6 z) y) j = trialVal v h j := by
  unfold trialVal at hnot ⊢
  rw [tans_update v h _ y (wireH 3 j 7 5 _ _), if_neg (fun hc => q1_ne_q2 hc.1)] at hnot ⊢
  by_cases hq2 : wireH 3 0 3 6 (spineV v).s6
      (merkleNodeOf (tans v h (wireH 3 j 7 5 (spineV v).kl (spineV v).kr))) =
        wireH 3 0 3 6 (spineV v).s6 z ∧
      canon v (wireH 3 0 3 6 (spineV v).s6
        (merkleNodeOf (tans v h (wireH 3 j 7 5 (spineV v).kl (spineV v).kr)))) = none
  · exfalso
    rw [tans_update v h _ y (wireH 3 0 3 6 _ _), if_pos hq2, hm] at hnot
    have hc : canon v (wireH 3 0 1 7 (spineV v).s7 (labelNode v (.inr sP))) = some (v.av sXR) :=
      canon_q3_planted v
    rw [tans_of_canon hc, merkleNode_xR] at hnot
    exact hnot hxr
  · rw [tans_update v h _ y (wireH 3 0 3 6 _ _), if_neg hq2] at hnot ⊢
    rw [tans_update v h _ y (wireH 3 0 1 7 _ _), if_neg (fun hc => q2_ne_q3 hc.1.symm)]

/-- T3, pointwise, at the right root child. -/
theorem trialVal_update_q3 (v : CircuitVals) (h : Hash) (z : Node) (y : BitVec 256) (j : Nat)
    (hxr : f7 (xRV v) = f7 (spineV v).xL) (hm : merkleNodeOf y = xRV v)
    (hnot : ¬ f7 (merkleNodeOf (trialVal v (Function.update h (wireH 3 0 1 7 (spineV v).s7 z) y) j)) =
      f7 (spineV v).xL) :
    trialVal v (Function.update h (wireH 3 0 1 7 (spineV v).s7 z) y) j = trialVal v h j := by
  unfold trialVal at hnot ⊢
  rw [tans_update v h _ y (wireH 3 j 7 5 _ _), if_neg (fun hc => q1_ne_q3 hc.1)] at hnot ⊢
  rw [tans_update v h _ y (wireH 3 0 3 6 _ _), if_neg (fun hc => q2_ne_q3 hc.1)] at hnot ⊢
  rw [tans_update v h _ y (wireH 3 0 1 7 _ _)] at hnot ⊢
  split_ifs at hnot ⊢ with hq3
  · exfalso
    rw [hm] at hnot
    exact hnot hxr
  · rfl

theorem loopVal_update_q2 (v : CircuitVals) (h : Hash) (z : Node) (y : BitVec 256)
    (hxr : f7 (xRV v) = f7 (spineV v).xL) (hm : merkleNodeOf y = labelNode v (.inr sP)) :
    ∀ n j, loopVal v (Function.update h (wireH 3 0 3 6 (spineV v).s6 z) y) n j = true →
      loopVal v h n j = true
  | 0, _, _ => rfl
  | n + 1, j, hl => by
    simp only [loopVal] at hl ⊢
    split_ifs at hl with hhit
    rw [trialVal_update_q2 v h z y j hxr hm hhit] at hhit
    rw [if_neg hhit]
    exact loopVal_update_q2 v h z y hxr hm n (j + 1) hl

theorem loopVal_update_q3 (v : CircuitVals) (h : Hash) (z : Node) (y : BitVec 256)
    (hxr : f7 (xRV v) = f7 (spineV v).xL) (hm : merkleNodeOf y = xRV v) :
    ∀ n j, loopVal v (Function.update h (wireH 3 0 1 7 (spineV v).s7 z) y) n j = true →
      loopVal v h n j = true
  | 0, _, _ => rfl
  | n + 1, j, hl => by
    simp only [loopVal] at hl ⊢
    split_ifs at hl with hhit
    rw [trialVal_update_q3 v h z y j hxr hm hhit] at hhit
    rw [if_neg hhit]
    exact loopVal_update_q3 v h z y hxr hm n (j + 1) hl

/-! ### 7. `Omega` through the eager table, and T1, T2, T3 -/

theorem probOutput_of_evalSPMF_eq' {α : Type} {m₁ m₂ : ProbComp α} (h : 𝒮[m₁] = 𝒮[m₂]) (x : α) :
    Pr[= x | m₁] = Pr[= x | m₂] := by
  change (evalSPMF m₁).toPMF (some x) = (evalSPMF m₂).toPMF (some x)
  rw [h]

theorem extend_cacheQuery (D : Finset Query) (cache : QueryCache HashSpec) (g : D → BitVec 256)
    (q : Query) (y : BitVec 256) :
    extend D (cache.cacheQuery q y) g = Function.update (extend D cache g) q y := by
  funext r
  by_cases hr : r = q
  · subst hr; simp [extend, QueryCache.cacheQuery]
  · simp [extend, QueryCache.cacheQuery, Function.update_of_ne hr]

/-- `Omega` read through an eager table on any finite superset of the tail's footprint. -/
theorem omega_eager (c : Nat) (v : CircuitVals) (cache : QueryCache HashSpec) (D : Finset Query)
    (hD : footprint (tailComp c v) ⊆ D) :
    Omega c v cache = Pr[= true | tableDraw D >>= fun g => pure (tailVal c v (extend D cache g))] := by
  unfold Omega
  rw [probOutput_of_evalSPMF_eq' (shared_eager (tailComp c v) D hD cache)]
  simp only [simulateQ_fixed_tailComp]

/-- A pointwise implication between the fixed-oracle tails, at every oracle, lowers `Omega`. -/
theorem omega_update_le (c : Nat) (v : CircuitVals) (cache : QueryCache HashSpec) (q : Query)
    (y : BitVec 256)
    (himp : ∀ h : Hash, tailVal c v (Function.update h q y) = true → tailVal c v h = true) :
    Omega c v (cache.cacheQuery q y) ≤ Omega c v cache := by
  classical
  rw [omega_eager c v (cache.cacheQuery q y) (footprint (tailComp c v)) subset_rfl,
    omega_eager c v cache (footprint (tailComp c v)) subset_rfl]
  simp only [extend_cacheQuery]
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun g => mul_le_mul' le_rfl ?_
  have hi := himp (extend (footprint (tailComp c v)) cache g)
  cases h1 : tailVal c v (Function.update (extend (footprint (tailComp c v)) cache g) q y)
  · simp
  · rw [hi h1]

/-- **T1 (tower).** Sampling one uncached point of the lazy oracle earlier does not change `Omega`. -/
theorem omega_tower (c : Nat) (v : CircuitVals) (cache : QueryCache HashSpec) (q : Query)
    (hq : cache q = none) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => Omega c v (cache.cacheQuery q y)) =
      Omega c v cache := by
  classical
  let D : Finset Query := insert q (footprint (tailComp c v))
  let prog : OracleComp World Bool :=
    (liftM (World.query (.inr q)) : OracleComp World _) >>= fun _ => tailComp c v
  have hfp : footprint prog ⊆ D := by
    intro r hr
    rcases (mem_footprint_query_inr q (fun _ => tailComp c v) r).mp hr with h | ⟨_, hx⟩
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hx
  have hrun : (simulateQ shared prog).run' cache =
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        (simulateQ shared (tailComp c v)).run' (cache.cacheQuery q y) := by
    simp only [prog, simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    have hsh : (shared (.inr q)).run cache =
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, cache.cacheQuery q y) := by
      change (HashSpec.randomOracle q).run cache = _
      rw [randomOracle.run_eq, hq]
    rw [hsh, bind_assoc]
    simp only [pure_bind]
  have hfix : ∀ hsh : Hash, simulateQ (fixed hsh) prog = simulateQ (fixed hsh) (tailComp c v) := by
    intro hsh
    simp only [prog, simulateQ_bind, simulateQ_spec_query]
    change (pure (hsh q) >>= fun _ => simulateQ (fixed hsh) (tailComp c v)) = _
    rw [pure_bind]
  calc expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => Omega c v (cache.cacheQuery q y))
      = Pr[= true | (simulateQ shared prog).run' cache] := by
        rw [hrun, probOutput_bind_eq_tsum]
        simp only [expectedValue_def, Omega]
    _ = Pr[= true | tableDraw D >>= fun g => simulateQ (fixed (extend D cache g)) prog] :=
        probOutput_of_evalSPMF_eq' (shared_eager prog D hfp cache) true
    _ = Pr[= true | tableDraw D >>= fun g => simulateQ (fixed (extend D cache g)) (tailComp c v)] := by
        simp only [hfix]
    _ = Omega c v cache :=
        (probOutput_of_evalSPMF_eq' (shared_eager (tailComp c v) D (Finset.subset_insert _ _) cache)
          true).symm

/-- The three query shapes the tail can send to the oracle (for this `c` and `v`). -/
def TailShape (c : Nat) (v : CircuitVals) (q : Query) : Prop :=
  (∃ j, 1 ≤ j ∧ j ≤ c ∧ q = wireH 3 j 7 5 (spineV v).kl (spineV v).kr) ∨
  (∃ z, q = wireH 3 0 3 6 (spineV v).s6 z) ∨
  (∃ z, q = wireH 3 0 1 7 (spineV v).s7 z)

/-- **T2 (irrelevance).** A point that is none of the three tail shapes does not affect `Omega`. -/
theorem omega_irrel (c : Nat) (v : CircuitVals) (cache : QueryCache HashSpec) (q : Query)
    (y : BitVec 256) (hq : ¬ TailShape c v q) :
    Omega c v (cache.cacheQuery q y) = Omega c v cache := by
  have h1 : ∀ j', 1 ≤ j' → j' < 1 + c → q ≠ wireH 3 j' 7 5 (spineV v).kl (spineV v).kr :=
    fun j' hj1 hj2 he => hq (Or.inl ⟨j', hj1, by omega, he⟩)
  have h2 : ∀ z, q ≠ wireH 3 0 3 6 (spineV v).s6 z := fun z he => hq (Or.inr (Or.inl ⟨z, he⟩))
  have h3 : ∀ z, q ≠ wireH 3 0 1 7 (spineV v).s7 z := fun z he => hq (Or.inr (Or.inr ⟨z, he⟩))
  have heq : ∀ h : Hash, tailVal c v (Function.update h q y) = tailVal c v h := by
    intro h
    unfold tailVal
    split_ifs
    · exact loopVal_update_irrel v h q y h2 h3 c 1 h1
    · rfl
  refine le_antisymm (omega_update_le c v cache q y fun h hh => by rwa [heq] at hh) ?_
  classical
  rw [omega_eager c v (cache.cacheQuery q y) (footprint (tailComp c v)) subset_rfl,
    omega_eager c v cache (footprint (tailComp c v)) subset_rfl]
  simp only [extend_cacheQuery, heq]
  exact le_rfl

/-- **T3 (kill), handle's parent.** If the answer at a query of shape `wireH 3 0 3 6 s6 z` matches the planted
    site `htH 3 0 6 3`, the tail from the updated cache succeeds no more often. -/
theorem omega_kill_q2 (c : Nat) (v : CircuitVals) (cache : QueryCache HashSpec) (z : Node)
    (y : BitVec 256) (hm : matchesSite v sP y) :
    Omega c v (cache.cacheQuery (wireH 3 0 3 6 (spineV v).s6 z) y) ≤ Omega c v cache := by
  refine omega_update_le c v cache _ y fun h hh => ?_
  unfold tailVal at hh ⊢
  split_ifs at hh ⊢ with hxr
  exact loopVal_update_q2 v h z y hxr (node_of_matchesSite_sP hm) c 1 hh

/-- **T3 (kill), right root child.** If the answer at a query of shape `wireH 3 0 1 7 s7 z` matches the
    planted site `htH 3 0 7 1`, the tail from the updated cache succeeds no more often. -/
theorem omega_kill_q3 (c : Nat) (v : CircuitVals) (cache : QueryCache HashSpec) (z : Node)
    (y : BitVec 256) (hm : matchesSite v sXR y) :
    Omega c v (cache.cacheQuery (wireH 3 0 1 7 (spineV v).s7 z) y) ≤ Omega c v cache := by
  refine omega_update_le c v cache _ y fun h hh => ?_
  unfold tailVal at hh ⊢
  split_ifs at hh ⊢ with hxr
  exact loopVal_update_q3 v h z y hxr (node_of_matchesSite_sXR hm) c 1 hh

theorem omega_le_one (c : Nat) (v : CircuitVals) (cache : QueryCache HashSpec) : Omega c v cache ≤ 1 :=
  probOutput_le_one

/-- The tail's success as an expectation: the indicator of `b ∧ success`. -/
theorem expectedValue_tail_and (c : Nat) (v : CircuitVals) (cache : QueryCache HashSpec) (b : Bool) :
    expectedValue ((simulateQ shared (tailComp c v)).run' cache)
        (fun w => if b = true ∧ w = true then (1 : ℝ≥0∞) else 0) =
      (if b = true then 1 else 0) * Omega c v cache := by
  cases b
  · simp [expectedValue_def]
  · have h : (fun w : Bool => if true = true ∧ w = true then (1 : ℝ≥0∞) else 0) =
        fun w => if w = true then 1 else 0 := by
      funext w; cases w <;> simp
    rw [h, expectedValue_ite_one, probEvent_eq_eq_probOutput, if_pos rfl, one_mul]
    rfl

/-- The tail's success as an expectation: `x` on success. -/
theorem expectedValue_tail_ite (c : Nat) (v : CircuitVals) (cache : QueryCache HashSpec) (x : ℝ≥0∞) :
    expectedValue ((simulateQ shared (tailComp c v)).run' cache) (fun w => if w = true then x else 0) =
      x * Omega c v cache := by
  have h : (fun w : Bool => if w = true then x else (0 : ℝ≥0∞)) =
      fun w => (if w = true then 1 else 0) * x := by
    funext w; cases w <;> simp
  rw [h, expectedValue_mul_const, expectedValue_ite_one, probEvent_eq_eq_probOutput, mul_comm]
  rfl

end ShrincsGolfCandidate.Tail7.Security
