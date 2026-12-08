import ShrincsGolfCandidate.Bgs4.BudgetsQueries

/-!
# `S = 2,881 B` SIGN compression budget under memoized path rejection (`9L5` + gate carry)

Carry1 (`S = 2,874 B`): each layer search aims at the top node's digit (`decodeTargetC l (layerTgt tbl pos l)`); its fail
mass under any fixed digit is the leader's (`failMass_decodeTargetC`), so `HB` and the numeric certificate are unchanged.

`E[2^(16 · N_sign / BUDGET_SIGN)] ≤ 2^16` for the memoized signer (`Scheme.signTryLoopMemo`, layers `2, 3`); gate carry:
the top table is built once before the trial loop (`topTableM`), each attempt's layer `3` costs only `leafSkipM`.
SIGN-CAP (`REJ_CAP = 14`): the extra rejection count `k` only adds the branch `pure none` (moment `1 ≤ W`).

Structure (lazy random oracle, moment `V zSign`):
1. Counter searches with a continuation: fresh (`V_searchLoop_cont`: `≤ S·Xs + (z·fm)^R·Xf`) and possibly cached
   (`V_searchLoop_crude`: `≤ z^R·X`).
2. One attempt (forest + HT layers `0..3`) from a cache in which the searches of layers `≥ L0` on the path of `pos` are
   fresh: `V_signHtLoopEG_attempt` (bound `HB L0 4 X`, `X` = the continuation after a path rejection; gate carry: the
   top table is fixed, layer `3` costs `leafSkipM` only).
3. The loop invariant `LoopInv` (fresh `H_msg` trials; every cached layer-`2/3` search of a path ⇒ the path is skipped;
   at most `512 j` non-skipped "danger" positions with a cached layer-`0/1` search; `|b2| + |b3| ≤ j`) and the
   per-trial step over a uniform `H_msg` answer (gate carry: `ev_decodeHMsgT_le`, the relabeling is a bijection).
4. The potential `Wpot t j` (explicit rational table for `j < J`, `Ω · Λ_j^t` above) and the final bound.
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open scoped BigOperators ENNReal

/-! ### 1. Counter searches followed by a continuation -/

/-- Fresh counter search followed by a continuation `g`: with `z·((1 - fm) + fm·S) ≤ S`,
    `V(searchLoop >>= g) ≤ S·Xs + (z·fm)^fuel·Xf`, where `Xs` bounds `g` after a hit and `Xf` after exhaustion. -/
theorem V_searchLoop_cont {β γ : Type} (z S : ENNReal) (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (bound : Nat) (hblk : ∀ c, c < bound → (inputs c).blocks = 1)
    (hinj : ∀ s s', s < bound → s' < bound → inputs s = inputs s' → s = s')
    (g : Option (Nat × β) → OracleComp HashSpec γ) (Xs Xf : ENNReal) (R : RCache → Prop)
    (hR : ∀ c s u, s < bound → R c → R (c.cacheQuery (inputs s) u))
    (hgs : ∀ c ctr v u, R c → decode u = some v → V z (g (some (ctr, v))) c ≤ Xs)
    (hgf : ∀ c, R c → V z (g none) c ≤ Xf)
    (hS : z * ((1 - failMass decode) + failMass decode * S) ≤ S) :
    ∀ fuel ctr0, ctr0 + fuel ≤ bound → ∀ c, R c → (∀ s, ctr0 ≤ s → s < bound → c (inputs s) = none) →
      V z (searchLoop inputs decode fuel ctr0 >>= g) c ≤ S * Xs + (z * failMass decode) ^ fuel * Xf := by
  intro fuel
  induction fuel with
  | zero =>
    intro ctr0 _ c hRc _
    simp only [searchLoop, pure_bind, pow_zero, one_mul]
    exact le_add_left (hgf c hRc)
  | succ fuel ih =>
    intro ctr0 hb c hRc hfresh
    unfold searchLoop
    rw [bind_assoc, V_query, hblk ctr0 (by omega),
      expectedValue_ro_fresh _ _ (hfresh ctr0 le_rfl (by omega))]
    have hstep := ev_ite_le (fun u => decode u = none) (S * Xs + (z * failMass decode) ^ fuel * Xf) Xs
      (fun u => V z ((match decode u with
          | some v => pure (some (ctr0, v))
          | none => searchLoop inputs decode fuel (ctr0 + 1)) >>= g) (c.cacheQuery (inputs ctr0) u))
      (fun u => by
        cases hd : decode u with
        | some v =>
          simp only [hd, reduceCtorEq, if_false, pure_bind]
          exact hgs _ ctr0 v u (hR c ctr0 u (by omega) hRc) hd
        | none =>
          simp only [hd, if_true]
          refine ih (ctr0 + 1) (by omega) _ (hR c ctr0 u (by omega) hRc) fun s hs hsb => ?_
          rw [QueryCache.cacheQuery_of_ne]
          · exact hfresh s (by omega) hsb
          · intro heq; have := hinj s ctr0 hsb (by omega) heq; omega)
    rw [probEvent_not_uniform, ← failMass_eq_probEvent] at hstep
    calc z ^ 1 * expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _
        ≤ z * (failMass decode * (S * Xs + (z * failMass decode) ^ fuel * Xf) + (1 - failMass decode) * Xs) := by
          rw [pow_one]; exact mul_le_mul' le_rfl hstep
      _ = Xs * (z * ((1 - failMass decode) + failMass decode * S)) +
            (z * failMass decode) ^ (fuel + 1) * Xf := by ring
      _ ≤ Xs * S + (z * failMass decode) ^ (fuel + 1) * Xf := by gcongr
      _ = S * Xs + (z * failMass decode) ^ (fuel + 1) * Xf := by ring

/-- Possibly cached counter search followed by a continuation: `V ≤ z^fuel · X` when `X` bounds every
    continuation (`R`-caches). -/
theorem V_searchLoop_crude {β γ : Type} (z : ENNReal) (hz : 1 ≤ z) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (bound : Nat) (hblk : ∀ c, c < bound → (inputs c).blocks = 1)
    (g : Option (Nat × β) → OracleComp HashSpec γ) (X : ENNReal) (R : RCache → Prop)
    (hR : ∀ c s u, s < bound → R c → R (c.cacheQuery (inputs s) u))
    (hgs : ∀ c ctr v u, R c → decode u = some v → V z (g (some (ctr, v))) c ≤ X)
    (hgf : ∀ c, R c → V z (g none) c ≤ X) :
    ∀ fuel ctr0, ctr0 + fuel ≤ bound → ∀ c, R c →
      V z (searchLoop inputs decode fuel ctr0 >>= g) c ≤ z ^ fuel * X := by
  intro fuel
  induction fuel with
  | zero =>
    intro ctr0 _ c hRc
    simp only [searchLoop, pure_bind, pow_zero, one_mul]
    exact hgf c hRc
  | succ fuel ih =>
    intro ctr0 hb c hRc
    unfold searchLoop
    rw [bind_assoc, V_query, hblk ctr0 (by omega)]
    have hbnd : ∀ y ∈ support ((HashSpec.randomOracle (inputs ctr0)).run c),
        V z ((match decode y.1 with
          | some v => pure (some (ctr0, v))
          | none => searchLoop inputs decode fuel (ctr0 + 1)) >>= g) y.2 ≤ z ^ fuel * X := by
      intro y hy
      have hRy : R y.2 := by
        rcases mem_support_ro _ c y hy with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; exact hRc
        · rw [h2]; exact hR c ctr0 y.1 (by omega) hRc
      cases hd : decode y.1 with
      | some v =>
        simp only [pure_bind]
        exact le_trans (hgs _ ctr0 v y.1 hRy hd) (le_mul_of_one_le_left' (one_le_pow₀ hz))
      | none => exact ih (ctr0 + 1) (by omega) _ hRy
    rw [pow_one, pow_succ, mul_comm (z ^ fuel) z, mul_assoc]
    exact mul_le_mul' le_rfl (expectedValue_le_of_support hbnd)


/-! ### 2. One attempt: forest, then HT layers `0..3` -/

/-- Allowed cache growth of an attempt at `pos` that has finished the searches of the layers `< L`: every new
    entry (w.r.t. the attempt's start cache `c0`) is a circuit / `PRF` query or a covered search of a layer `< L`. -/
def Sub (c0 : RCache) (pos L : Nat) (c : RCache) : Prop :=
  ∀ q, c0 q = none → ¬ (queryTag q < 2 ∨ ∃ l', l' < L ∧ covL l' pos q) → c q = none

theorem Sub_refl (c0 : RCache) (pos L : Nat) : Sub c0 pos L c0 := fun _ h _ => h

theorem Sub_mono {c0 : RCache} {pos L L' : Nat} {c : RCache} (hLL : L ≤ L') (hs : Sub c0 pos L c) :
    Sub c0 pos L' c := by
  intro q h0 hn
  refine hs q h0 fun hh => hn ?_
  rcases hh with h | ⟨l', hl', hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨l', by omega, hc⟩

theorem Sub_run {α : Type} {P : Query → Prop} {oa : OracleComp HashSpec α} (hoa : OnlyQueries P oa)
    {c0 : RCache} {pos L : Nat} (hP : ∀ q, P q → queryTag q < 2 ∨ ∃ l', l' < L ∧ covL l' pos q)
    {c : RCache} (hs : Sub c0 pos L c) : ∀ x ∈ support (roRun oa c), Sub c0 pos L x.2 :=
  fun x hx q h0 hn => roRun_preserves_fresh hoa (fun hq => hn (hP q hq)) c (hs q h0 hn) x hx

theorem Sub_cache {c0 : RCache} {pos L : Nat} {c : RCache} (hs : Sub c0 pos L c) {q0 : Query}
    (hq0 : queryTag q0 < 2 ∨ ∃ l', l' < L ∧ covL l' pos q0) (u : BitVec 256) :
    Sub c0 pos L (c.cacheQuery q0 u) := by
  intro q h0 hn
  rw [QueryCache.cacheQuery_of_ne]
  · exact hs q h0 hn
  · intro heq; subst heq; exact hn hq0

/-- Search-success MGF factors `S_l ≥ z·(1 - fm_l)/(1 - z·fm_l)` (rounded up; `htSf_step`). -/
noncomputable def htSf (l : Nat) : ENNReal :=
  if l < 2 then (603953 : ENNReal) / 500000 else (238649 : ENNReal) / 200000

/-- Exponential moment bound of the HT layers `D_LAYERS - rem .. 3` of one attempt; layers `≥ L0` are fresh, the
    others crude; `X` bounds the continuation after a path rejection. -/
noncomputable def HB (L0 : Nat) : Nat → ENNReal → ENNReal
  | 0, _ => 1
  | rem + 1, X =>
      if L0 ≤ D_LAYERS - (rem + 1) then
        htSf (D_LAYERS - (rem + 1)) * (zSign ^ htCostG (D_LAYERS - (rem + 1)) * HB L0 rem X) +
          (zSign * failMass (decodeHWots (D_LAYERS - (rem + 1)))) ^ htMaxCtr (D_LAYERS - (rem + 1)) * X
      else zSign ^ htMaxCtr (D_LAYERS - (rem + 1)) *
        (zSign ^ htCostG (D_LAYERS - (rem + 1)) * HB L0 rem X + X)

theorem htLeaf_lt_htN {l pos : Nat} (hl : l < D_LAYERS) (hpos : pos < POS_LIMIT) : htLeaf l pos < htN l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · show (pos / 2 ^ 28) % 2 ^ 9 < 418
    have h1 : pos / 2 ^ 28 < 418 := Nat.div_lt_of_lt_mul (by unfold POS_LIMIT HT_INST at hpos; omega)
    rw [Nat.mod_eq_of_lt (by omega)]
    exact h1

theorem htMaxCtr_lt_pow24 (l : Nat) : htMaxCtr l < 2 ^ 24 :=
  lt_of_le_of_lt (htMaxCtr_le l) (by norm_num)

theorem pos_lt_pow37 {pos : Nat} (hpos : pos < POS_LIMIT) : pos < 2 ^ 37 :=
  lt_of_lt_of_le hpos (by unfold POS_LIMIT HT_INST; norm_num)


/-- Carry1: every layer target digit is below its radix (`nodeDigit_lt`). -/
theorem layerTgt_lt (tbl : Nat → Nat → BitVec 256) (pos : Nat) {l : Nat} (hl : l < D_LAYERS) :
    layerTgt tbl pos l < Carry1.htDigitRadix l :=
  Carry1.nodeDigit_lt hl _

/-- Two covered queries of one position at layers `l' < l` and `l` are distinct. -/
theorem covL_layer_ne {l l' pos : Nat} {q : Query} (hl : l < D_LAYERS) (hl' : l' < l) (hpos : pos < POS_LIMIT)
    (h1 : covL l pos q) (h2 : covL l' pos q) : False := by
  have := (covL_inj hl (lt_trans hl' hl) (pos_lt_pow37 hpos) (pos_lt_pow37 hpos) h1 h2).1
  omega

/-- **Attempt bound (HT part, gate-carry table signer).** From a cache `c` grown from `c0` only by the attempt's own
    queries, with the searches of layers `≥ L0` on the path of `pos` fresh in `c0`, the HT layers and the continuation
    `k` (`≤ X` after a path rejection, `≤ 1` after success) have moment `≤ HB L0 rem X`. The top table `tbl` is fixed:
    layer `3` re-derives only the target leaf (`compBlocks_htLayerSignG_le`). -/
theorem V_signHtLoopEG_attempt (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (tg : Nat → Nat)
    (htg : ∀ l, l < D_LAYERS → tg l < Carry1.htDigitRadix l) (pos : Nat)
    (hpos : pos < POS_LIMIT) (c0 : RCache) (L0 : Nat)
    (hSf : ∀ l, l < D_LAYERS →
      zSign * ((1 - failMass (decodeHWots l)) + failMass (decodeHWots l) * htSf l) ≤ htSf l)
    (hfr : ∀ l, L0 ≤ l → l < D_LAYERS → ∀ q, covL l pos q → c0 q = none)
    {γ : Type} (k : Sum Nat (List Node × List Node × List Node × List Nat) → OracleComp HashSpec γ) (X : ENNReal)
    (hkf : ∀ l c, l < D_LAYERS → Sub c0 pos (l + 1) c → V zSign (k (Sum.inl l)) c ≤ X)
    (hks : ∀ r c, V zSign (k (Sum.inr r)) c ≤ 1) :
    ∀ rem remPos cur s1s oths auths ctrs c, rem ≤ D_LAYERS →
      remPos = pos / 2 ^ htBitOffset (D_LAYERS - rem) → Sub c0 pos (D_LAYERS - rem) c →
      V zSign (signHtLoopEG skSeed tbl tg rem remPos cur s1s oths auths ctrs >>= k) c ≤ HB L0 rem X := by
  intro rem
  induction rem with
  | zero =>
    intro remPos cur s1s oths auths ctrs c _ _ _
    simp only [signHtLoopEG, pure_bind, HB]
    exact hks _ _
  | succ rem ih =>
    intro remPos cur s1s oths auths ctrs c hrem hposR hsub
    have hl4 : D_LAYERS - (rem + 1) < D_LAYERS := by unfold D_LAYERS at *; omega
    have hlsucc : D_LAYERS - rem = D_LAYERS - (rem + 1) + 1 := by unfold D_LAYERS at *; omega
    have htree : remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)) = htTree (D_LAYERS - (rem + 1)) pos := by
      rw [hposR]; unfold htTree; rw [pow_add, Nat.div_div_eq_div_mul]
    have hleaf : remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)) = htLeaf (D_LAYERS - (rem + 1)) pos := by
      rw [hposR]; rfl
    have hnext : htTree (D_LAYERS - (rem + 1)) pos = pos / 2 ^ htBitOffset (D_LAYERS - rem) := by
      unfold htTree; rw [hlsucc, htBitOffset_succ hl4]
    have ih' := ih
    unfold signHtLoopEG
    simp only [HB]
    rw [bind_assoc, htree, hleaf]
    rw [hlsucc] at ih' hnext
    clear ih
    generalize hl : D_LAYERS - (rem + 1) = l at hl4 hlsucc htree hleaf hnext hsub ih' ⊢
    have hcov : ∀ s, s < htMaxCtr l →
        covL l pos (wireHWots l (htTree l pos) (htLeaf l pos) s cur.1 cur.2) :=
      fun s hs => ⟨s, cur.1, cur.2, lt_trans hs (htMaxCtr_lt_pow24 _), rfl⟩
    have hl16 : l < 16 := lt_of_lt_of_le hl4 (by unfold D_LAYERS; decide)
    have hinj : ∀ s s', s < htMaxCtr l → s' < htMaxCtr l →
        wireHWots l (htTree l pos) (htLeaf l pos) s cur.1 cur.2 =
          wireHWots l (htTree l pos) (htLeaf l pos) s' cur.1 cur.2 → s = s' :=
      fun s s' hs hs' heq => (wireHWots_inj hl16 hl16 (htTree_lt (pos_lt_pow37 hpos))
        (htTree_lt (pos_lt_pow37 hpos)) (htLeaf_lt hl4) (htLeaf_lt hl4)
        (lt_trans hs (htMaxCtr_lt_pow24 _)) (lt_trans hs' (htMaxCtr_lt_pow24 _)) heq).2.2.2.1
    have hR : ∀ c' s u, s < htMaxCtr l → Sub c0 pos (l + 1) c' →
        Sub c0 pos (l + 1) (c'.cacheQuery (wireHWots l (htTree l pos) (htLeaf l pos) s cur.1 cur.2) u) :=
      fun c' s u hs h => Sub_cache h (Or.inr ⟨l, Nat.lt_succ_self _, hcov s hs⟩) u
    have hsub1 : Sub c0 pos (l + 1) c := Sub_mono (Nat.le_succ _) hsub
    -- the continuation after a hit: the layer tree, then the remaining layers
    have hgs : ∀ c' ctr v u, Sub c0 pos (l + 1) c' → Carry1.decodeTargetC l (tg l) u = some v →
        V zSign ((htLayerSignG skSeed tbl l (htTree l pos) (htLeaf l pos) (htVf v) >>= fun x =>
          signHtLoopEG skSeed tbl tg rem (htTree l pos) x.1 (s1s ++ [x.2.2.getD (step1Idx l v) 0])
            (oths ++ removeAt (step1Idx l v) x.2.2) (auths ++ x.2.1) (ctr :: ctrs)) >>= k) c' ≤
          zSign ^ htCostG l * HB L0 rem X := by
      intro c' ctr v u hc' hd
      rw [bind_assoc]
      have hsv : validSaveV l (some (htVf v)) := htVf_validSaveV (Carry1.decodeTargetC_valid hd)
      refine le_trans (V_bind_le zSign _ _ c' (HB L0 rem X) fun x hx => ?_) ?_
      · exact ih' _ _ _ _ _ _ _ (by omega) hnext
          (Sub_run (onlyQueries_htLayerSignG _ _ _ _ _ _) (fun q hq => Or.inl hq) hc' x hx)
      · exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _
          (fun h => compBlocks_htLayerSignG_le h skSeed tbl hl4 _ _ _ hsv) c') le_rfl
    have hgf : ∀ c', Sub c0 pos (l + 1) c' →
        V zSign ((pure (Sum.inl l) : OracleComp HashSpec _) >>= k) c' ≤ X := by
      intro c' hc'; rw [pure_bind]; exact hkf l c' hl4 hc'
    split_ifs with hL0
    · -- fresh layer
      rw [← failMass_decodeTargetC l (tg l) (htg l hl4)]
      have hSfl : zSign * ((1 - failMass (Carry1.decodeTargetC l (tg l))) +
          failMass (Carry1.decodeTargetC l (tg l)) * htSf l) ≤ htSf l := by
        rw [failMass_decodeTargetC l (tg l) (htg l hl4)]; exact hSf l hl4
      refine V_searchLoop_cont zSign (htSf l) _ (Carry1.decodeTargetC l (tg l)) (htMaxCtr l)
        (fun c _ => blocks_wireHWots _ _ _ _ _ _) hinj _ _ X (Sub c0 pos (l + 1)) hR
        (fun c' ctr v u hc' hd => by dsimp only; exact hgs c' ctr v u hc' hd)
        (fun c' hc' => by dsimp only; exact hgf c' hc') hSfl (htMaxCtr l) 0 (by omega) c hsub1 ?_
      intro s _ hs
      refine hsub _ (hfr l hL0 hl4 _ (hcov s hs)) ?_
      rintro (htag | ⟨l', hl', hc'⟩)
      · rw [queryTag_wireHWots] at htag; unfold TAG_H_WOTS at htag; omega
      · exact covL_layer_ne hl4 hl' hpos (hcov s hs) hc'
    · -- crude layer (possibly cached search)
      refine V_searchLoop_crude zSign one_le_zSign _ (Carry1.decodeTargetC l (tg l)) (htMaxCtr l)
        (fun c _ => blocks_wireHWots _ _ _ _ _ _) _ _ (Sub c0 pos (l + 1)) hR
        (fun c' ctr v u hc' hd => by
          dsimp only; exact le_trans (hgs c' ctr v u hc' hd) le_self_add)
        (fun c' hc' => by dsimp only; exact le_trans (hgf c' hc') le_add_self) (htMaxCtr l) 0 (by omega) c hsub1


/-! ### 3. Loop invariant -/

open Classical in
/-- Non-skipped in-range positions with a cached layer-`0/1` search on their path ("danger" positions). -/
noncomputable def dangerSet (c : RCache) (m : MemoPR) : Finset Nat :=
  (Finset.range POS_LIMIT).filter
    (fun pos => memoSkip m pos = false ∧ ∃ l, l < 2 ∧ ∃ q, covL l pos q ∧ c q ≠ none)

theorem mem_dangerSet {c : RCache} {m : MemoPR} {pos : Nat} :
    pos ∈ dangerSet c m ↔
      pos < POS_LIMIT ∧ memoSkip m pos = false ∧ ∃ l, l < 2 ∧ ∃ q, covL l pos q ∧ c q ≠ none := by
  unfold dangerSet; simp only [Finset.mem_filter, Finset.mem_range]

/-- Invariant of the memoized trial loop at trial `i` after `j` path rejections. -/
structure LoopInv (r0 : RVal) (msg : Message) (c : RCache) (m : MemoPR) (i j : Nat) : Prop where
  hmsg : ∀ k, i ≤ k → k < M_FTS → c (wireHMsg (rAt r0 k) msg) = none
  hskip : ∀ pos, pos < POS_LIMIT → ∀ l, 2 ≤ l → l < D_LAYERS → ∀ q, covL l pos q → c q ≠ none →
    memoSkip m pos = true
  hdanger : (dangerSet c m).card ≤ 512 * j
  hmemo : m.b2.card + m.b3.card ≤ j

/-- Initial invariant: no `H_msg` and no `H_wots` query is cached (gate carry: the cache after `PRF_msg` and the top
    table holds only `PRF_MSG` / `PRF` / circuit tags). -/
theorem loopInv_init (r0 : RVal) (msg : Message) (c : RCache)
    (hm : ∀ q, queryTag q = TAG_H_MSG → c q = none) (hw : ∀ q, queryTag q = TAG_H_WOTS → c q = none) :
    LoopInv r0 msg c MemoPR.empty 0 0 where
  hmsg k _ _ := hm _ (queryTag_wireHMsg _ _)
  hskip pos _ l _ _ q hq hne := absurd (hw q (queryTag_of_covL hq)) hne
  hdanger := by
    have : dangerSet c MemoPR.empty = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun pos hmem => ?_
      obtain ⟨_, _, l, _, q, hq, hne⟩ := mem_dangerSet.mp hmem
      exact hne (hw q (queryTag_of_covL hq))
    rw [this]; simp
  hmemo := by simp [MemoPR.empty]

theorem wireHMsg_rAt_ne {r0 : RVal} {msg : Message} {k i : Nat} (hk : k < M_FTS) (hi : i < M_FTS) (hki : k ≠ i) :
    wireHMsg (rAt r0 k) msg ≠ wireHMsg (rAt r0 i) msg := by
  intro heq
  exact hki (rAt_inj (by unfold M_FTS at hk; exact lt_of_lt_of_le hk (by norm_num))
    (by unfold M_FTS at hi; exact lt_of_lt_of_le hi (by norm_num))
    (wireHMsg_inj heq).1)

theorem covL_ne_wireHMsg {l pos : Nat} {q : Query} (hq : covL l pos q) (r : RVal) (msg : Message) :
    q ≠ wireHMsg r msg := by
  intro heq
  have h1 := queryTag_of_covL hq
  rw [heq, queryTag_wireHMsg] at h1
  exact absurd h1 (by decide)

/-- Caching trial `i`'s `H_msg` answer keeps the invariant at trial `i + 1`. -/
theorem loopInv_hmsg {r0 : RVal} {msg : Message} {c : RCache} {m : MemoPR} {i j : Nat}
    (hinv : LoopInv r0 msg c m i j) (hi : i < M_FTS) (u : BitVec 256) :
    LoopInv r0 msg (c.cacheQuery (wireHMsg (rAt r0 i) msg) u) m (i + 1) j := by
  have hcov : ∀ l pos q, covL l pos q → (c.cacheQuery (wireHMsg (rAt r0 i) msg) u) q = c q :=
    fun l pos q hq => QueryCache.cacheQuery_of_ne c u (covL_ne_wireHMsg hq _ _)
  refine ⟨fun k hk hkM => ?_, fun pos hpos l hl2 hl4 q hq hne => ?_, ?_, hinv.hmemo⟩
  · rw [QueryCache.cacheQuery_of_ne c u (wireHMsg_rAt_ne hkM hi (by omega))]
    exact hinv.hmsg k (by omega) hkM
  · rw [hcov l pos q hq] at hne
    exact hinv.hskip pos hpos l hl2 hl4 q hq hne
  · have heq : dangerSet (c.cacheQuery (wireHMsg (rAt r0 i) msg) u) m = dangerSet c m := by
      ext pos
      rw [mem_dangerSet, mem_dangerSet]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · rintro ⟨l, hl, q, hq, hne⟩; exact ⟨l, hl, q, hq, by rwa [hcov l pos q hq] at hne⟩
      · rintro ⟨l, hl, q, hq, hne⟩; exact ⟨l, hl, q, hq, by rwa [hcov l pos q hq]⟩
    rw [heq]; exact hinv.hdanger

theorem memoSkip_mono_add {m : MemoPR} {l pos pos' : Nat} (hp : memoSkip m pos' = true) :
    memoSkip (memoAdd m l pos) pos' = true := by
  unfold memoAdd
  split_ifs with h2 h3
  · unfold memoSkip at hp ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert] at hp ⊢
    tauto
  · unfold memoSkip at hp ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert] at hp ⊢
    tauto
  · exact hp

theorem memoSkip_memoAdd_self {m : MemoPR} {l pos pos' : Nat} (hl : l = 2 ∨ l = 3)
    (hx : memoIdx l pos' = memoIdx l pos) : memoSkip (memoAdd m l pos) pos' = true := by
  rcases hl with rfl | rfl
  · simp [memoAdd, memoSkip, hx]
  · simp [memoAdd, memoSkip, hx]

theorem memoAdd_card {m : MemoPR} {l pos j : Nat} (hm : m.b2.card + m.b3.card ≤ j) :
    (memoAdd m l pos).b2.card + (memoAdd m l pos).b3.card ≤ j + 1 := by
  unfold memoAdd
  split_ifs
  · have := Finset.card_insert_le (memoIdx 2 pos) m.b2; dsimp only; omega
  · have := Finset.card_insert_le (memoIdx 3 pos) m.b3; dsimp only; omega
  · omega

/-- At most `2^k` positions below `N` share the prefix `pos >> k`. -/
theorem card_prefix_class_le (N k x : Nat) :
    ((Finset.range N).filter (fun pos => pos / 2 ^ k = x)).card ≤ 2 ^ k := by
  have hinj : Set.InjOn (fun pos => pos % 2 ^ k) ((Finset.range N).filter (fun pos => pos / 2 ^ k = x)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    have h1 := Nat.div_add_mod a (2 ^ k)
    have h2 := Nat.div_add_mod b (2 ^ k)
    simp only at hab
    rw [ha.2] at h1; rw [hb.2] at h2
    omega
  have := Finset.card_le_card_of_injOn (fun pos => pos % 2 ^ k)
    (fun a _ => Finset.mem_range.mpr (Nat.mod_lt a (by positivity))) hinj
  simpa using this

/-- **Invariant after a path rejection.** An attempt at the non-skipped position `pos` rejected at layer `l`,
    whose cache only grew by its own queries (`Sub`), leaves the invariant at `j + 1` with the memo updated. -/
theorem loopInv_fail {r0 : RVal} {msg : Message} {c0 c' : RCache} {m : MemoPR} {i j pos l : Nat}
    (hinv : LoopInv r0 msg c0 m (i + 1) j) (hpos : pos < POS_LIMIT) (hl : l < D_LAYERS)
    (hsub : Sub c0 pos (l + 1) c') : LoopInv r0 msg c' (memoAdd m l pos) (i + 1) (j + 1) := by
  -- a newly cached `H_wots` query belongs to the attempt's own path at a layer `≤ l`
  have hnew : ∀ q, c' q ≠ none → c0 q = none → queryTag q = TAG_H_WOTS → ∃ l', l' < l + 1 ∧ covL l' pos q := by
    intro q hq h0 ht
    by_contra hcon
    apply hq
    refine hsub q h0 ?_
    rintro (h | h)
    · rw [ht] at h; unfold TAG_H_WOTS at h; omega
    · exact hcon h
  refine ⟨fun k hk hkM => ?_, fun pos' hpos' l2 hl2 hl24 q hq hne => ?_, ?_, memoAdd_card hinv.hmemo⟩
  · refine hsub _ (hinv.hmsg k hk hkM) ?_
    rintro (h | ⟨l', _, hc⟩)
    · rw [queryTag_wireHMsg] at h; unfold TAG_H_MSG at h; omega
    · exact covL_ne_wireHMsg hc _ _ rfl
  · by_cases h0 : c0 q = none
    · obtain ⟨l', hl', hc⟩ := hnew q hne h0 (queryTag_of_covL hq)
      obtain ⟨hll, hpre⟩ := covL_inj hl24 (by omega : l' < D_LAYERS) (pos_lt_pow37 hpos') (pos_lt_pow37 hpos) hq hc
      have hl23 : l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
      apply memoSkip_memoAdd_self hl23
      unfold memoIdx
      exact prefix_mono (by omega) (by unfold D_LAYERS at hl ⊢; omega) hpre
    · exact memoSkip_mono_add (hinv.hskip pos' hpos' l2 hl2 hl24 q hq h0)
  · have hsubset : dangerSet c' (memoAdd m l pos) ⊆
        dangerSet c0 m ∪ (Finset.range POS_LIMIT).filter (fun p => p / 2 ^ 9 = pos / 2 ^ 9) := by
      intro pos' hmem
      rw [mem_dangerSet] at hmem
      rw [Finset.mem_union, mem_dangerSet, Finset.mem_filter, Finset.mem_range]
      obtain ⟨hr, hns, l2, hl2, q, hq, hne⟩ := hmem
      have hr' : pos' ∈ Finset.range POS_LIMIT := Finset.mem_range.mpr hr
      have hns' : memoSkip m pos' = false := by
        cases h : memoSkip m pos'
        · rfl
        · rw [memoSkip_mono_add (l := l) (pos := pos) h] at hns; exact absurd hns (by decide)
      by_cases h0 : c0 q = none
      · right
        obtain ⟨l', hl', hc⟩ := hnew q hne h0 (queryTag_of_covL hq)
        have hl2D : l2 < D_LAYERS := by unfold D_LAYERS; omega
        obtain ⟨hll, hpre⟩ := covL_inj hl2D (by omega : l' < D_LAYERS) (pos_lt_pow37 hr)
          (pos_lt_pow37 hpos) hq hc
        have h1 := prefix_mono (l' := 1) (by omega) (by unfold D_LAYERS; omega) hpre
        exact ⟨hr, by simpa [htBitOffset] using h1⟩
      · left
        exact ⟨hr, hns', l2, hl2, q, hq, h0⟩
    calc (dangerSet c' (memoAdd m l pos)).card
        ≤ (dangerSet c0 m ∪ (Finset.range POS_LIMIT).filter (fun p => p / 2 ^ 9 = pos / 2 ^ 9)).card :=
          Finset.card_le_card hsubset
      _ ≤ (dangerSet c0 m).card + ((Finset.range POS_LIMIT).filter (fun p => p / 2 ^ 9 = pos / 2 ^ 9)).card :=
          Finset.card_union_le _ _
      _ ≤ 512 * j + 2 ^ 9 := Nat.add_le_add hinv.hdanger (card_prefix_class_le _ _ _)
      _ = 512 * (j + 1) := by ring


/-! ### 4. One trial: a uniform `H_msg` answer, split by its decoded position -/

/-- Weight of one in-range position under a uniform `H_msg` answer: `HMSG_MULT · 2^51 · 2300^8 / 2^256`
    (`= p_acc / POS_LIMIT`). -/
noncomputable def posWeight : ENNReal := ((HMSG_MULT * (2 ^ 51 * BGS_NP ^ 8) : Nat) : ENNReal) / 2 ^ 256

theorem hmsg_fiber_mul_card :
    HMSG_FIBER * (2 ^ 49 * BGS_NP ^ 9) = HMSG_MULT * (2 ^ 51 * BGS_NP ^ 8) := by
  unfold HMSG_FIBER HMSG_MULT; ring

theorem sum_goodDigest_pos (B : Nat → ENNReal) :
    ∑ gd : GoodDigest, B gd.pos.toNat = ((2 ^ 49 * BGS_NP ^ 9 : Nat) : ENNReal) *
      ∑ pos ∈ Finset.range POS_LIMIT, B pos := by
  have h1 : ∑ gd : GoodDigest, B gd.pos.toNat =
      ∑ x : GoodPos × (Fin BGS_O × (Fin BGS_R → Fin BGS_T) × (Fin BGS_R → Fin BGS_NP)), B x.1.1.toNat :=
    Fintype.sum_equiv goodDigestEquiv _ _ (fun _ => rfl)
  have h2 : ∑ x : GoodPos, B x.1.toNat = ∑ pos ∈ Finset.range POS_LIMIT, B pos := by
    rw [Fintype.sum_equiv goodPosEquiv (fun x : GoodPos => B x.1.toNat) (fun i : Fin POS_LIMIT => B i.val)
      (fun _ => rfl)]
    exact Fin.sum_univ_eq_sum_range (fun i => B i) POS_LIMIT
  have hc : Fintype.card (Fin BGS_O × (Fin BGS_R → Fin BGS_T) × (Fin BGS_R → Fin BGS_NP)) =
      2 ^ 49 * BGS_NP ^ 9 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    change 16 * (32 ^ 9 * BGS_NP ^ 9) = 2 ^ 49 * BGS_NP ^ 9
    ring
  rw [h1, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, h2, hc]

theorem ev_decodeHMsg_le (f : BitVec 256 → ENNReal) (A : ENNReal) (B : Nat → ENNReal)
    (hA : ∀ u, decodeHMsg u = none → f u ≤ A)
    (hB : ∀ u gd, decodeHMsg u = some gd → f u ≤ B gd.pos.toNat) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) f ≤
      failMass decodeHMsg * A + posWeight * ∑ pos ∈ Finset.range POS_LIMIT, B pos := by
  have hE : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) f =
      ∑ u : BitVec 256, (2 ^ 256 : ENNReal)⁻¹ * f u := by
    rw [expectedValue_def, tsum_fintype]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [probOutput_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]
  let G : BitVec 256 → ENNReal := fun u =>
    (if decodeHMsg u = none then A else 0) +
      ∑ gd : GoodDigest, (if decodeHMsg u = some gd then B gd.pos.toNat else 0)
  have hfG : ∀ u, f u ≤ G u := by
    intro u
    cases hd : decodeHMsg u with
    | none => simp only [G, hd, if_true, reduceCtorEq, if_false, Finset.sum_const_zero, add_zero]; exact hA u hd
    | some gd0 =>
      simp only [G, hd, reduceCtorEq, if_false, zero_add, Option.some.injEq, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      exact hB u gd0 hd
  have h1 : ∑ u : BitVec 256, (if decodeHMsg u = none then A else 0) =
      ((Finset.univ.filter fun u : BitVec 256 => decodeHMsg u = none).card : ENNReal) * A := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ u : BitVec 256, ∑ gd : GoodDigest, (if decodeHMsg u = some gd then B gd.pos.toNat else 0) =
      (HMSG_FIBER : ENNReal) * ∑ gd : GoodDigest, B gd.pos.toNat := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun gd _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_decodeHMsg_fiber]
  have hsumG : ∑ u : BitVec 256, G u =
      ((Finset.univ.filter fun u : BitVec 256 => decodeHMsg u = none).card : ENNReal) * A +
        (HMSG_FIBER : ENNReal) * ∑ gd : GoodDigest, B gd.pos.toNat := by
    simp only [G]
    rw [Finset.sum_add_distrib, h1, h2]
  rw [hE, ← Finset.mul_sum]
  calc (2 ^ 256 : ENNReal)⁻¹ * ∑ u : BitVec 256, f u
      ≤ (2 ^ 256 : ENNReal)⁻¹ * ∑ u : BitVec 256, G u :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun u _ => hfG u)
    _ = failMass decodeHMsg * A + posWeight * ∑ pos ∈ Finset.range POS_LIMIT, B pos := by
        have e1 : (2 ^ 256 : ENNReal)⁻¹ *
            (((Finset.univ.filter fun u : BitVec 256 => decodeHMsg u = none).card : ENNReal) * A) =
            failMass decodeHMsg * A := by
          rw [failMass, ENNReal.div_eq_inv_mul, mul_assoc]
        have e2 : (2 ^ 256 : ENNReal)⁻¹ * ((HMSG_FIBER : ENNReal) *
            (((2 ^ 49 * BGS_NP ^ 9 : Nat) : ENNReal) * ∑ pos ∈ Finset.range POS_LIMIT, B pos)) =
            posWeight * ∑ pos ∈ Finset.range POS_LIMIT, B pos := by
          rw [posWeight, ENNReal.div_eq_inv_mul, ← mul_assoc (HMSG_FIBER : ENNReal), ← Nat.cast_mul,
            hmsg_fiber_mul_card, Nat.cast_mul, Nat.cast_mul]
          ring
        rw [hsumG, sum_goodDigest_pos, mul_add, e1, e2]

/-- A uniform answer is invariant under a bijective relabeling. -/
theorem ev_uniform_comp_bij (psi : BitVec 256 → BitVec 256) (hpsi : Function.Bijective psi)
    (f : BitVec 256 → ENNReal) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun u => f (psi u)) =
      expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) f := by
  have hE : ∀ g : BitVec 256 → ENNReal, expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) g =
      ∑ u : BitVec 256, (2 ^ 256 : ENNReal)⁻¹ * g u := by
    intro g
    rw [expectedValue_def, tsum_fintype]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [probOutput_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]
  rw [hE, hE]
  exact hpsi.sum_comp (fun u => (2 ^ 256 : ENNReal)⁻¹ * f u)

/-- Gate carry: the signer decode at the relabeled answer is the fixed decode (`a ↦ gateXor (gateTgt tbl pos(a)) a` is a
    position-preserving involution). -/
theorem decodeHMsgT_relabel (tbl : Nat → Nat → BitVec 256) (v : BitVec 256) :
    decodeHMsgT tbl (gateXor (gateTgt tbl (extractPos v).toNat) v) = decodeHMsg v := by
  unfold decodeHMsgT
  rw [gateRelabel_invol (gateTgt tbl) v]

/-- **Gate carry.** `ev_decodeHMsg_le` for the signer decode `decodeHMsgT tbl`: the fresh-answer expectation is
    invariant under the relabeling (`gateRelabel_bijective`), and `decodeHMsgT tbl ∘ relabel = decodeHMsg`. -/
theorem ev_decodeHMsgT_le (tbl : Nat → Nat → BitVec 256) (f : BitVec 256 → ENNReal) (A : ENNReal)
    (B : Nat → ENNReal)
    (hA : ∀ u, decodeHMsgT tbl u = none → f u ≤ A)
    (hB : ∀ u gd, decodeHMsgT tbl u = some gd → f u ≤ B gd.pos.toNat) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) f ≤
      failMass decodeHMsg * A + posWeight * ∑ pos ∈ Finset.range POS_LIMIT, B pos := by
  rw [← ev_uniform_comp_bij _ (gateRelabel_bijective (gateTgt tbl)) f]
  refine ev_decodeHMsg_le _ A B (fun v hv => hA _ ?_) (fun v gd hv => hB _ gd ?_)
  · rw [decodeHMsgT_relabel]; exact hv
  · rw [decodeHMsgT_relabel]; exact hv

/-- **One attempt** (forest, then HT layers) at the in-range position of `gd`, from a cache in which the searches of
    the layers `≥ L0` on its path are fresh. -/
theorem V_attempt (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (gd : GoodDigest) (c0 : RCache) (L0 : Nat)
    (hSf : ∀ l, l < D_LAYERS →
      zSign * ((1 - failMass (decodeHWots l)) + failMass (decodeHWots l) * htSf l) ≤ htSf l)
    (hfr : ∀ l, L0 ≤ l → l < D_LAYERS → ∀ q, covL l gd.pos.toNat q → c0 q = none)
    {γ : Type} (k : ((Node × Node) × List Node) → Sum Nat (List Node × List Node × List Node × List Nat) →
      OracleComp HashSpec γ) (X : ENNReal)
    (hkf : ∀ x l c, l < D_LAYERS → Sub c0 gd.pos.toNat (l + 1) c → V zSign (k x (Sum.inl l)) c ≤ X)
    (hks : ∀ x r c, V zSign (k x (Sum.inr r)) c ≤ 1) :
    V zSign (bgsSignFtsM skSeed gd >>= fun x =>
        signHtLoopEG skSeed tbl (layerTgt tbl gd.pos.toNat) D_LAYERS gd.pos.toNat x.1 [] [] [] [] >>= k x) c0 ≤
      zSign ^ BGS_SIGN_BLOCKS * HB L0 D_LAYERS X := by
  refine le_trans (V_bind_le zSign _ _ c0 (HB L0 D_LAYERS X) fun x hx => ?_) ?_
  · exact V_signHtLoopEG_attempt skSeed tbl (layerTgt tbl gd.pos.toNat) (fun l hl => layerTgt_lt tbl _ hl)
      gd.pos.toNat gd.inRange c0 L0 hSf hfr (k x.1) X
      (fun l c hl hs => hkf x.1 l c hl hs) (fun r c => hks x.1 r c) D_LAYERS _ _ _ _ _ _ x.2 le_rfl
      (by simp [htBitOffset])
      (Sub_run (onlyQueries_bgsSignFtsM skSeed gd) (fun q hq => Or.inl hq) (Sub_refl c0 _ _) x hx)
  · exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _
      (fun h => (compBlocks_bgsSignFtsM h skSeed gd).le) c0) le_rfl

/-- **One trial of the memoized loop**: the `H_msg` answer of trial `i` is fresh; the trial costs one block and then
    a rejected digest (`W j`), a skipped digest (`W j`), a fresh attempt (`zSign^F · HB 0 4 (W (j + 1))`) or a
    "danger" attempt (`zSign^F · HB 2 4 (W (j + 1))`). -/
theorem V_trial_step (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (r0 : RVal) (msg : Message)
    (hSf : ∀ l, l < D_LAYERS →
      zSign * ((1 - failMass (decodeHWots l)) + failMass (decodeHWots l) * htSf l) ≤ htSf l)
    (t i j : Nat) (m : MemoPR) (c : RCache) (hinv : LoopInv r0 msg c m i j) (hi : i + (t + 1) ≤ M_FTS)
    (W : Nat → ENNReal) (hW1 : ∀ j', 1 ≤ W j') (k : Nat)
    (hW : ∀ c' m' j' k', LoopInv r0 msg c' m' (i + 1) j' →
      V zSign (signTryLoopMemo skSeed tbl r0 msg t (i + 1) m' k') c' ≤ W j') :
    V zSign (signTryLoopMemo skSeed tbl r0 msg (t + 1) i m k) c ≤
      zSign * (failMass decodeHMsg * W j + posWeight * ∑ pos ∈ Finset.range POS_LIMIT,
        ((if memoSkip m pos = true then W j else zSign ^ BGS_SIGN_BLOCKS * HB 0 D_LAYERS (W (j + 1))) +
          (if pos ∈ dangerSet c m then zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (W (j + 1)) else 0))) := by
  have hiM : i < M_FTS := by omega
  unfold signTryLoopMemo
  rw [V_query, blocks_wireHMsg, pow_one, expectedValue_ro_fresh _ _ (hinv.hmsg i le_rfl hiM)]
  refine mul_le_mul' le_rfl (ev_decodeHMsgT_le tbl _ _ _ (fun u hd => ?_) (fun u gd hd => ?_))
  · simp only [hd]
    exact hW _ _ _ _ (loopInv_hmsg hinv hiM u)
  · simp only [hd]
    have hinv1 := loopInv_hmsg hinv hiM u
    have hposR : gd.pos.toNat < POS_LIMIT := gd.inRange
    by_cases hs : memoSkip m gd.pos.toNat = true
    · rw [if_pos hs, if_pos hs]
      exact le_trans (hW _ _ _ _ hinv1) le_self_add
    · rw [if_neg hs, if_neg hs]
      have hfreshC : ∀ l q, covL l gd.pos.toNat q →
          (c.cacheQuery (wireHMsg (rAt r0 i) msg) u) q = c q :=
        fun l q hq => QueryCache.cacheQuery_of_ne c u (covL_ne_wireHMsg hq _ _)
      have hfr2 : ∀ l, 2 ≤ l → l < D_LAYERS → ∀ q, covL l gd.pos.toNat q →
          (c.cacheQuery (wireHMsg (rAt r0 i) msg) u) q = none := by
        intro l hl2 hl4 q hq
        rw [hfreshC l q hq]
        by_contra hne
        exact hs (hinv.hskip _ hposR l hl2 hl4 q hq hne)
      have hk : ∀ L0, (∀ l, L0 ≤ l → l < D_LAYERS → ∀ q, covL l gd.pos.toNat q →
          (c.cacheQuery (wireHMsg (rAt r0 i) msg) u) q = none) →
          V zSign (do
            let (children, fts) ← bgsSignFtsM skSeed gd
            let htRes ← signHtLoopEG skSeed tbl (layerTgt tbl gd.pos.toNat) D_LAYERS gd.pos.toNat children
              [] [] [] []
            match htRes with
            | Sum.inl l =>
                if k = REJ_CAP then pure none
                else signTryLoopMemo skSeed tbl r0 msg t (i + 1) (memoAdd m l gd.pos.toNat) (k + 1)
            | Sum.inr res => pure (some (rAt r0 i, fts, res))) (c.cacheQuery (wireHMsg (rAt r0 i) msg) u) ≤
            zSign ^ BGS_SIGN_BLOCKS * HB L0 D_LAYERS (W (j + 1)) := by
        intro L0 hfr
        refine V_attempt skSeed tbl gd _ L0 hSf hfr _ (W (j + 1)) (fun x l c' hl hsub => ?_) (fun x r c' => ?_)
        · dsimp only
          split_ifs
          · rw [V_pure]; exact hW1 _
          · exact hW _ _ _ _ (loopInv_fail hinv1 hposR hl hsub)
        · simp only [V_pure, le_refl]
      by_cases hd2 : gd.pos.toNat ∈ dangerSet c m
      · rw [if_pos hd2]
        refine le_trans (hk 2 hfr2) le_add_self
      · rw [if_neg hd2, add_zero]
        refine hk 0 fun l _ hl4 q hq => ?_
        by_cases hl2 : 2 ≤ l
        · exact hfr2 l hl2 hl4 q hq
        · rw [hfreshC l q hq]
          by_contra hne
          exact hd2 (mem_dangerSet.mpr ⟨hposR, by simpa using hs, l, by omega, q, hq, hne⟩)

end ShrincsGolfCandidate.Bgs4.Budgets
