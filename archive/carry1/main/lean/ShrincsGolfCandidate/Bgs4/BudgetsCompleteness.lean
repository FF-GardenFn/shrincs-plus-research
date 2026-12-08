import ShrincsGolfCandidate.Bgs4.BudgetsSignMain
import ShrincsGolfCandidate.Bgs4.GateDecPos
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b.PRScheme2899

/-!
# `S = 2,881 B` Completeness under capped memoized path rejection (`9L5` + gate carry, `REJ_CAP = 14`, `T = 2^25`)

`submission_completeness`: for every key, all `2^256` messages succeed with probability `≥ 1 - 2^-128`.

Over an eager table, after fixing the circuit/`PRF`/`PRF_msg` answers (tags `< 3`), every layer search on every path
is a fixed block of `range_l` fresh `H_wots` queries, and each message's `2^25` trials are fresh `H_msg` queries. A
message fails only if
* (no good trial) none of its `2^25` trial answers decodes to a good position: outside the concentration event
  (`≥ n_l / 16` rejected prefixes on some layer, `≤ 4 · 2^-362` by a union bound over `n_l/16`-subsets), at most a
  quarter of the positions is bad, so this has probability `≤ 2^256 (1 - 3 p_acc / 4)^(2^25) ≤ 2^-150`; or
* (cap hit) `REJ_CAP + 1 = 15` counted rejections happen before the first good trial. Each counted rejection lands in
  a rejected block `(l, pos >> offset_l)`; the memo makes the layer-`2/3` blocks of one run pairwise distinct
  (`cap_link`). For a fixed pattern `β` of 15 blocks, "`β` is hit, in order, before the first good answer" has
  probability `≤ ∏ |β_i| / #good` (`card_EB_le`, induction over the trial list). Annealed over the `H_wots` table,
  `Pr[all blocks of β bad] ≤ 2^(-30 · #distinct(β))`, and the pattern sum is `≤ Ncap 15 0 / G0^15`
  (`patsum_le`, an integer potential); with the `2^256` messages this is `≤ 2^-129` (`2^-132.7` exactly).

Gate carry (`S = 2,881 B`): the signer accepts `decodeHMsgT tbl = decodeHMsg ∘ gateRelabelT tbl` with the top table
`tbl = tblFix sk glo` (fixed by the structure answers, canonical: `topCanon_tblFix`), and `signHtLoopEG` agrees with
`signHtLoopE` there (`evalWithAnswerFn_signHtLoopEG_gd`). A failed run at `(gm, gw)` gives the events above at
`(gateRelabelT tbl ∘ gm, gw)` (`fail_cases`); `gm ↦ gateRelabelT tbl ∘ gm` is an involution, so the count is unchanged
(`fiber_bound`, same acceptance mass).

Carry1 (`S = 2,874 B`, full counters, one probe per layer): the layer-`l` search of a path aims at the digit
`canonTgt h skSeed pos l` of the canonical top node, a function of the circuit / `PRF` answers only
(`Ext16b.canonTgt_congr`); over the eager table it is the fixed digit `Ext16b.tgtX (hLo sk glo) (skSeedOf sk) l x` of
the block (decoder `decB`), and under any fixed digit the dense decoder misses exactly as often as the leader's
(`failMass_decodeTargetC`). The concentration bound takes per-block predicates (`ratio_count_ge_blocks`,
`ratio_count_ge_card`, `ratio_count_ge_dep`); every numeric tail is the leader's. With full counters the verifier makes one
probe per layer, so no candidate-ambiguity term arises.
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

set_option linter.constructorNameAsVariable false

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Images (submission)
open scoped BigOperators ENNReal

/-! ### 1. Deterministic success criterion -/

theorem eval_searchLoop_eq_none_iff {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) :
    ∀ fuel ctr0, evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = none ↔
      ∀ c, ctr0 ≤ c → c < ctr0 + fuel → decode (h (inputs c)) = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro ctr0
    simp only [searchLoop, evalWithAnswerFn_pure, true_iff]
    intro c h1 h2; omega
  | succ fuel ih =>
    intro ctr0
    unfold searchLoop
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases hd : decode (h (inputs ctr0)) with
    | some v =>
      simp only [evalWithAnswerFn_pure, reduceCtorEq, false_iff]
      intro hall
      have := hall ctr0 le_rfl (by omega)
      rw [hd] at this
      exact absurd this (by simp)
    | none =>
      dsimp only
      rw [ih (ctr0 + 1)]
      constructor
      · intro hall c h1 h2
        by_cases hc : c = ctr0
        · subst hc; exact hd
        · exact hall c (by omega) (by omega)
      · intro hall c h1 h2; exact hall c (by omega) (by omega)

theorem layerFails_iff (h : Hash) (skSeed : BitVec 128) (l pos : Nat) :
    layerFails h skSeed l pos ↔ ∀ c, c < htMaxCtr l →
      Carry1.decodeTargetC l (canonTgt h skSeed pos l) (h (wireHWots l (htTree l pos) (htLeaf l pos) c
        (canonCur h skSeed l pos).1 (canonCur h skSeed l pos).2)) = none := by
  unfold layerFails canonSearchM
  rw [eval_searchLoop_eq_none_iff]
  constructor
  · intro hall c hc; exact hall c (Nat.zero_le _) (by omega)
  · intro hall c _ hc; exact hall c (by omega)

private theorem signTryLoop_succ_eq' (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (r0 : RVal)
    (msg : Message) (fuel i : Nat) :
    signTryLoop skSeed tbl r0 msg (fuel + 1) i = (do
      let ans ← hQuery (wireHMsg (rAt r0 i) msg)
      match decodeHMsgT tbl ans with
      | none => signTryLoop skSeed tbl r0 msg fuel (i + 1)
      | some gd => do
          let (children, fts) ← bgsSignFtsM skSeed gd
          let htRes ← signHtLoopEG skSeed tbl (layerTgt tbl gd.pos.toNat) D_LAYERS gd.pos.toNat children
            [] [] [] []
          match sumRight htRes with
          | none => signTryLoop skSeed tbl r0 msg fuel (i + 1)
          | some res => pure (some (rAt r0 i, fts, res))) := by
  rw [signTryLoop]
  refine congrArg (hQuery (wireHMsg (rAt r0 i) msg) >>= ·) (funext fun ans => ?_)
  cases decodeHMsgT tbl ans with
  | none => rfl
  | some gd =>
    dsimp only
    refine congrArg (bgsSignFtsM skSeed gd >>= ·) (funext fun x => ?_)
    rcases x with ⟨children, fts⟩
    dsimp only
    rw [← signHtLoopEG_map, bind_map_left]
    rfl

/-- **Success criterion** (gate carry: the table signer with the canonical top table). If some trial
    `i ∈ [i0, i0 + fuel)` is accepted by `decodeHMsgT tbl` at a position none of whose four layer searches fails, the
    (frozen) trial loop returns a signature (`signHtLoopEG ↔ signHtLoopE`: `evalWithAnswerFn_signHtLoopEG_gd`). -/
theorem eval_signTryLoop_isSome_of_good (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (r0 : RVal) (msg : Message) :
    ∀ fuel i0, (∃ i gd, i0 ≤ i ∧ i < i0 + fuel ∧ decodeHMsgT tbl (h (wireHMsg (rAt r0 i) msg)) = some gd ∧
      ∀ l, l < D_LAYERS → ¬ layerFails h skSeed l gd.pos.toNat) →
      (evalWithAnswerFn h (signTryLoop skSeed tbl r0 msg fuel i0)).isSome := by
  intro fuel
  induction fuel with
  | zero => rintro i0 ⟨i, gd, h1, h2, _⟩; omega
  | succ fuel ih =>
    rintro i0 ⟨i, gd, h1, h2, hdec, hgood⟩
    rw [signTryLoop_succ_eq']
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases hd : decodeHMsgT tbl (h (wireHMsg (rAt r0 i0) msg)) with
    | none =>
      have hne : i ≠ i0 := by intro heq; subst heq; rw [hd] at hdec; exact absurd hdec (by simp)
      exact ih (i0 + 1) ⟨i, gd, by omega, by omega, hdec, hgood⟩
    | some gd0 =>
      dsimp only
      simp only [evalWithAnswerFn_bind]
      have hch := (evalWithAnswerFn_bgsSignFtsM_spec h skSeed gd0).1
      generalize evalWithAnswerFn h (bgsSignFtsM skSeed gd0) = res at hch
      rcases res with ⟨children, fts⟩
      dsimp only at hch ⊢
      rw [evalWithAnswerFn_signHtLoopEG_gd h skSeed tbl htbl (layerTgt tbl gd0.pos.toNat) gd0 children,
        layerTgt_canon htbl gd0.pos.isLt]
      have hc := signHtLoopE_root_canon h skSeed gd0.pos.toNat children hch
      cases hE : evalWithAnswerFn h (signHtLoopE skSeed (canonTgt h skSeed gd0.pos.toNat) D_LAYERS gd0.pos.toNat
          children [] [] [] []) with
      | inl l =>
        rw [hE] at hc
        dsimp only [sumRight]
        have hne : i ≠ i0 := by
          intro heq; subst heq
          rw [hd] at hdec
          have hgd : gd0 = gd := Option.some.inj hdec
          subst hgd
          exact hgood l hc.1 hc.2
        exact ih (i0 + 1) ⟨i, gd, by omega, by omega, hdec, hgood⟩
      | inr r => simp [sumRight]

theorem evalWithAnswerFn_keygenIdeal_exists (h : Hash) (sk : SecretKey) :
    ∃ pk, evalWithAnswerFn h (keygenIdeal sk) = some pk := by
  have aux : ∀ (m : OracleComp HashSpec (BitVec 256 × List Node × List Node)),
      ∃ pk, evalWithAnswerFn h (do let (root, _, _) ← m; pure (some (pkRootOf root))) = some pk := by
    intro m
    rw [evalWithAnswerFn_bind]
    rcases evalWithAnswerFn h m with ⟨root, a, s⟩
    exact ⟨pkRootOf root, rfl⟩
  exact aux _

theorem evalWithAnswerFn_honest_success_of_sign (href : OutputRefines)
    (h : Hash) (sk : SecretKey) (msg : Message)
    (hsign : (evalWithAnswerFn h (signIdeal (sk, msg))).isSome) :
    (evalWithAnswerFn h (submission.honest sk msg)).success = true := by
  have hkg : (evalWithAnswerFn h (submission.run .keygen sk)).output =
      evalWithAnswerFn h (keygenIdeal sk) := href h .keygen sk
  rcases evalWithAnswerFn_keygenIdeal_exists h sk with ⟨pk, hpk⟩
  have hsg : (evalWithAnswerFn h (submission.run .sign (sk, msg))).output =
      (evalWithAnswerFn h (signIdeal (sk, msg))).map PublicWire.compact :=
    (href h .sign (sk, msg)).trans (PublicScheme.eval_public_sign h (sk, msg))
  cases hsig : evalWithAnswerFn h (signIdeal (sk, msg)) with
  | none => simp [hsig] at hsign
  | some sig =>
    rw [hsig] at hsg
    simp only [Submission.honest, evalWithAnswerFn_bind, hkg, hpk, hsg, Option.map_some, evalWithAnswerFn_pure]
    change (evalWithAnswerFn h (submission.run .verify (msg, pk, PublicWire.compact sig))).output.isSome = true
    rw [href h .verify (msg, pk, PublicWire.compact sig)]
    change (evalWithAnswerFn h
      (verifyIdeal (msg, pk, PublicWire.widen (PublicWire.compact sig)))).isSome = true
    rw [PublicScheme.widen_compact_sign h (sk, msg) sig hsig, Scheme.honest_correct h sk msg pk sig hpk hsig]
    rfl

theorem evalWithAnswerFn_everyMessageSucceeds_of_good (href : OutputRefines) (h : Hash) (sk : SecretKey)
    (hgood : ∀ msg : Message, (evalWithAnswerFn h (signIdeal (sk, msg))).isSome) :
    evalWithAnswerFn h (submission.everyMessageSucceeds sk) = true := by
  have hhon : ∀ msg : Message, (evalWithAnswerFn h (submission.honest sk msg)).success = true :=
    fun msg => evalWithAnswerFn_honest_success_of_sign href h sk msg (hgood msg)
  have loop : ∀ (messages : List Message),
      evalWithAnswerFn h
        (forIn messages true fun msg ok => do
          let result ← submission.honest sk msg
          pure (ForInStep.yield (ok && result.success))) = true := by
    intro messages
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg rest ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hhon, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList


/-! ### 2. Which oracle answers a path rejection depends on -/

/-- A `GoodDigest` with a prescribed in-range position. -/
def gdOf (pos : Nat) (hpos : pos < POS_LIMIT) : GoodDigest where
  pos := BitVec.ofNat 37 pos
  uIdx := ⟨0, by unfold BGS_O; decide⟩
  leaves := fun _ => ⟨0, by unfold BGS_T; decide⟩
  ranks := fun _ => ⟨0, by decide⟩
  inRange := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hpos posLimit_le)]; exact hpos

theorem gdOf_pos (pos : Nat) (hpos : pos < POS_LIMIT) : (gdOf pos hpos).pos.toNat = pos := by
  simp only [gdOf, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hpos posLimit_le)

/-- The canonical HT input children depend only on circuit / `PRF` answers (`tag < 2`). -/
theorem canonCur_congr {h1 h2 : Hash} (heq : ∀ q, queryTag q < 2 → h1 q = h2 q) (skSeed : BitVec 128)
    {l pos : Nat} (hpos : pos < POS_LIMIT) : canonCur h1 skSeed l pos = canonCur h2 skSeed l pos := by
  unfold canonCur
  split_ifs
  · rw [← gdOf_pos pos hpos, ← (evalWithAnswerFn_bgsSignFtsM_spec h1 skSeed (gdOf pos hpos)).1,
      ← (evalWithAnswerFn_bgsSignFtsM_spec h2 skSeed (gdOf pos hpos)).1,
      evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_bgsSignFtsM skSeed _) heq]
  · unfold canonTreeChildren
    rw [evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_treehashM _ _ _ _ _ _ _) heq,
      evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_treehashM _ _ _ _ _ _ _) heq]

/-- Carry1: a tag-0/1 (circuit / `PRF`) query has tag `< 3`. -/
theorem lt3_of_t01 {q : Query} (hq : Ext2899.Ext16b.T01 q) : queryTag q < 3 := by
  unfold Ext2899.Ext16b.T01 TAG_CIRCUIT TAG_PRF at hq; omega

/-- A path rejection only depends on answers of tags `≠ 3` (never on `H_msg`). -/
theorem layerFails_congr_hash {h1 h2 : Hash} (heq : ∀ q, queryTag q ≠ TAG_H_MSG → h1 q = h2 q)
    (skSeed : BitVec 128) {l pos : Nat} (hpos : pos < POS_LIMIT) :
    layerFails h1 skSeed l pos ↔ layerFails h2 skSeed l pos := by
  have hcc := canonCur_congr (fun q hq => heq q (by unfold TAG_H_MSG; omega)) skSeed (l := l) hpos
  have hct := Ext2899.Ext16b.canonTgt_congr (fun q hq => heq q (Ext2899.Ext16b.t01_ne_hmsg hq)) skSeed pos
  rw [layerFails_iff, layerFails_iff, hcc, hct]
  have hq : ∀ c, h1 (wireHWots l (htTree l pos) (htLeaf l pos) c (canonCur h2 skSeed l pos).1
      (canonCur h2 skSeed l pos).2) = h2 (wireHWots l (htTree l pos) (htLeaf l pos) c (canonCur h2 skSeed l pos).1
      (canonCur h2 skSeed l pos).2) := fun c => heq _ (by rw [queryTag_wireHWots]; decide)
  simp only [hq]

/-- All `H_msg` trial queries (every counter `< M_FTS = 2^25`, randomizer, message). -/
noncomputable def Q_fts : Finset Query :=
  (Set.finite_range (fun x : Fin M_FTS × RVal × Message => wireHMsg (rAt x.2.1 x.1.val) x.2.2)).toFinset

/-- All `H_wots` search queries on every in-range path (every layer, counter `< 2^23`, children). -/
noncomputable def Q_ht : Finset Query :=
  (Set.finite_range (fun x : Fin D_LAYERS × Fin POS_LIMIT × Fin (2 ^ 23) × Node × Node =>
    wireHWots x.1.val (htTree x.1.val x.2.1.val) (htLeaf x.1.val x.2.1.val) x.2.2.1.val
      x.2.2.2.1 x.2.2.2.2)).toFinset

theorem mem_Q_fts {c : Nat} (hc : c < M_FTS) (r : RVal) (msg : Message) : wireHMsg (rAt r c) msg ∈ Q_fts := by
  unfold Q_fts
  exact (Set.Finite.mem_toFinset _).mpr ⟨(⟨c, hc⟩, r, msg), rfl⟩

theorem mem_Q_ht {l pos c : Nat} (hl : l < D_LAYERS) (hpos : pos < POS_LIMIT) (hc : c < htMaxCtr l)
    (ch1 ch2 : Node) : wireHWots l (htTree l pos) (htLeaf l pos) c ch1 ch2 ∈ Q_ht := by
  unfold Q_ht
  exact (Set.Finite.mem_toFinset _).mpr
    ⟨(⟨l, hl⟩, ⟨pos, hpos⟩, ⟨c, lt_of_lt_of_le hc (htMaxCtr_le l)⟩, ch1, ch2), rfl⟩


/-! ### 3. Concentration: at least `k` of `n` disjoint query blocks all bad -/

/-- Over a uniform table, `Pr[at least k of the n disjoint R-query blocks Q x are all Bad] ≤ C(n, k) · f^(k R)`
    (union bound over the `k`-subsets of blocks; no independence assumption beyond the uniform table). -/
theorem ratio_count_ge {α : Type} [Fintype α] [DecidableEq α] (n k R : Nat) (Q : Nat → Finset α)
    (hQcard : ∀ x, x < n → (Q x).card = R)
    (hdisj : ∀ x y, x < n → y < n → x ≠ y → Disjoint (Q x) (Q y))
    (Bad : BitVec 256 → Prop) [DecidablePred Bad] :
    (Fintype.card {g : α → BitVec 256 //
        k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, Bad (g q))).card} : ENNReal) /
      (Fintype.card (α → BitVec 256) : ENNReal) ≤
    (n.choose k : ENNReal) * ((Fintype.card {u : BitVec 256 // Bad u} : ENNReal) / 2 ^ 256) ^ (k * R) := by
  classical
  have hsub : (Finset.univ.filter fun g : α → BitVec 256 =>
      k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, Bad (g q))).card) ⊆
      ((Finset.range n).powersetCard k).biUnion
        (fun S => Finset.univ.filter fun g : α → BitVec 256 => ∀ q ∈ S.biUnion Q, Bad (g q)) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hg.2
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨hS.trans (Finset.filter_subset _ _), hcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨x, hx, hqx⟩ := hq
    exact (Finset.mem_filter.mp (hS hx)).2 q hqx
  have hcardS : ∀ S ∈ (Finset.range n).powersetCard k, (S.biUnion Q).card = k * R := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.card_biUnion (fun x hx y hy hxy => hdisj x y (Finset.mem_range.mp (hS.1 hx))
      (Finset.mem_range.mp (hS.1 hy)) hxy)]
    rw [Finset.sum_congr rfl (fun x hx => hQcard x (Finset.mem_range.mp (hS.1 hx))), Finset.sum_const,
      smul_eq_mul, hS.2]
  have hnum : (Fintype.card {g : α → BitVec 256 //
      k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, Bad (g q))).card} : ENNReal) ≤
      ∑ S ∈ (Finset.range n).powersetCard k,
        (Fintype.card {g : α → BitVec 256 // ∀ q ∈ S.biUnion Q, Bad (g q)} : ENNReal) := by
    rw [Fintype.card_subtype]
    calc ((Finset.univ.filter fun g : α → BitVec 256 =>
          k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, Bad (g q))).card).card : ENNReal)
        ≤ ((((Finset.range n).powersetCard k).biUnion
            (fun S => Finset.univ.filter fun g : α → BitVec 256 => ∀ q ∈ S.biUnion Q, Bad (g q))).card : ENNReal) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((∑ S ∈ (Finset.range n).powersetCard k,
            (Finset.univ.filter fun g : α → BitVec 256 => ∀ q ∈ S.biUnion Q, Bad (g q)).card : Nat) : ENNReal) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = _ := by
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun S _ => by rw [Fintype.card_subtype]
  calc (Fintype.card {g : α → BitVec 256 //
        k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, Bad (g q))).card} : ENNReal) /
        (Fintype.card (α → BitVec 256) : ENNReal)
      ≤ (∑ S ∈ (Finset.range n).powersetCard k,
          (Fintype.card {g : α → BitVec 256 // ∀ q ∈ S.biUnion Q, Bad (g q)} : ENNReal)) /
          (Fintype.card (α → BitVec 256) : ENNReal) := ENNReal.div_le_div_right hnum _
    _ = ∑ S ∈ (Finset.range n).powersetCard k,
          (Fintype.card {g : α → BitVec 256 // ∀ q ∈ S.biUnion Q, Bad (g q)} : ENNReal) /
            (Fintype.card (α → BitVec 256) : ENNReal) := by
        rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
        simp_rw [← ENNReal.div_eq_inv_mul]
    _ = ∑ S ∈ (Finset.range n).powersetCard k,
          ((Fintype.card {u : BitVec 256 // Bad u} : ENNReal) / 2 ^ 256) ^ (k * R) :=
        Finset.sum_congr rfl fun S hS => by rw [ratio_fun_forall (S.biUnion Q) Bad, hcardS S hS]
    _ = (n.choose k : ENNReal) * ((Fintype.card {u : BitVec 256 // Bad u} : ENNReal) / 2 ^ 256) ^ (k * R) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_range]


/-! ### 4. The eager table and its splits -/

theorem card_filter_prod {A B : Type} [Fintype A] [Fintype B] (R : A × B → Prop) [DecidablePred R] :
    (Finset.univ.filter R).card = ∑ b : B, (Finset.univ.filter (fun a : A => R (a, b))).card := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm

section Eager
variable (sk : SecretKey)

noncomputable def Dc : Finset Query := footprint (submission.everyMessageSucceeds sk) ∪ Q_fts ∪ Q_ht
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
    layerFails (hOf sk glo gm gw) (skSeedOf sk) l pos ↔ layerFails (hOf sk glo gm' gw) (skSeedOf sk) l pos := by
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
  canonCur (hLo sk glo) (skSeedOf sk) l pos

theorem canonCur_hOf (glo : Dlo sk → BitVec 256) (gm gw) {l pos : Nat} (hpos : pos < POS_LIMIT) :
    canonCur (hOf sk glo gm gw) (skSeedOf sk) l pos = chFix sk glo l pos :=
  canonCur_congr (fun q hq => hOf_tag_lt3 sk glo gm gw q (by omega)) _ hpos

/-- Carry1: the canonical target digits are fixed by the structure answers. -/
theorem canonTgt_hOf (glo : Dlo sk → BitVec 256) (gm gw) (pos : Nat) :
    canonTgt (hOf sk glo gm gw) (skSeedOf sk) pos = canonTgt (hLo sk glo) (skSeedOf sk) pos :=
  Ext2899.Ext16b.canonTgt_congr (fun q hq => hOf_tag_lt3 sk glo gm gw q (lt3_of_t01 hq)) _ pos

/-- Carry1: the block decoder of the layer-`l` block `x`: the dense decoder aimed at the block's target digit
    `Ext16b.tgtX (hLo sk glo) (skSeedOf sk) l x` (fixed by the structure answers). -/
noncomputable def decB (glo : Dlo sk → BitVec 256) (l x : Nat) : BitVec 256 → Option WotsDigits :=
  Carry1.decodeTargetC l (Ext2899.Ext16b.tgtX (hLo sk glo) (skSeedOf sk) l x)

theorem failMass_decB (glo : Dlo sk → BitVec 256) {l : Nat} (hl : l < D_LAYERS) (x : Nat) :
    failMass (decB sk glo l x) = failMass (decodeHWots l) :=
  failMass_decodeTargetC l _ (Ext2899.Ext16b.tgtX_lt _ _ hl x)

/-- Gate carry: the top table is fixed by the structure answers (`topTableM` asks circuit / `PRF` queries only). -/
noncomputable def tblFix (glo : Dlo sk → BitVec 256) : Nat → Nat → BitVec 256 :=
  evalWithAnswerFn (hLo sk glo) (topTableM (skSeedOf sk))

theorem tbl_hOf (glo : Dlo sk → BitVec 256) (gm gw) :
    evalWithAnswerFn (hOf sk glo gm gw) (topTableM (skSeedOf sk)) = tblFix sk glo :=
  evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_topTableM _) (fun q hq => hOf_tag_lt3 sk glo gm gw q (by omega))

theorem topCanon_tblFix (glo : Dlo sk → BitVec 256) (gm gw) :
    TopCanon (hOf sk glo gm gw) (skSeedOf sk) (tblFix sk glo) := by
  rw [← tbl_hOf sk glo gm gw]; exact topTable_canon _ _

/-- Number of layer-`l` prefixes. -/
def nL (l : Nat) : Nat := POS_LIMIT / 2 ^ htBitOffset l

theorem nL_mul {l : Nat} (hl : l < D_LAYERS) : nL l * 2 ^ htBitOffset l = POS_LIMIT := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem rep_lt {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) : x * 2 ^ htBitOffset l < POS_LIMIT := by
  have h := nL_mul hl
  have : x * 2 ^ htBitOffset l < nL l * 2 ^ htBitOffset l := Nat.mul_lt_mul_of_pos_right hx (by positivity)
  omega

theorem rep_div (l x : Nat) : x * 2 ^ htBitOffset l / 2 ^ htBitOffset l = x :=
  Nat.mul_div_cancel x (by positivity)

theorem memQB {l x c : Nat} (hl : l < D_LAYERS) (hx : x < nL l) (hc : c < htMaxCtr l) (ch : Node × Node) :
    wireHWots l (htTree l (x * 2 ^ htBitOffset l)) (htLeaf l (x * 2 ^ htBitOffset l)) c ch.1 ch.2 ∈ Dw sk := by
  have hD : _ ∈ Dc sk := Finset.mem_union_right _ (mem_Q_ht hl (rep_lt hl hx) hc ch.1 ch.2)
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
    layerFails (hOf sk glo gm gw) (skSeedOf sk) l (x * 2 ^ htBitOffset l) ↔
      ∀ q ∈ QB sk glo l x, decB sk glo l x (gw q) = none := by
  rw [layerFails_iff, canonCur_hOf sk glo gm gw (rep_lt hl hx), canonTgt_hOf sk glo gm gw]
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
  (Finset.range (nL l)).filter (fun x => ∀ q ∈ QB sk glo l x, decB sk glo l x (gw q) = none)

/-- The concentration event: some layer has at least `n_l / 16` rejected prefixes. -/
def ConcBad (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) : Prop :=
  ∃ l, l < D_LAYERS ∧ nL l / 16 ≤ (badSet sk glo gw l).card

open Classical in
/-- Outside the concentration event at most a quarter of the positions are rejected on some layer. -/
theorem badPos_card_le (glo : Dlo sk → BitVec 256) (gm gw) (hE : ¬ ConcBad sk glo gw) :
    ((Finset.range POS_LIMIT).filter
      (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo gm gw) (skSeedOf sk) l pos)).card ≤ POS_LIMIT / 4 := by
  classical
  have hlayer : ∀ l, l < D_LAYERS →
      ((Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf sk glo gm gw) (skSeedOf sk) l pos)).card ≤
        POS_LIMIT / 16 := by
    intro l hl
    have hsub : (Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf sk glo gm gw) (skSeedOf sk) l pos) ⊆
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
      refine (layerFails_congr _ _ hl ?_).mp hp.2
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
      (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo gm gw) (skSeedOf sk) l pos) ⊆
      (Finset.range D_LAYERS).biUnion
        (fun l => (Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf sk glo gm gw) (skSeedOf sk) l pos)) := by
    intro pos hp
    rw [Finset.mem_filter] at hp
    obtain ⟨l, hl, hf⟩ := hp.2
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hl, Finset.mem_filter.mpr ⟨hp.1, hf⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.range D_LAYERS).card * (POS_LIMIT / 16) :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun l hl => hlayer l (Finset.mem_range.mp hl))
    _ ≤ POS_LIMIT / 4 := by rw [Finset.card_range]; unfold D_LAYERS POS_LIMIT HT_INST; omega


end Eager

/-! ### 5. Numeric tails -/

theorem nL_div16 {l : Nat} (hl : l < D_LAYERS) : nL l ≤ 16 * (nL l / 16) + 2 ∧ 26 ≤ nL l / 16 := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> (unfold nL POS_LIMIT HT_INST htBitOffset; norm_num)

/-- Layer concentration tail: `C(n, n/16) · fm^(range · n/16) ≤ 2^n · 2^(-30 n/16) ≤ 2^-362`. -/
theorem conc_tail {l : Nat} (hl : l < D_LAYERS) :
    ((nL l).choose (nL l / 16) : ENNReal) * failMass (decodeHWots l) ^ ((nL l / 16) * htMaxCtr l) ≤
      ENNReal.ofReal ((1 / 2) ^ 362) := by
  obtain ⟨h16, h26⟩ := nL_div16 hl
  set k := nL l / 16 with hk
  rw [failMass_decodeHWots_eq, mul_comm k, pow_mul, ← ENNReal.ofReal_pow (fmR_nonneg l),
    ← ENNReal.ofReal_pow (pow_nonneg (fmR_nonneg l) _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hR : fmR l ^ htMaxCtr l ≤ (1 / 2) ^ 30 := by
    have := ht_range_fail l hl; unfold PR_BITS at this; exact this
  have hch : ((nL l).choose k : ℝ) ≤ 4 * 2 ^ (16 * k) := by
    have hpow : (2 : ℝ) ^ nL l ≤ (2 : ℝ) ^ (16 * k + 2) :=
      pow_le_pow_right₀ (by norm_num) h16
    calc ((nL l).choose k : ℝ) ≤ 2 ^ nL l := by exact_mod_cast Nat.choose_le_two_pow (nL l) k
      _ ≤ 2 ^ (16 * k + 2) := hpow
      _ = 4 * 2 ^ (16 * k) := by rw [pow_add]; ring
  calc ((nL l).choose k : ℝ) * (fmR l ^ htMaxCtr l) ^ k
      ≤ 4 * 2 ^ (16 * k) * ((1 / 2) ^ 30) ^ k :=
        mul_le_mul hch (pow_le_pow_left₀ (pow_nonneg (fmR_nonneg l) _) hR k)
          (pow_nonneg (pow_nonneg (fmR_nonneg l) _) _) (by positivity)
    _ = 4 * ((1 / 2) ^ 14) ^ k := by rw [pow_mul, mul_assoc, ← mul_pow]; congr 1; norm_num
    _ ≤ 4 * ((1 / 2) ^ 14) ^ 26 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num) h26) (by norm_num)
    _ = (1 / 2) ^ 362 := by
        rw [← pow_mul, show (14 * 26 : Nat) = 2 + 362 by rfl, pow_add, ← mul_assoc]
        norm_num

/-- Sharpened `p_acc` certificate: `1.49 · 2^188 ≤ HMSG_PASS` (`p_acc ≥ 1.49 · 2^-17`). -/
theorem pacc_cert149 : 149 * 2 ^ 188 ≤ 100 * HMSG_PASS := by
  unfold HMSG_PASS HMSG_MULT T_GATE HT_INST BGS_Q5 BGS_Q4 BGS_NP; norm_num

/-- Per-message tail (no good trial): `2^256 · (1 - 3 p_acc/4)^(2^25) ≤ 2^-150`. -/
theorem msg_tail :
    (2 : ENNReal) ^ 256 * ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) ^ M_FTS ≤
      ENNReal.ofReal ((1 / 2) ^ 150) := by
  have hpw : pwR * (POS_LIMIT : ℝ) = (HMSG_PASS : ℝ) / 2 ^ 205 := by
    unfold pwR POS_LIMIT HMSG_PASS HMSG_MULT T_GATE HT_INST BGS_Q5 BGS_Q4 BGS_NP; norm_num
  have hpacc : (149 : ℝ) / 100 / 2 ^ 17 ≤ (HMSG_PASS : ℝ) / 2 ^ 205 := by
    have := pacc_cert149
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h' : ((149 : ℝ) * 2 ^ 188) ≤ 100 * (HMSG_PASS : ℝ) := by exact_mod_cast this
    nlinarith
  have hq : ((POS_LIMIT / 4 : Nat) : ℝ) = (POS_LIMIT : ℝ) / 4 := by
    unfold POS_LIMIT HT_INST; norm_num
  set y := pwR * (POS_LIMIT : ℝ) * 3 / 4 with hy
  have hbase : fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ) = 1 - y := by
    have := fm_pw_sum
    rw [hq, hy]; linarith
  have hy1 : (447 : ℝ) / 400 / 2 ^ 17 ≤ y := by rw [hy, hpw]; linarith
  have hy0 : 0 ≤ 1 - y := by
    rw [← hbase]; exact add_nonneg fmMsgR_nonneg (mul_nonneg pwR_nonneg (Nat.cast_nonneg _))
  rw [hbase, ← ENNReal.ofReal_pow hy0, show (2 : ENNReal) ^ 256 = ENNReal.ofReal (2 ^ 256) by
    rw [ENNReal.ofReal_pow (by norm_num)]; simp, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hexp : (1 - y) ^ M_FTS ≤ Real.exp (-(M_FTS * y)) := by
    calc (1 - y) ^ M_FTS ≤ Real.exp (-y) ^ M_FTS :=
          pow_le_pow_left₀ hy0 (by linarith [Real.add_one_le_exp (-y)]) _
      _ = Real.exp (-(M_FTS * y)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hMy : (282 : ℝ) ≤ M_FTS * y := by
    unfold M_FTS; push_cast
    nlinarith
  have hl2 := Real.log_two_lt_d9
  calc (2 : ℝ) ^ 256 * (1 - y) ^ M_FTS ≤ 2 ^ 256 * Real.exp (-282) :=
        mul_le_mul_of_nonneg_left (hexp.trans (Real.exp_le_exp.mpr (by linarith))) (by positivity)
    _ = Real.exp (256 * Real.log 2 - 282) := by
        rw [Real.exp_sub, Real.exp_neg]
        rw [show (256 : ℝ) * Real.log 2 = ((256 : Nat) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
          Real.exp_log (by norm_num)]
        ring
    _ ≤ Real.exp (150 * Real.log (1 / 2)) := by
        apply Real.exp_le_exp.mpr
        rw [one_div, Real.log_inv]; nlinarith
    _ = (1 / 2) ^ 150 := by
        rw [show (150 : ℝ) * Real.log (1 / 2) = ((150 : Nat) : ℝ) * Real.log (1 / 2) by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-! ### 6. SIGN-CAP: hitting patterns before the first good answer (generic counting) -/

/-- `EB G As us`: before the first `G`-answer of `us`, the answers hit `A₁, A₂, …` (the list `As`) in this order, as a
    subsequence. -/
def EBaux {U : Type} (G : U → Prop) (A : U → Prop) (K : List U → Prop) : List U → Prop
  | [] => False
  | u :: us => (A u ∧ K us) ∨ (¬ G u ∧ EBaux G A K us)

/-- `EB G As us` (recursion on the pattern list `As`; the answer list is only inspected through `EBaux`). -/
def EB {U : Type} (G : U → Prop) : List (U → Prop) → List U → Prop
  | [], _ => True
  | A :: As, us => EBaux G A (EB G As) us

/-- Fixing one coordinate `q ∉ qs` of a uniform table is independent of the coordinates `qs`. -/
theorem card_head_split {α : Type} [Fintype α] [DecidableEq α] (q : α) (qs : List α) (hq : q ∉ qs)
    (P : BitVec 256 → Prop) [DecidablePred P] (Q : List (BitVec 256) → Prop) [DecidablePred Q] :
    (Fintype.card {g : α → BitVec 256 // P (g q) ∧ Q (qs.map g)} : ENNReal) * 2 ^ 256 =
      (Fintype.card {u : BitVec 256 // P u} : ENNReal) * Fintype.card {g : α → BitVec 256 // Q (qs.map g)} := by
  classical
  have hmap : ∀ (g : α → BitVec 256) (u : BitVec 256), qs.map (Function.update g q u) = qs.map g := by
    intro g u
    apply List.map_congr_left
    intro a ha
    have hne : a ≠ q := fun h => hq (h ▸ ha)
    exact Function.update_of_ne hne u g
  have e : ∀ P' : BitVec 256 → Prop, {g : α → BitVec 256 // P' (g q) ∧ Q (qs.map g)} ≃
      {u : BitVec 256 // P' u} × {g : α → BitVec 256 // g q = 0 ∧ Q (qs.map g)} := fun P' => {
    toFun := fun g => (⟨g.1 q, g.2.1⟩, ⟨Function.update g.1 q 0, Function.update_self q 0 g.1,
      by rw [hmap]; exact g.2.2⟩)
    invFun := fun p => ⟨Function.update p.2.1 q p.1.1, by rw [Function.update_self]; exact p.1.2,
      by rw [hmap]; exact p.2.2.2⟩
    left_inv := fun g => by
      apply Subtype.ext
      simp only [Function.update_idem, Function.update_eq_self]
    right_inv := fun p => by
      rcases p with ⟨⟨u, hu⟩, ⟨g, hg0, hgQ⟩⟩
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · exact Function.update_self q u g
      · show Function.update (Function.update g q u) q 0 = g
        rw [Function.update_idem]
        funext a
        by_cases ha : a = q
        · subst ha; rw [Function.update_self, hg0]
        · rw [Function.update_of_ne ha] }
  have h1 := Fintype.card_congr (e P)
  have h2 : Fintype.card {g : α → BitVec 256 // Q (qs.map g)} =
      Fintype.card {u : BitVec 256 // True} * Fintype.card {g : α → BitVec 256 // g q = 0 ∧ Q (qs.map g)} := by
    rw [← Fintype.card_prod, ← Fintype.card_congr (e (fun _ => True))]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun g => by simp))
  have h3 : Fintype.card {u : BitVec 256 // True} = 2 ^ 256 := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)), card_bitVec_any]
  rw [h1, Fintype.card_prod, h2, h3]
  push_cast
  ring

theorem eb_alg (cA cG cnG P T : ENNReal) (hcG0 : cG ≠ 0) (hcGt : cG ≠ ⊤) :
    cA * (P * T) + cnG * (cA / cG * P * T) = cA / cG * P * T * (cG + cnG) := by
  have hx : cA / cG * cG = cA := ENNReal.div_mul_cancel hcG0 hcGt
  generalize cA / cG = x at hx ⊢
  subst hx
  ring

open Classical in
/-- **First-good pattern bound.** Over a uniform table and distinct trial queries `qs`, the probability that the
    answers hit `A₁, …, A_m` in order before the first `G`-answer is `≤ ∏ |A_i| / |G|` (each `A_i` disjoint from
    `G`). Induction over `qs`: the head answer either is used for `A₁`, or is not good. -/
theorem card_EB_le {α : Type} [Fintype α] [DecidableEq α] (G : BitVec 256 → Prop)
    (hG : Fintype.card {u : BitVec 256 // G u} ≠ 0) :
    ∀ (qs : List α), qs.Nodup → ∀ (As : List (BitVec 256 → Prop)), (∀ A ∈ As, ∀ u, A u → ¬ G u) →
      (Fintype.card {g : α → BitVec 256 // EB G As (qs.map g)} : ENNReal) ≤
        (As.map (fun A => (Fintype.card {u : BitVec 256 // A u} : ENNReal) /
          (Fintype.card {u : BitVec 256 // G u} : ENNReal))).prod * (Fintype.card (α → BitVec 256) : ENNReal) := by
  intro qs
  induction qs with
  | nil =>
    intro _ As _
    cases As with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul]
      exact_mod_cast Fintype.card_subtype_le _
    | cons A As =>
      have h0 : Fintype.card {g : α → BitVec 256 // EB G (A :: As) (List.map g [])} = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun g => g.2⟩
      rw [h0, Nat.cast_zero]; exact bot_le
  | cons q qs ih =>
    intro hnd As hAs
    have hq : q ∉ qs := (List.nodup_cons.mp hnd).1
    have hnd' : qs.Nodup := (List.nodup_cons.mp hnd).2
    cases As with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul]
      exact_mod_cast Fintype.card_subtype_le _
    | cons A As =>
      have hcG0 : (Fintype.card {u : BitVec 256 // G u} : ENNReal) ≠ 0 := by exact_mod_cast hG
      have hcGt : (Fintype.card {u : BitVec 256 // G u} : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      have ih1 := ih hnd' As (fun A' hA' => hAs A' (List.mem_cons_of_mem _ hA'))
      have ih2 := ih hnd' (A :: As) hAs
      simp only [List.map_cons, List.prod_cons] at ih2 ⊢
      have hsub : Fintype.card {g : α → BitVec 256 // EB G (A :: As) ((q :: qs).map g)} ≤
          Fintype.card {g : α → BitVec 256 // A (g q) ∧ EB G As (qs.map g)} +
            Fintype.card {g : α → BitVec 256 // ¬ G (g q) ∧ EB G (A :: As) (qs.map g)} := by
        rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
        intro g hg
        rw [Finset.mem_filter] at hg
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        exact (hg.2 : (A (g q) ∧ EB G As (qs.map g)) ∨ (¬ G (g q) ∧ EB G (A :: As) (qs.map g))).elim
          (fun h => Or.inl ⟨Finset.mem_univ _, h⟩) (fun h => Or.inr ⟨Finset.mem_univ _, h⟩)
      have h1 := card_head_split q qs hq A (EB G As)
      have h2 := card_head_split q qs hq (fun u => ¬ G u) (EB G (A :: As))
      beta_reduce at h1 h2
      have hNsum : (Fintype.card {u : BitVec 256 // G u} : ENNReal) +
          (Fintype.card {u : BitVec 256 // ¬ G u} : ENNReal) = 2 ^ 256 := by
        have hc := Fintype.card_subtype_compl (fun u : BitVec 256 => G u)
        have hle := Fintype.card_subtype_le (fun u : BitVec 256 => G u)
        rw [card_bitVec_any] at hc hle
        have : Fintype.card {u : BitVec 256 // G u} + Fintype.card {u : BitVec 256 // ¬ G u} = 2 ^ 256 := by
          omega
        exact_mod_cast this
      have hN0 : (2 : ENNReal) ^ 256 ≠ 0 := pow_ne_zero _ two_ne_zero
      have hNt : (2 : ENNReal) ^ 256 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      refine (ENNReal.mul_le_mul_iff_left hN0 hNt).mp ?_
      calc (Fintype.card {g : α → BitVec 256 // EB G (A :: As) ((q :: qs).map g)} : ENNReal) * 2 ^ 256
          ≤ ((Fintype.card {g : α → BitVec 256 // A (g q) ∧ EB G As (qs.map g)} : ENNReal) +
              Fintype.card {g : α → BitVec 256 // ¬ G (g q) ∧ EB G (A :: As) (qs.map g)}) * 2 ^ 256 := by
            gcongr; exact_mod_cast hsub
        _ = (Fintype.card {u : BitVec 256 // A u} : ENNReal) *
              Fintype.card {g : α → BitVec 256 // EB G As (qs.map g)} +
            (Fintype.card {u : BitVec 256 // ¬ G u} : ENNReal) *
              Fintype.card {g : α → BitVec 256 // EB G (A :: As) (qs.map g)} := by
            rw [add_mul, h1, h2]
        _ ≤ _ := add_le_add (mul_le_mul' le_rfl ih1) (mul_le_mul' le_rfl ih2)
        _ = _ := by rw [eb_alg _ _ _ _ _ hcG0 hcGt, hNsum]

/-! ### 7. SIGN-CAP: block patterns and the integer potential -/

/-- Blocks `(l, x)`: layer `l < 4`, layer-`l` prefix `x < n_l`. -/
def Blocks : Finset (Nat × Nat) :=
  ((Finset.range D_LAYERS) ×ˢ (Finset.range POS_LIMIT)).filter (fun b => b.2 < nL b.1)

theorem mem_Blocks {b : Nat × Nat} : b ∈ Blocks ↔ b.1 < D_LAYERS ∧ b.2 < nL b.1 := by
  unfold Blocks
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, lt_of_lt_of_le h3 (by unfold nL; exact Nat.div_le_self _ _)⟩, h3⟩

/-- A block may be (newly) counted under memo `m`: its layer-`2/3` prefix is not memoized. -/
def okB (m : MemoPR) (b : Nat × Nat) : Prop := (b.1 = 2 → b.2 ∉ m.b2) ∧ (b.1 = 3 → b.2 ∉ m.b3)

/-- Memo update by a counted block (`memoAdd` on prefixes). -/
def memoB (m : MemoPR) (b : Nat × Nat) : MemoPR :=
  if b.1 = 2 then { m with b2 := insert b.2 m.b2 }
  else if b.1 = 3 then { m with b3 := insert b.2 m.b3 } else m

theorem memoB_eq (m : MemoPR) (l pos : Nat) : memoB m (l, memoIdx l pos) = memoAdd m l pos := by
  unfold memoB memoAdd
  dsimp only
  split_ifs with h2 h3
  · subst h2; rfl
  · subst h3; rfl
  · rfl

theorem mem_memoB_b2 {m : MemoPR} {b : Nat × Nat} {x : Nat} (hx : x ∈ m.b2 ∨ (b.1 = 2 ∧ x = b.2)) :
    x ∈ (memoB m b).b2 := by
  unfold memoB
  by_cases h2 : b.1 = 2
  · rw [if_pos h2]; dsimp only; rw [Finset.mem_insert]; tauto
  · rw [if_neg h2]
    have hx' : x ∈ m.b2 := by tauto
    by_cases h3 : b.1 = 3
    · rw [if_pos h3]; exact hx'
    · rw [if_neg h3]; exact hx'

theorem mem_memoB_b3 {m : MemoPR} {b : Nat × Nat} {x : Nat} (hx : x ∈ m.b3 ∨ (b.1 = 3 ∧ x = b.2)) :
    x ∈ (memoB m b).b3 := by
  unfold memoB
  by_cases h2 : b.1 = 2
  · rw [if_pos h2]
    have hx' : x ∈ m.b3 := by rcases hx with h | ⟨h, _⟩; exact h; omega
    exact hx'
  · rw [if_neg h2]
    by_cases h3 : b.1 = 3
    · rw [if_pos h3]; dsimp only; rw [Finset.mem_insert]; tauto
    · rw [if_neg h3]
      have hx' : x ∈ m.b3 := by tauto
      exact hx'

open Classical in
/-- Valid counted-block patterns of length `n` from memo `m` (layer-`2/3` blocks pairwise distinct and unmemoized). -/
noncomputable def Pats : MemoPR → Nat → Finset (List (Nat × Nat))
  | _, 0 => {[]}
  | m, n + 1 => (Blocks.filter (okB m)).biUnion
      (fun b => (Pats (memoB m b) n).map ⟨List.cons b, List.cons_injective⟩)

theorem mem_Pats_cons {m : MemoPR} {n : Nat} {b : Nat × Nat} {β : List (Nat × Nat)} :
    b :: β ∈ Pats m (n + 1) ↔ b ∈ Blocks ∧ okB m b ∧ β ∈ Pats (memoB m b) n := by
  classical
  simp only [Pats, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
    List.cons.injEq]
  constructor
  · rintro ⟨b', ⟨hb', hok⟩, β', hβ', rfl, rfl⟩; exact ⟨hb', hok, hβ'⟩
  · rintro ⟨hb, hok, hβ⟩; exact ⟨b, ⟨hb, hok⟩, β, hβ, rfl, rfl⟩

theorem Pats_props : ∀ (n : Nat) (m : MemoPR) (β : List (Nat × Nat)), β ∈ Pats m n →
    β.length = n ∧ ∀ b ∈ β, b ∈ Blocks := by
  intro n
  induction n with
  | zero =>
    intro m β hβ
    simp only [Pats, Finset.mem_singleton] at hβ
    subst hβ; simp
  | succ n ih =>
    intro m β hβ
    cases β with
    | nil =>
      simp only [Pats, Finset.mem_biUnion, Finset.mem_map] at hβ
      obtain ⟨b, _, β', _, h⟩ := hβ
      exact absurd h (List.cons_ne_nil _ _)
    | cons b β =>
      rw [mem_Pats_cons] at hβ
      obtain ⟨hlen, hall⟩ := ih _ β hβ.2.2
      refine ⟨by simp [hlen], fun b' hb' => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | h
      · exact hβ.1
      · exact hall b' h

open Classical in
theorem sum_Pats_succ (m : MemoPR) (n : Nat) (f : List (Nat × Nat) → ENNReal) :
    ∑ β ∈ Pats m (n + 1), f β = ∑ b ∈ Blocks.filter (okB m), ∑ β ∈ Pats (memoB m b) n, f (b :: β) := by
  classical
  rw [Pats, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun b _ => Finset.sum_map _ _ _
  · intro b1 _ b2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro β h1 h2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨β1, _, rfl⟩ := h1
    obtain ⟨β2, _, h⟩ := h2
    exact hne (List.cons.inj h).1.symm

attribute [irreducible] Pats Blocks

/-- Integer potential: `Ncap 0 j = 1`, `Ncap (n+1) j = (330 + 512 j) Ncap n j + 105 Ncap n (j+1)`
    (`330 = 15 + 3·105`: repeat weight of `≤ 15` layer-`0` blocks plus fresh layers `0, 2, 3`; `512 j`: repeats
    of `j` layer-`1` blocks; `105 ≥ POS_LIMIT · 2^-30 = 104.5` per fresh layer). -/
def Ncap : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, j => (330 + 512 * j) * Ncap n j + 105 * Ncap n (j + 1)

/-- Number of positions under a block (`2^offset_l`). -/
def bw (b : Nat × Nat) : Nat := 2 ^ htBitOffset b.1

/-- Per-block rejection bound `2^-30`. -/
noncomputable def qq : ENNReal := ((2 : ENNReal) ^ 30)⁻¹

/-- `qq ^ (#new blocks along β, starting from the seen set D)`. -/
noncomputable def qpow : Finset (Nat × Nat) → List (Nat × Nat) → ENNReal
  | _, [] => 1
  | D, b :: β => (if b ∈ D then 1 else qq) * qpow (insert b D) β

theorem card_insert_sdiff (b : Nat × Nat) (s D : Finset (Nat × Nat)) :
    ((insert b s) \ D).card = (if b ∈ D then 0 else 1) + (s \ insert b D).card := by
  by_cases hb : b ∈ D
  · rw [if_pos hb, zero_add, Finset.insert_eq_of_mem hb, Finset.insert_sdiff_of_mem s hb]
  · rw [if_neg hb, Finset.insert_sdiff_of_notMem s hb, Finset.sdiff_insert,
      ← Finset.card_erase_add_one (Finset.mem_insert_self b (s \ D)), Finset.erase_insert_eq_erase]
    ring

theorem qpow_eq : ∀ (β : List (Nat × Nat)) (D : Finset (Nat × Nat)), qpow D β = qq ^ (β.toFinset \ D).card := by
  intro β
  induction β with
  | nil => intro D; simp [qpow]
  | cons b β ih =>
    intro D
    rw [qpow, ih, List.toFinset_cons, card_insert_sdiff, pow_add]
    split_ifs <;> simp

/-- Weight of the layer-`0/1` blocks of a seen set (their repeat mass). -/
def WD (D : Finset (Nat × Nat)) : Nat := ∑ b ∈ D.filter (fun b => b.1 < 2), bw b

theorem WD_insert {D : Finset (Nat × Nat)} {b : Nat × Nat} (hb : b ∉ D) :
    WD (insert b D) = WD D + (if b.1 < 2 then bw b else 0) := by
  unfold WD
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by rw [Finset.mem_filter]; tauto)]; ring
  · rw [add_zero]

theorem sum_Blocks (g : Nat → ENNReal) :
    ∑ b ∈ Blocks, g b.1 = ∑ l ∈ Finset.range D_LAYERS, (nL l : ENNReal) * g l := by
  unfold Blocks
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun l hl => ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hle : nL l ≤ POS_LIMIT := by unfold nL; exact Nat.div_le_self _ _
  have hfil : (Finset.range POS_LIMIT).filter (fun x => x < nL l) = Finset.range (nL l) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfil, Finset.card_range]

theorem pos_qq : (POS_LIMIT : ENNReal) * qq ≤ 105 := by
  unfold qq
  have h : (POS_LIMIT : ENNReal) ≤ 105 * 2 ^ 30 := by
    unfold POS_LIMIT HT_INST; norm_num
  calc (POS_LIMIT : ENNReal) * ((2 : ENNReal) ^ 30)⁻¹
      ≤ (105 * 2 ^ 30) * ((2 : ENNReal) ^ 30)⁻¹ := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 105 := by
        rw [mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), mul_one]

theorem nL_bw_qq {l : Nat} (hl : l < D_LAYERS) :
    (nL l : ENNReal) * ((2 ^ htBitOffset l : Nat) : ENNReal) * qq ≤ 105 := by
  rw [← Nat.cast_mul, nL_mul hl]
  exact pos_qq

open Classical in
/-- **Pattern sum.** `∑_{β ∈ Pats m n} ∏ |β_i| · qq^{#new blocks} ≤ Ncap n j` under the seen-set invariants. -/
theorem patsum_le : ∀ (n : Nat) (m : MemoPR) (D : Finset (Nat × Nat)) (j : Nat),
    (∀ b ∈ D, b.1 = 2 → b.2 ∈ m.b2) → (∀ b ∈ D, b.1 = 3 → b.2 ∈ m.b3) → (∀ b ∈ D, b.1 < D_LAYERS) →
    WD D + n ≤ 512 * j + 15 →
    ∑ β ∈ Pats m n, (β.map (fun b => (bw b : ENNReal))).prod * qpow D β ≤ (Ncap n j : ENNReal) := by
  intro n
  induction n with
  | zero =>
    intro m D j _ _ _ _
    simp [Pats, qpow, Ncap]
  | succ n ih =>
    intro m D j h2 h3 hL hW
    classical
    rw [sum_Pats_succ]
    let j' : Nat × Nat → Nat := fun b => if b ∉ D ∧ b.1 = 1 then j + 1 else j
    have hb : ∀ b ∈ Blocks.filter (okB m),
        ∑ β ∈ Pats (memoB m b) n, ((b :: β).map (fun b => (bw b : ENNReal))).prod * qpow D (b :: β) ≤
          (bw b : ENNReal) * (if b ∈ D then 1 else qq) * (Ncap n (j' b) : ENNReal) := by
      intro b hbm
      obtain ⟨hbB, _⟩ := Finset.mem_filter.mp hbm
      have hbB' := mem_Blocks.mp hbB
      have hrw : ∀ β : List (Nat × Nat), ((b :: β).map (fun b => (bw b : ENNReal))).prod * qpow D (b :: β) =
          (bw b : ENNReal) * (if b ∈ D then 1 else qq) *
            ((β.map (fun b => (bw b : ENNReal))).prod * qpow (insert b D) β) := by
        intro β; simp only [List.map_cons, List.prod_cons, qpow]; ring
      rw [Finset.sum_congr rfl (fun β _ => hrw β), ← Finset.mul_sum]
      refine mul_le_mul' le_rfl (ih (memoB m b) (insert b D) (j' b) ?_ ?_ ?_ ?_)
      · intro b' hb' hb'2
        rcases Finset.mem_insert.mp hb' with rfl | hD
        · exact mem_memoB_b2 (Or.inr ⟨hb'2, rfl⟩)
        · exact mem_memoB_b2 (Or.inl (h2 b' hD hb'2))
      · intro b' hb' hb'3
        rcases Finset.mem_insert.mp hb' with rfl | hD
        · exact mem_memoB_b3 (Or.inr ⟨hb'3, rfl⟩)
        · exact mem_memoB_b3 (Or.inl (h3 b' hD hb'3))
      · intro b' hb'
        rcases Finset.mem_insert.mp hb' with rfl | hD
        · exact hbB'.1
        · exact hL b' hD
      · by_cases hbD : b ∈ D
        · rw [Finset.insert_eq_of_mem hbD]
          have : j' b = j := if_neg (fun h => h.1 hbD)
          rw [this]; omega
        · rw [WD_insert hbD]
          have hcases : b.1 = 0 ∨ b.1 = 1 ∨ 2 ≤ b.1 := by omega
          rcases hcases with h0 | h1 | h2'
          · have : j' b = j := if_neg (fun h => by omega)
            have hbw : bw b = 1 := by unfold bw; rw [h0]; rfl
            rw [this, if_pos (by omega), hbw]; omega
          · have : j' b = j + 1 := if_pos ⟨hbD, h1⟩
            have hbw : bw b = 512 := by unfold bw; rw [h1]; rfl
            rw [this, if_pos (by omega), hbw]; omega
          · have : j' b = j := if_neg (fun h => by omega)
            rw [this, if_neg (by omega)]; omega
    refine le_trans (Finset.sum_le_sum hb) ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Blocks.filter (okB m)) (fun b => b ∈ D)]
    -- repeated blocks: layer 0/1 only
    have hrep : ∑ b ∈ (Blocks.filter (okB m)).filter (fun b => b ∈ D),
        (bw b : ENNReal) * (if b ∈ D then 1 else qq) * (Ncap n (j' b) : ENNReal) ≤
          ((512 * j + 15 : Nat) : ENNReal) * (Ncap n j : ENNReal) := by
      have hsub : (Blocks.filter (okB m)).filter (fun b => b ∈ D) ⊆ D.filter (fun b => b.1 < 2) := by
        intro b hb
        simp only [Finset.mem_filter] at hb ⊢
        obtain ⟨⟨_, hok2, hok3⟩, hbD⟩ := hb
        refine ⟨hbD, ?_⟩
        have hl4 := hL b hbD
        by_contra hge
        have hcases : b.1 = 2 ∨ b.1 = 3 := by unfold D_LAYERS at hl4; omega
        rcases hcases with h | h
        · exact hok2 h (h2 b hbD h)
        · exact hok3 h (h3 b hbD h)
      calc ∑ b ∈ (Blocks.filter (okB m)).filter (fun b => b ∈ D),
            (bw b : ENNReal) * (if b ∈ D then 1 else qq) * (Ncap n (j' b) : ENNReal)
          = ∑ b ∈ (Blocks.filter (okB m)).filter (fun b => b ∈ D), (bw b : ENNReal) * (Ncap n j : ENNReal) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hbD : b ∈ D := (Finset.mem_filter.mp hb).2
            have : j' b = j := if_neg (fun h => h.1 hbD)
            rw [if_pos hbD, mul_one, this]
        _ ≤ ∑ b ∈ D.filter (fun b => b.1 < 2), (bw b : ENNReal) * (Ncap n j : ENNReal) :=
            Finset.sum_le_sum_of_subset hsub
        _ = (WD D : ENNReal) * (Ncap n j : ENNReal) := by
            rw [← Finset.sum_mul, WD, Nat.cast_sum]
        _ ≤ ((512 * j + 15 : Nat) : ENNReal) * (Ncap n j : ENNReal) := by
            gcongr; exact_mod_cast (show WD D ≤ 512 * j + 15 by omega)
    -- fresh blocks
    have hfresh : ∑ b ∈ (Blocks.filter (okB m)).filter (fun b => ¬ b ∈ D),
        (bw b : ENNReal) * (if b ∈ D then 1 else qq) * (Ncap n (j' b) : ENNReal) ≤
          ∑ b ∈ Blocks, ((2 ^ htBitOffset b.1 : Nat) : ENNReal) * qq *
            (Ncap n (if b.1 = 1 then j + 1 else j) : ENNReal) := by
      calc ∑ b ∈ (Blocks.filter (okB m)).filter (fun b => ¬ b ∈ D),
            (bw b : ENNReal) * (if b ∈ D then 1 else qq) * (Ncap n (j' b) : ENNReal)
          = ∑ b ∈ (Blocks.filter (okB m)).filter (fun b => ¬ b ∈ D), ((2 ^ htBitOffset b.1 : Nat) : ENNReal) * qq *
              (Ncap n (if b.1 = 1 then j + 1 else j) : ENNReal) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hbD : b ∉ D := (Finset.mem_filter.mp hb).2
            have : j' b = if b.1 = 1 then j + 1 else j := by
              by_cases h1 : b.1 = 1
              · rw [if_pos h1]; exact if_pos ⟨hbD, h1⟩
              · rw [if_neg h1]; exact if_neg (fun h => h1 h.2)
            rw [if_neg hbD, this]; rfl
        _ ≤ _ := Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hBl : ∑ b ∈ Blocks, ((2 ^ htBitOffset b.1 : Nat) : ENNReal) * qq *
        (Ncap n (if b.1 = 1 then j + 1 else j) : ENNReal) ≤
          105 * (Ncap n j : ENNReal) + 105 * (Ncap n (j + 1) : ENNReal) + 105 * (Ncap n j : ENNReal) +
            105 * (Ncap n j : ENNReal) := by
      have e : ∀ l, l < D_LAYERS → (nL l : ENNReal) * (((2 ^ htBitOffset l : Nat) : ENNReal) * qq *
          (Ncap n (if l = 1 then j + 1 else j) : ENNReal)) ≤ 105 * (Ncap n (if l = 1 then j + 1 else j) : ENNReal) := by
        intro l hl
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (nL_bw_qq hl) (by positivity)
      rw [sum_Blocks (fun l => ((2 ^ htBitOffset l : Nat) : ENNReal) * qq *
        (Ncap n (if l = 1 then j + 1 else j) : ENNReal))]
      refine le_trans (Finset.sum_le_sum fun l hl => e l (Finset.mem_range.mp hl)) ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, D_LAYERS]
      simp
    calc _ ≤ ((512 * j + 15 : Nat) : ENNReal) * (Ncap n j : ENNReal) +
          (105 * (Ncap n j : ENNReal) + 105 * (Ncap n (j + 1) : ENNReal) + 105 * (Ncap n j : ENNReal) +
            105 * (Ncap n j : ENNReal)) := add_le_add hrep (hfresh.trans hBl)
      _ = (Ncap (n + 1) j : ENNReal) := by
          simp only [Ncap]; push_cast; ring

/-- Numeric cap tail: `2^256 · Ncap 15 0 / G0^15 ≤ 2^-129` (`G0 = 3/4 · POS_LIMIT`; exactly `2^-132.7`). -/
theorem cap_num : Ncap 15 0 * 2 ^ 385 ≤ (POS_LIMIT - POS_LIMIT / 4) ^ 15 := by
  unfold POS_LIMIT HT_INST
  decide +kernel

/-- `u` decodes to an in-range position satisfying `P`. -/
def DecPos (P : Nat → Prop) (u : BitVec 256) : Prop := ∃ gd, decodeHMsg u = some gd ∧ P gd.pos.toNat

theorem M_FTS_le27 : M_FTS ≤ 2 ^ 27 := by unfold M_FTS; norm_num

open Classical in
theorem prod_ite_le (P : (Nat × Nat) → Prop) (w r : (Nat × Nat) → ENNReal) (c : ENNReal) :
    ∀ β : List (Nat × Nat), (∀ b ∈ β, r b ≤ (if P b then w b else 0) * c) →
      (β.map r).prod ≤ (if ∀ b ∈ β, P b then (β.map w).prod else 0) * c ^ β.length := by
  intro β
  induction β with
  | nil => intro _; simp
  | cons b β ih =>
    intro h
    have hb := h b List.mem_cons_self
    have hrest := ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.forall_mem_cons]
    calc r b * (β.map r).prod
        ≤ ((if P b then w b else 0) * c) * ((if ∀ b ∈ β, P b then (β.map w).prod else 0) * c ^ β.length) :=
          mul_le_mul' hb hrest
      _ = _ := by
          by_cases h1 : P b <;> by_cases h2 : (∀ b ∈ β, P b) <;> simp [h1, h2, pow_succ] <;> ring

open Classical in
theorem prod_ite_le' (P : (Nat × Nat) → Prop) (w r : (Nat × Nat) → ENNReal) (c : ENNReal)
    (β : List (Nat × Nat)) (n : Nat) (hn : β.length = n) (h : ∀ b ∈ β, r b ≤ (if P b then w b else 0) * c) :
    (β.map r).prod ≤ (if ∀ b ∈ β, P b then (β.map w).prod else 0) * c ^ n := by
  subst hn; exact prod_ite_le P w r c β h

open Classical in
/-- Exact count of `H_msg` answers decoding to a position satisfying `P`. -/
theorem card_decode_pos (P : Nat → Prop) :
    (Fintype.card {u : BitVec 256 // DecPos P u} : ENNReal) =
      (HMSG_MULT : ENNReal) * (((2 ^ 51 * BGS_NP ^ 8 : Nat) : ENNReal) * ((Finset.range POS_LIMIT).filter P).card) := by
  unfold DecPos
  rw [Fintype.card_subtype]
  have hsplit : ∀ u : BitVec 256, (if ∃ gd, decodeHMsg u = some gd ∧ P gd.pos.toNat then (1 : ENNReal) else 0) =
      ∑ gd : GoodDigest, if decodeHMsg u = some gd then (if P gd.pos.toNat then (1 : ENNReal) else 0) else 0 := by
    intro u
    cases hd : decodeHMsg u with
    | none => simp
    | some gd0 =>
      simp only [Option.some.injEq, exists_eq_left', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h1 : ((Finset.univ.filter fun u : BitVec 256 => ∃ gd, decodeHMsg u = some gd ∧ P gd.pos.toNat).card : ENNReal) =
      ∑ u : BitVec 256, (if ∃ gd, decodeHMsg u = some gd ∧ P gd.pos.toNat then (1 : ENNReal) else 0) := by
    rw [Finset.sum_boole]
  rw [h1, Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_comm]
  have hfib : ∀ gd : GoodDigest, ∑ u : BitVec 256,
      (if decodeHMsg u = some gd then (if P gd.pos.toNat then (1 : ENNReal) else 0) else 0) =
        (HMSG_FIBER : ENNReal) * (if P gd.pos.toNat then 1 else 0) := by
    intro gd
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, card_decodeHMsg_fiber]
  rw [Finset.sum_congr rfl (fun gd _ => hfib gd), ← Finset.mul_sum,
    sum_goodDigest_pos (fun pos => if P pos then (1 : ENNReal) else 0), Finset.sum_boole,
    ← mul_assoc (HMSG_FIBER : ENNReal), ← Nat.cast_mul, hmsg_fiber_mul_card, Nat.cast_mul, mul_assoc]

open Classical in
/-- Exact count of tables whose values on `T` satisfy per-coordinate predicates. -/
theorem card_fun_forall_dep {α : Type} [Fintype α] [DecidableEq α] (T : Finset α) (Bad : α → BitVec 256 → Prop) :
    (Fintype.card {g : α → BitVec 256 // ∀ x ∈ T, Bad x (g x)} : ENNReal) =
      (∏ x ∈ T, (Fintype.card {u : BitVec 256 // Bad x u} : ENNReal) / 2 ^ 256) *
        Fintype.card (α → BitVec 256) := by
  let e : {g : α → BitVec 256 // ∀ x ∈ T, Bad x (g x)} ≃
      ((x : {x : α // x ∈ T}) → {u : BitVec 256 // Bad x.1 u}) × ({x : α // x ∉ T} → BitVec 256) := {
    toFun := fun g => (fun x => ⟨g.1 x.1, g.2 x.1 x.2⟩, fun x => g.1 x.1)
    invFun := fun p => ⟨fun x => if h : x ∈ T then (p.1 ⟨x, h⟩).1 else p.2 ⟨x, h⟩,
      fun x hx => by simp only [hx, ↓reduceDIte]; exact (p.1 ⟨x, hx⟩).2⟩
    left_inv := fun g => by
      apply Subtype.ext; funext x
      by_cases hx : x ∈ T <;> simp [hx]
    right_inv := fun p => by
      rcases p with ⟨f1, f2⟩
      apply Prod.ext
      · funext ⟨x, hx⟩; apply Subtype.ext; simp [hx]
      · funext ⟨x, hx⟩; simp [hx] }
  have hN0 : (2 : ENNReal) ^ 256 ≠ 0 := pow_ne_zero _ two_ne_zero
  have hNt : (2 : ENNReal) ^ 256 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hcT : Fintype.card {x : α // x ∉ T} = Fintype.card α - T.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hle : T.card ≤ Fintype.card α := Finset.card_le_univ T
  have hsplit : ((2 : ENNReal) ^ 256) ^ Fintype.card α =
      ((2 : ENNReal) ^ 256) ^ T.card * ((2 : ENNReal) ^ 256) ^ (Fintype.card α - T.card) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have key : ∀ P : ENNReal, P * ((2 : ENNReal) ^ 256) ^ (Fintype.card α - T.card) =
      P * ((2 : ENNReal) ^ 256)⁻¹ ^ T.card * ((2 : ENNReal) ^ 256) ^ Fintype.card α := by
    intro P
    rw [hsplit, ← ENNReal.inv_pow, ← mul_assoc, mul_assoc P,
      ENNReal.inv_mul_cancel (pow_ne_zero _ hN0) (ENNReal.pow_ne_top hNt), mul_one]
  have hB : ((Fintype.card (BitVec 256) : Nat) : ENNReal) = 2 ^ 256 := by
    rw [card_bitVec_any]; norm_cast
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, Fintype.card_fun, hcT,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hB, Nat.cast_prod,
    Finset.prod_coe_sort T (fun x => (Fintype.card {u : BitVec 256 // Bad x u} : ENNReal))]
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const]
  exact key _

/-- Carry1: per-query predicate of a block set `S`: every block of `S` containing `q` misses at `u`. -/
def badQdep {α β : Type} (Q : Nat → Finset α) (dec : Nat → BitVec 256 → Option β) (S : Finset Nat) (q : α)
    (u : BitVec 256) : Prop :=
  ∀ x ∈ S, q ∈ Q x → dec x u = none

open Classical in
/-- Carry1: `ratio_count_ge` with a decoder per block (`dec x`, fail mass `≤ f` each): over a uniform table,
    `Pr[at least k of the n disjoint R-query blocks Q x miss dec x everywhere] ≤ C(n, k) · f^(k R)`. -/
theorem ratio_count_ge_dep {α β : Type} [Fintype α] [DecidableEq α] (n k R : Nat) (Q : Nat → Finset α)
    (hQcard : ∀ x, x < n → (Q x).card = R)
    (hdisj : ∀ x y, x < n → y < n → x ≠ y → Disjoint (Q x) (Q y))
    (dec : Nat → BitVec 256 → Option β) (f : ENNReal) (hf : ∀ x, x < n → failMass (dec x) ≤ f) :
    (Fintype.card {g : α → BitVec 256 //
        k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, dec x (g q) = none)).card} : ENNReal) /
      (Fintype.card (α → BitVec 256) : ENNReal) ≤ (n.choose k : ENNReal) * f ^ (k * R) := by
  have hsub : (Finset.univ.filter fun g : α → BitVec 256 =>
      k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, dec x (g q) = none)).card) ⊆
      ((Finset.range n).powersetCard k).biUnion
        (fun S => Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, ∀ q ∈ Q x, dec x (g q) = none) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hg.2
    rw [Finset.mem_biUnion]
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hS.trans (Finset.filter_subset _ _), hcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => (Finset.mem_filter.mp (hS hx)).2⟩⟩
  have hS1 : ∀ S ∈ (Finset.range n).powersetCard k,
      ((Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, ∀ q ∈ Q x, dec x (g q) = none).card : ENNReal) ≤
        f ^ (k * R) * Fintype.card (α → BitVec 256) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hSn : ∀ x ∈ S, x < n := fun x hx => Finset.mem_range.mp (hS.1 hx)
    have hmono : (Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, ∀ q ∈ Q x, dec x (g q) = none).card ≤
        Fintype.card {g : α → BitVec 256 // ∀ q ∈ S.biUnion Q, badQdep Q dec S q (g q)} := by
      rw [← Fintype.card_subtype]
      apply Fintype.card_subtype_mono
      intro g hg q _ x hx hq
      exact hg x hx q hq
    have hprod : ∏ q ∈ S.biUnion Q, (Fintype.card {u : BitVec 256 // badQdep Q dec S q u} : ENNReal) / 2 ^ 256 ≤
        f ^ (k * R) := by
      rw [Finset.prod_biUnion (fun x hx y hy hxy => hdisj x y (hSn x hx) (hSn y hy) hxy)]
      calc ∏ x ∈ S, ∏ q ∈ Q x, (Fintype.card {u : BitVec 256 // badQdep Q dec S q u} : ENNReal) / 2 ^ 256
          ≤ ∏ x ∈ S, ∏ _q ∈ Q x, f := by
            apply Finset.prod_le_prod'
            intro x hx
            apply Finset.prod_le_prod'
            intro q hq
            refine le_trans ?_ (hf x (hSn x hx))
            rw [failMass_eq_card_subtype (dec x)]
            apply ENNReal.div_le_div_right
            exact_mod_cast Fintype.card_subtype_mono _ _ (fun u (hu : badQdep Q dec S q u) => hu x hx hq)
        _ = ∏ _x ∈ S, f ^ R :=
            Finset.prod_congr rfl (fun x hx => by rw [Finset.prod_const, hQcard x (hSn x hx)])
        _ = f ^ (k * R) := by rw [Finset.prod_const, hS.2, ← pow_mul, Nat.mul_comm R k]
    calc ((Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, ∀ q ∈ Q x, dec x (g q) = none).card : ENNReal)
        ≤ (Fintype.card {g : α → BitVec 256 // ∀ q ∈ S.biUnion Q, badQdep Q dec S q (g q)} : ENNReal) := by
          exact_mod_cast hmono
      _ = (∏ q ∈ S.biUnion Q, (Fintype.card {u : BitVec 256 // badQdep Q dec S q u} : ENNReal) / 2 ^ 256) *
            Fintype.card (α → BitVec 256) := card_fun_forall_dep _ (badQdep Q dec S)
      _ ≤ f ^ (k * R) * Fintype.card (α → BitVec 256) := by gcongr
  have hnum : (Fintype.card {g : α → BitVec 256 //
      k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, dec x (g q) = none)).card} : ENNReal) ≤
      (n.choose k : ENNReal) * f ^ (k * R) * Fintype.card (α → BitVec 256) := by
    rw [Fintype.card_subtype]
    calc ((Finset.univ.filter fun g : α → BitVec 256 =>
          k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, dec x (g q) = none)).card).card : ENNReal)
        ≤ ((((Finset.range n).powersetCard k).biUnion
            (fun S => Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, ∀ q ∈ Q x, dec x (g q) = none)).card :
              ENNReal) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ S ∈ (Finset.range n).powersetCard k,
            ((Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, ∀ q ∈ Q x, dec x (g q) = none).card :
              ENNReal) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ (Finset.range n).powersetCard k, f ^ (k * R) * Fintype.card (α → BitVec 256) :=
          Finset.sum_le_sum hS1
      _ = (n.choose k : ENNReal) * f ^ (k * R) * Fintype.card (α → BitVec 256) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_range, mul_assoc]
  exact ENNReal.div_le_of_le_mul hnum

/-- Carry1: per-query predicate of a block set `S` for per-block predicates `Bad`. -/
def badQblk {α : Type} (Q : Nat → Finset α) (Bad : Nat → BitVec 256 → Prop) (S : Finset Nat) (q : α)
    (u : BitVec 256) : Prop :=
  ∀ x ∈ S, q ∈ Q x → Bad x u

open Classical in
/-- Carry1: `ratio_count_ge` with a per-block rejection predicate `Bad x` (the target digit depends on the block
    through the top address bit), each of mass `≤ f`: over a uniform table,
    `Pr[at least k of the n disjoint R-query blocks Q x are all Bad x] ≤ C(n, k) · f^(k R)`. -/
theorem ratio_count_ge_blocks {α : Type} [Fintype α] [DecidableEq α] (n k R : Nat) (Q : Nat → Finset α)
    (hQcard : ∀ x, x < n → (Q x).card = R)
    (hdisj : ∀ x y, x < n → y < n → x ≠ y → Disjoint (Q x) (Q y))
    (Bad : Nat → BitVec 256 → Prop) [hBad : ∀ x, DecidablePred (Bad x)] (f : ENNReal)
    (hf : ∀ x, x < n → (Fintype.card {u : BitVec 256 // Bad x u} : ENNReal) / 2 ^ 256 ≤ f) :
    (Fintype.card {g : α → BitVec 256 //
        k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, Bad x (g q))).card} : ENNReal) /
      (Fintype.card (α → BitVec 256) : ENNReal) ≤ (n.choose k : ENNReal) * f ^ (k * R) := by
  have hsub : (Finset.univ.filter fun g : α → BitVec 256 =>
      k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, Bad x (g q))).card) ⊆
      ((Finset.range n).powersetCard k).biUnion
        (fun S => Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, ∀ q ∈ Q x, Bad x (g q)) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hg.2
    rw [Finset.mem_biUnion]
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hS.trans (Finset.filter_subset _ _), hcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => (Finset.mem_filter.mp (hS hx)).2⟩⟩
  have hS1 : ∀ S ∈ (Finset.range n).powersetCard k,
      ((Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, ∀ q ∈ Q x, Bad x (g q)).card : ENNReal) ≤
        f ^ (k * R) * Fintype.card (α → BitVec 256) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hSn : ∀ x ∈ S, x < n := fun x hx => Finset.mem_range.mp (hS.1 hx)
    have hmono : (Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, ∀ q ∈ Q x, Bad x (g q)).card ≤
        Fintype.card {g : α → BitVec 256 // ∀ q ∈ S.biUnion Q, badQblk Q Bad S q (g q)} := by
      rw [← Fintype.card_subtype]
      apply Fintype.card_subtype_mono
      intro g hg q _ x hx hq
      exact hg x hx q hq
    have hprod : ∏ q ∈ S.biUnion Q, (Fintype.card {u : BitVec 256 // badQblk Q Bad S q u} : ENNReal) / 2 ^ 256 ≤
        f ^ (k * R) := by
      rw [Finset.prod_biUnion (fun x hx y hy hxy => hdisj x y (hSn x hx) (hSn y hy) hxy)]
      calc ∏ x ∈ S, ∏ q ∈ Q x, (Fintype.card {u : BitVec 256 // badQblk Q Bad S q u} : ENNReal) / 2 ^ 256
          ≤ ∏ x ∈ S, ∏ _q ∈ Q x, f := by
            apply Finset.prod_le_prod'
            intro x hx
            apply Finset.prod_le_prod'
            intro q hq
            refine le_trans ?_ (hf x (hSn x hx))
            apply ENNReal.div_le_div_right
            exact_mod_cast Fintype.card_subtype_mono _ _ (fun u (hu : badQblk Q Bad S q u) => hu x hx hq)
        _ = ∏ _x ∈ S, f ^ R :=
            Finset.prod_congr rfl (fun x hx => by rw [Finset.prod_const, hQcard x (hSn x hx)])
        _ = f ^ (k * R) := by rw [Finset.prod_const, hS.2, ← pow_mul, Nat.mul_comm R k]
    calc ((Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, ∀ q ∈ Q x, Bad x (g q)).card : ENNReal)
        ≤ (Fintype.card {g : α → BitVec 256 // ∀ q ∈ S.biUnion Q, badQblk Q Bad S q (g q)} : ENNReal) := by
          exact_mod_cast hmono
      _ = (∏ q ∈ S.biUnion Q, (Fintype.card {u : BitVec 256 // badQblk Q Bad S q u} : ENNReal) / 2 ^ 256) *
            Fintype.card (α → BitVec 256) := card_fun_forall_dep _ (badQblk Q Bad S)
      _ ≤ f ^ (k * R) * Fintype.card (α → BitVec 256) := by gcongr
  have hnum : (Fintype.card {g : α → BitVec 256 //
      k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, Bad x (g q))).card} : ENNReal) ≤
      (n.choose k : ENNReal) * f ^ (k * R) * Fintype.card (α → BitVec 256) := by
    rw [Fintype.card_subtype]
    calc ((Finset.univ.filter fun g : α → BitVec 256 =>
          k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, Bad x (g q))).card).card : ENNReal)
        ≤ ((((Finset.range n).powersetCard k).biUnion
            (fun S => Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, ∀ q ∈ Q x, Bad x (g q))).card :
              ENNReal) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ S ∈ (Finset.range n).powersetCard k,
            ((Finset.univ.filter fun g : α → BitVec 256 => ∀ x ∈ S, ∀ q ∈ Q x, Bad x (g q)).card : ENNReal) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ (Finset.range n).powersetCard k, f ^ (k * R) * Fintype.card (α → BitVec 256) :=
          Finset.sum_le_sum hS1
      _ = (n.choose k : ENNReal) * f ^ (k * R) * Fintype.card (α → BitVec 256) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_range, mul_assoc]
  exact ENNReal.div_le_of_le_mul hnum

/-- Carry1: `ratio_count_ge` for per-block predicates of one common cardinality `m`
    (`C(n, k) · (m / 2^256)^(k R)`, as the leader's single-predicate form). -/
theorem ratio_count_ge_card {α : Type} [Fintype α] [DecidableEq α] (n k R : Nat) (Q : Nat → Finset α)
    (hQcard : ∀ x, x < n → (Q x).card = R)
    (hdisj : ∀ x y, x < n → y < n → x ≠ y → Disjoint (Q x) (Q y))
    (Bad : Nat → BitVec 256 → Prop) [hBad : ∀ x, DecidablePred (Bad x)] (m : Nat)
    (hm : ∀ x, x < n → Fintype.card {u : BitVec 256 // Bad x u} = m) :
    (Fintype.card {g : α → BitVec 256 //
        k ≤ ((Finset.range n).filter (fun x => ∀ q ∈ Q x, Bad x (g q))).card} : ENNReal) /
      (Fintype.card (α → BitVec 256) : ENNReal) ≤
    (n.choose k : ENNReal) * ((m : ENNReal) / 2 ^ 256) ^ (k * R) :=
  ratio_count_ge_blocks n k R Q hQcard hdisj Bad ((m : ENNReal) / 2 ^ 256)
    (fun x hx => le_of_eq (by rw [hm x hx]))

section Eager2
variable (sk : SecretKey)

/-- A message's trial answer is useless if it does not decode, or decodes onto a rejected path. -/
def BadM (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (u : BitVec 256) : Prop :=
  ∀ gd, decodeHMsg u = some gd → ∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo (fun _ => 0) gw) (skSeedOf sk) l gd.pos.toNat

open Classical in
theorem badM_fraction (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (hE : ¬ ConcBad sk glo gw) :
    (Fintype.card {u : BitVec 256 // BadM sk glo gw u} : ENNReal) / 2 ^ 256 ≤
      ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) := by
  have hpr : (Fintype.card {u : BitVec 256 // BadM sk glo gw u} : ENNReal) / 2 ^ 256 =
      expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun u => if BadM sk glo gw u then 1 else 0) := by
    rw [expectedValue_ite_one, probEvent_uniformSample, card_bitVec_any, Fintype.card_subtype, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hpr]
  refine le_trans (ev_decodeHMsg_le _ 1
    (fun pos => if ∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo (fun _ => 0) gw) (skSeedOf sk) l pos then 1 else 0)
    (fun u _ => by split_ifs <;> simp) (fun u gd hd => ?_)) ?_
  · by_cases hb : BadM sk glo gw u
    · rw [if_pos hb, if_pos (hb gd hd)]
    · rw [if_neg hb]; exact bot_le
  · rw [mul_one, Finset.sum_boole, failMass_decodeHMsg_eq, posWeight_eq]
    have hc := badPos_card_le sk glo (fun _ => 0) gw hE
    calc ENNReal.ofReal fmMsgR + ENNReal.ofReal pwR *
          (((Finset.range POS_LIMIT).filter
            (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo (fun _ => 0) gw) (skSeedOf sk) l pos)).card : ENNReal)
        ≤ ENNReal.ofReal fmMsgR + ENNReal.ofReal pwR * ((POS_LIMIT / 4 : Nat) : ENNReal) := by
          gcongr
      _ = ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) := by
          rw [ENNReal.ofReal_add fmMsgR_nonneg (mul_nonneg pwR_nonneg (Nat.cast_nonneg _)),
            ENNReal.ofReal_mul pwR_nonneg, ENNReal.ofReal_natCast]


/-- `R_0` of message `msg` (fixed by the structure answers). -/
noncomputable def rFix (glo : Dlo sk → BitVec 256) (msg : Message) : RVal :=
  rOfAns (hLo sk glo (wirePrfMsg (skPrfOf sk) msg))

theorem memDm (glo : Dlo sk → BitVec 256) (msg : Message) {c : Nat} (hc : c < M_FTS) :
    wireHMsg (rAt (rFix sk glo msg) c) msg ∈ Dm sk := by
  have hD : wireHMsg (rAt (rFix sk glo msg) c) msg ∈ Dc sk :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_Q_fts hc (rFix sk glo msg) msg))
  have ht := queryTag_wireHMsg (rAt (rFix sk glo msg) c) msg
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD, ?_⟩, ht⟩
  rw [ht]; unfold TAG_H_MSG; omega

/-- The `M_FTS = 2^25` trial queries of message `msg`. -/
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

theorem card_fun_ne_zero (α : Type) [Fintype α] [DecidableEq α] : (Fintype.card (α → BitVec 256) : ENNReal) ≠ 0 := by
  rw [Fintype.card_fun, card_bitVec_any, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.pow_ne_zero (ENNReal.pow_ne_zero (by norm_num) _) _

theorem card_fun_ne_top (α : Type) [Fintype α] [DecidableEq α] : (Fintype.card (α → BitVec 256) : ENNReal) ≠ ⊤ :=
  ENNReal.natCast_ne_top _


/-! #### SIGN-CAP: good / hit answers, the cap link and the per-message events -/

/-- Positions none of whose four layer searches fails (under the fixed `H_wots` table `gw`). -/
def goodPos (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (pos : Nat) : Prop :=
  ∀ l, l < D_LAYERS → ¬ layerFails (hOf sk glo (fun _ => 0) gw) (skSeedOf sk) l pos

/-- Positions under block `b = (l, x)` whose layer-`l` search fails. -/
def hitPos (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (b : Nat × Nat) (pos : Nat) : Prop :=
  memoIdx b.1 pos = b.2 ∧ layerFails (hOf sk glo (fun _ => 0) gw) (skSeedOf sk) b.1 pos

/-- Block `b` is rejected: every counter of its layer search misses. -/
def blockBad (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (b : Nat × Nat) : Prop :=
  ∀ q ∈ QB sk glo b.1 b.2, decB sk glo b.1 b.2 (gw q) = none

theorem badM_of_not_good (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) {u : BitVec 256}
    (h : ¬ DecPos (goodPos sk glo gw) u) : BadM sk glo gw u := by
  intro gd hd
  by_contra hno
  push_neg at hno
  exact h ⟨gd, hd, fun l hl hf => (hno l hl) hf⟩

theorem memoIdx_lt {l pos : Nat} (hl : l < D_LAYERS) (hpos : pos < POS_LIMIT) : memoIdx l pos < nL l := by
  unfold memoIdx
  have h := nL_mul hl
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, h]; exact hpos)

open Classical in
theorem good_card_ge (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (hE : ¬ ConcBad sk glo gw) :
    POS_LIMIT - POS_LIMIT / 4 ≤ ((Finset.range POS_LIMIT).filter (goodPos sk glo gw)).card := by
  have hc := badPos_card_le sk glo (fun _ => 0) gw hE
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range POS_LIMIT) (goodPos sk glo gw)
  have heq : (Finset.range POS_LIMIT).filter (fun pos => ¬ goodPos sk glo gw pos) =
      (Finset.range POS_LIMIT).filter
        (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo (fun _ => 0) gw) (skSeedOf sk) l pos) := by
    ext pos
    simp only [Finset.mem_filter, goodPos, not_forall, not_not, exists_prop]
  rw [heq, Finset.card_range] at hsplit
  omega

open Classical in
theorem card_good (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) :
    Fintype.card {u : BitVec 256 // DecPos (goodPos sk glo gw) u} =
      HMSG_MULT * ((2 ^ 51 * BGS_NP ^ 8) * ((Finset.range POS_LIMIT).filter (goodPos sk glo gw)).card) := by
  have h := card_decode_pos (goodPos sk glo gw)
  exact_mod_cast h

open Classical in
theorem card_good_ne_zero (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (hE : ¬ ConcBad sk glo gw) :
    Fintype.card {u : BitVec 256 // DecPos (goodPos sk glo gw) u} ≠ 0 := by
  rw [card_good]
  have hg := good_card_ge sk glo gw hE
  have hpos : 0 < POS_LIMIT - POS_LIMIT / 4 := by unfold POS_LIMIT HT_INST; norm_num
  have hM : 0 < HMSG_MULT := by unfold HMSG_MULT T_GATE BGS_Q5 BGS_Q4 BGS_NP; norm_num
  have hC : 0 < 2 ^ 51 * BGS_NP ^ 8 := Nat.mul_pos (pow_pos (by norm_num) _)
    (pow_pos (by unfold BGS_NP; norm_num) _)
  exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos hM (Nat.mul_pos hC (lt_of_lt_of_le hpos hg)))

open Classical in
/-- **Per-block hit ratio**: `|hit(b)| / |good| ≤ [b rejected] · 2^offset / G0`, `G0 = 3/4 · POS_LIMIT`. -/
theorem rr_le (glo : Dlo sk → BitVec 256) (gw : Dw sk → BitVec 256) (hE : ¬ ConcBad sk glo gw)
    (b : Nat × Nat) (hb : b ∈ Blocks) :
    (Fintype.card {u : BitVec 256 // DecPos (hitPos sk glo gw b) u} : ENNReal) /
        (Fintype.card {u : BitVec 256 // DecPos (goodPos sk glo gw) u} : ENNReal) ≤
      (if blockBad sk glo gw b then (bw b : ENNReal) else 0) * ((POS_LIMIT - POS_LIMIT / 4 : Nat) : ENNReal)⁻¹ := by
  have hb' := mem_Blocks.mp hb
  rw [card_decode_pos, card_decode_pos, ← mul_assoc, ← mul_assoc]
  have hC0 : (HMSG_MULT : ENNReal) * ((2 ^ 51 * BGS_NP ^ 8 : Nat) : ENNReal) ≠ 0 := by
    have hM : 0 < HMSG_MULT := by unfold HMSG_MULT T_GATE BGS_Q5 BGS_Q4 BGS_NP; norm_num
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
        have hrep := (layerFails_congr _ _ hb'.1 hx).mp hhit.2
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

theorem fm_pow_le_qq {l : Nat} (hl : l < D_LAYERS) : failMass (decodeHWots l) ^ htMaxCtr l ≤ qq := by
  rw [failMass_decodeHWots_eq, ← ENNReal.ofReal_pow (fmR_nonneg l)]
  have hR : fmR l ^ htMaxCtr l ≤ (1 / 2) ^ 30 := by
    have := ht_range_fail l hl; unfold PR_BITS at this; exact this
  refine (ENNReal.ofReal_le_ofReal hR).trans (le_of_eq ?_)
  unfold qq
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
  simp [ENNReal.inv_pow]

/-- Carry1: the fail mass of the target decoder at any digit `t < T_l` is the leader's value `fmR l`. -/
theorem failMass_decodeTargetC_eqR (l t : Nat) (ht : t < Carry1.htDigitRadix l) :
    failMass (Carry1.decodeTargetC l t) = ENNReal.ofReal (fmR l) := by
  rw [failMass_decodeTargetC l t ht, failMass_decodeHWots_eq]

/-- Carry1: `fm_pow_le_qq` for the target decoder at any digit `t < T_l`. -/
theorem fm_pow_le_qq_tgt {l t : Nat} (hl : l < D_LAYERS) (ht : t < Carry1.htDigitRadix l) :
    failMass (Carry1.decodeTargetC l t) ^ htMaxCtr l ≤ qq := by
  rw [failMass_decodeTargetC l t ht]; exact fm_pow_le_qq hl

/-- Per-query rejection predicate of a block set `S`. -/
def BadQ (glo : Dlo sk → BitVec 256) (S : Finset (Nat × Nat)) (q : Dw sk) (u : BitVec 256) : Prop :=
  ∀ b ∈ S, q ∈ QB sk glo b.1 b.2 → decB sk glo b.1 b.2 u = none

open Classical in
/-- **Annealing over the `H_wots` table**: all blocks of a pattern are rejected w.p. `≤ 2^(-30 · #distinct)`. -/
theorem card_gw_allBad (glo : Dlo sk → BitVec 256) (β : List (Nat × Nat)) (hβ : ∀ b ∈ β, b ∈ Blocks) :
    (Fintype.card {gw : Dw sk → BitVec 256 // ∀ b ∈ β, blockBad sk glo gw b} : ENNReal) ≤
      qq ^ β.toFinset.card * Fintype.card (Dw sk → BitVec 256) := by
  have hS : ∀ b ∈ β.toFinset, b ∈ Blocks := fun b hb => hβ b (List.mem_toFinset.mp hb)
  have hsub : Fintype.card {gw : Dw sk → BitVec 256 // ∀ b ∈ β, blockBad sk glo gw b} ≤
      Fintype.card {gw : Dw sk → BitVec 256 //
        ∀ q ∈ β.toFinset.biUnion (fun b => QB sk glo b.1 b.2), BadQ sk glo β.toFinset q (gw q)} := by
    apply Fintype.card_subtype_mono
    intro gw hgw q _ b hb hq
    exact hgw b (List.mem_toFinset.mp hb) q hq
  have hprod : ∏ q ∈ β.toFinset.biUnion (fun b => QB sk glo b.1 b.2),
      (Fintype.card {u : BitVec 256 // BadQ sk glo β.toFinset q u} : ENNReal) / 2 ^ 256 ≤ qq ^ β.toFinset.card := by
    rw [Finset.prod_biUnion (fun b hb b' hb' hne => QB_disj_all sk glo (hS b hb) (hS b' hb') hne),
      ← Finset.prod_const qq]
    apply Finset.prod_le_prod'
    intro b hb
    have hbB := mem_Blocks.mp (hS b hb)
    calc ∏ q ∈ QB sk glo b.1 b.2, (Fintype.card {u : BitVec 256 // BadQ sk glo β.toFinset q u} : ENNReal) / 2 ^ 256
        ≤ ∏ _q ∈ QB sk glo b.1 b.2, failMass (decodeHWots b.1) := by
          apply Finset.prod_le_prod'
          intro q hq
          rw [← failMass_decB sk glo hbB.1 b.2, failMass_eq_card_subtype]
          apply ENNReal.div_le_div_right
          exact_mod_cast Fintype.card_subtype_mono _ _ (fun u (hu : BadQ sk glo β.toFinset q u) => hu b hb hq)
      _ = failMass (decodeHWots b.1) ^ htMaxCtr b.1 := by rw [Finset.prod_const, QB_card sk glo hbB.1 hbB.2]
      _ ≤ qq := fm_pow_le_qq hbB.1
  calc (Fintype.card {gw : Dw sk → BitVec 256 // ∀ b ∈ β, blockBad sk glo gw b} : ENNReal)
      ≤ Fintype.card {gw : Dw sk → BitVec 256 //
          ∀ q ∈ β.toFinset.biUnion (fun b => QB sk glo b.1 b.2), BadQ sk glo β.toFinset q (gw q)} := by
        exact_mod_cast hsub
    _ = (∏ q ∈ β.toFinset.biUnion (fun b => QB sk glo b.1 b.2),
          (Fintype.card {u : BitVec 256 // BadQ sk glo β.toFinset q u} : ENNReal) / 2 ^ 256) *
          Fintype.card (Dw sk → BitVec 256) := card_fun_forall_dep _ (BadQ sk glo β.toFinset)
    _ ≤ qq ^ β.toFinset.card * Fintype.card (Dw sk → BitVec 256) := by gcongr

/-- **SIGN-CAP link.** A failed capped trial loop either meets no good answer in its range, or hits a valid
    pattern of `REJ_CAP + 1 - k` blocks, in order, before its first good answer. Gate carry: with the canonical top
    table `T`, the trial answers are read through the signer's relabeling (`decodeHMsgT T = decodeHMsg ∘ gateRelabelT T`). -/
theorem cap_link (glo : Dlo sk → BitVec 256) (gm : Dm sk → BitVec 256) (gw : Dw sk → BitVec 256)
    (msg : Message) (T : Nat → Nat → BitVec 256) (hT : TopCanon (hOf sk glo gm gw) (skSeedOf sk) T) :
    ∀ fuel i m k, MemoSound (hOf sk glo gm gw) (skSeedOf sk) m → k ≤ REJ_CAP →
      evalWithAnswerFn (hOf sk glo gm gw) (signTryLoopMemo (skSeedOf sk) T (rFix sk glo msg) msg fuel i m k) = none →
      (∀ c, i ≤ c → c < i + fuel →
        ¬ DecPos (goodPos sk glo gw) (gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg)))) ∨
      ∃ β ∈ Pats m (REJ_CAP + 1 - k), EB (DecPos (goodPos sk glo gw))
        (β.map (fun b => DecPos (hitPos sk glo gw b)))
        ((List.range' i fuel).map (fun c => gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg)))) := by
  intro fuel
  induction fuel with
  | zero => intro i m k _ _ _; left; intro c h1 h2; omega
  | succ fuel ih =>
    intro i m k hm hk hnone
    have notGood : ∀ gd, decodeHMsg (gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg))) = some gd →
        (∃ l, l < D_LAYERS ∧ layerFails (hOf sk glo gm gw) (skSeedOf sk) l gd.pos.toNat) →
        ¬ DecPos (goodPos sk glo gw) (gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg))) := by
      rintro gd hd ⟨l, hl, hf⟩ ⟨gd', hd', hgood⟩
      rw [hd] at hd'
      cases hd'
      exact hgood l hl ((layerFails_hOf_m sk glo gm (fun _ => 0) gw gd.inRange).mp hf)
    have extL : ¬ DecPos (goodPos sk glo gw) (gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg))) →
        (∀ c, i + 1 ≤ c → c < i + 1 + fuel →
          ¬ DecPos (goodPos sk glo gw) (gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg)))) →
        (∀ c, i ≤ c → c < i + (fuel + 1) →
          ¬ DecPos (goodPos sk glo gw) (gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg)))) := by
      intro hnu hall c hc1 hc2
      by_cases hci : c = i
      · rw [hci]; exact hnu
      · exact hall c (by omega) (by omega)
    have extR : ∀ β : List (Nat × Nat),
        ¬ DecPos (goodPos sk glo gw) (gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg))) →
        EB (DecPos (goodPos sk glo gw)) (β.map (fun b => DecPos (hitPos sk glo gw b)))
          ((List.range' (i + 1) fuel).map (fun c => gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg)))) →
        EB (DecPos (goodPos sk glo gw)) (β.map (fun b => DecPos (hitPos sk glo gw b)))
          (gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg)) ::
            (List.range' (i + 1) fuel).map (fun c => gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) c) msg)))) := by
      intro β hnu hE
      cases β with
      | nil => trivial
      | cons b β => exact Or.inr ⟨hnu, hE⟩
    rw [List.range'_succ, List.map_cons]
    have hTrel : ∀ u, decodeHMsgT T u = decodeHMsg (gateRelabelT T u) := fun _ => rfl
    unfold signTryLoopMemo at hnone
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hTrel] at hnone
    cases hd : decodeHMsg (gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg))) with
    | none =>
      rw [hd] at hnone
      have hnu : ¬ DecPos (goodPos sk glo gw) (gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg))) := by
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
        have hch := (evalWithAnswerFn_bgsSignFtsM_spec (hOf sk glo gm gw) (skSeedOf sk) gd).1
        generalize evalWithAnswerFn (hOf sk glo gm gw) (bgsSignFtsM (skSeedOf sk) gd) = res at hch hnone
        rcases res with ⟨children, fts⟩
        dsimp only at hch hnone
        rw [evalWithAnswerFn_signHtLoopEG_gd (hOf sk glo gm gw) (skSeedOf sk) T hT (layerTgt T gd.pos.toNat) gd
          children, layerTgt_canon hT gd.pos.isLt] at hnone
        have hc := signHtLoopE_root_canon (hOf sk glo gm gw) (skSeedOf sk) gd.pos.toNat children hch
        cases hE : evalWithAnswerFn (hOf sk glo gm gw)
            (signHtLoopE (skSeedOf sk) (canonTgt (hOf sk glo gm gw) (skSeedOf sk) gd.pos.toNat) D_LAYERS gd.pos.toNat
              children [] [] [] []) with
        | inr r => rw [hE] at hnone; simp at hnone
        | inl l =>
          rw [hE] at hc hnone
          dsimp only at hnone
          obtain ⟨hl, hf⟩ := hc
          have hnu := notGood gd hd ⟨l, hl, hf⟩
          have hhit : DecPos (hitPos sk glo gw (l, memoIdx l gd.pos.toNat))
              (gateRelabelT T (hOf sk glo gm gw (wireHMsg (rAt (rFix sk glo msg) i) msg))) :=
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

/-- A failed capped `signIdeal` has a failed trial loop. -/
theorem signIdeal_loop_none (h : Hash) (sk' : SecretKey) (msg : Message)
    (hn : evalWithAnswerFn h (signIdeal (sk', msg)) = none) :
    evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk') (evalWithAnswerFn h (topTableM (skSeedOf sk')))
      (rOfAns (h (wirePrfMsg (skPrfOf sk') msg))) msg M_FTS 0 MemoPR.empty 0) = none := by
  unfold signIdeal at hn
  dsimp only at hn
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hn
  cases hr : evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk') (evalWithAnswerFn h (topTableM (skSeedOf sk')))
      (rOfAns (h (wirePrfMsg (skPrfOf sk') msg))) msg M_FTS 0 MemoPR.empty 0) with
  | none => rfl
  | some res =>
    rw [hr] at hn
    rcases res with ⟨r, fts, s1s, oths, auths, ctrsHt⟩
    simp at hn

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

theorem pmap_eq_map_of {α β : Type} {p : α → Prop} (f : ∀ a, p a → β) (g : α → β) (hfg : ∀ a h, f a h = g a) :
    ∀ (l : List α) (H : ∀ a ∈ l, p a), l.pmap f H = l.map g
  | [], _ => rfl
  | a :: l, H => by simp only [List.pmap, List.map]; rw [hfg, pmap_eq_map_of f g hfg l]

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
  ∃ β ∈ Pats MemoPR.empty (REJ_CAP + 1), EB (DecPos (goodPos sk glo gw))
    (β.map (fun b => DecPos (hitPos sk glo gw b))) ((qsm sk glo msg).map gm)

/-- A failed run has a message with no good trial answer, or a message whose cap event holds (gate carry: both
    read the `H_msg` table through the signer's relabeling `gateRelabelT (tblFix sk glo)`). -/
theorem fail_cases (href : OutputRefines) (glo : Dlo sk → BitVec 256) (gm : Dm sk → BitVec 256)
    (gw : Dw sk → BitVec 256)
    (hf : evalWithAnswerFn (hOf sk glo gm gw) (submission.everyMessageSucceeds sk) = false) :
    ∃ msg, (∀ q ∈ Smsg sk glo msg, BadM sk glo gw (gateRelabelT (tblFix sk glo) (gm q))) ∨
      CapEv sk glo msg (fun q => gateRelabelT (tblFix sk glo) (gm q)) gw := by
  by_contra hcon
  push_neg at hcon
  have htrue := evalWithAnswerFn_everyMessageSucceeds_of_good href (hOf sk glo gm gw) sk (fun msg => by
    cases hsome : evalWithAnswerFn (hOf sk glo gm gw) (signIdeal (sk, msg)) with
    | some sig => rfl
    | none =>
      exfalso
      have hloop := signIdeal_loop_none (hOf sk glo gm gw) sk msg hsome
      have hr : rOfAns (hOf sk glo gm gw (wirePrfMsg (skPrfOf sk) msg)) = rFix sk glo msg := by
        rw [hOf_tag_lt3 sk glo gm gw _ (by rw [queryTag_wirePrfMsg]; decide)]; rfl
      rw [hr, tbl_hOf] at hloop
      rcases cap_link sk glo gm gw msg (tblFix sk glo) (topCanon_tblFix sk glo gm gw) M_FTS 0 MemoPR.empty 0
          (memoSound_empty _ _) (Nat.zero_le _) hloop with
        hall | ⟨β, hβ, hE⟩
      · obtain ⟨q, hq, hnb⟩ := (hcon msg).1
        apply hnb
        obtain ⟨⟨c, hc⟩, _, rfl⟩ := Finset.mem_image.mp hq
        have hc' : c < M_FTS := Finset.mem_range.mp hc
        apply badM_of_not_good
        rw [← hOf_m sk glo gm gw _ (memDm sk glo msg hc')]
        exact hall c (Nat.zero_le _) (by omega)
      · refine (hcon msg).2 ?_
        unfold CapEv
        refine ⟨β, hβ, ?_⟩
        have hmap : (qsm sk glo msg).map (fun q => gateRelabelT (tblFix sk glo) (gm q)) =
            ((qsm sk glo msg).map gm).map (gateRelabelT (tblFix sk glo)) := by rw [List.map_map]; rfl
        rw [hmap, qsm_map sk glo gm gw msg, List.map_map]
        exact hE)
  rw [htrue] at hf; cases hf

set_option exponentiation.threshold 2000 in
/-- Combined numeric tail: `4 · 2^-362 + 2^-150 + 2^-129 ≤ 2^-128 = FAILURE`. -/
theorem total_tail :
    (D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 362) + ENNReal.ofReal ((1 / 2) ^ 150) +
      ENNReal.ofReal ((1 / 2) ^ 129) ≤ FAILURE := by
  have h4 : (D_LAYERS : ENNReal) = ENNReal.ofReal 4 := by unfold D_LAYERS; simp
  rw [h4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hF : FAILURE = ENNReal.ofReal ((1 / 2) ^ 128) := by
    rw [FAILURE, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [ENNReal.inv_pow]
  rw [hF]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 / 2 : ℝ) ^ 362 ≤ (1 / 2) ^ 150 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
  have h2 : (4 : ℝ) * (1 / 2) ^ 150 + (1 / 2) ^ 150 + (1 / 2) ^ 129 ≤ (1 / 2) ^ 128 := by
    norm_num
  calc (4 : ℝ) * (1 / 2) ^ 362 + (1 / 2) ^ 150 + (1 / 2) ^ 129
      ≤ (4 : ℝ) * (1 / 2) ^ 150 + (1 / 2) ^ 150 + (1 / 2) ^ 129 := by gcongr
    _ ≤ (1 / 2) ^ 128 := h2

/-- Cap tail with the `2^256` messages: `2^256 · G0^-15 · Ncap 15 0 ≤ 2^-129`. -/
theorem cap_tail :
    (2 : ENNReal) ^ 256 * ((((POS_LIMIT - POS_LIMIT / 4 : Nat) : ENNReal))⁻¹ ^ (REJ_CAP + 1) *
      (Ncap (REJ_CAP + 1) 0 : ENNReal)) ≤ ENNReal.ofReal ((1 / 2) ^ 129) := by
  have hN := cap_num
  have hR : ENNReal.ofReal ((1 / 2) ^ 129) = ((2 : ENNReal) ^ 129)⁻¹ := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [ENNReal.inv_pow]
  have hNe : ((Ncap 15 0 * 2 ^ 385 : Nat) : ENNReal) ≤ (((POS_LIMIT - POS_LIMIT / 4) ^ 15 : Nat) : ENNReal) := by
    exact_mod_cast hN
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hNe
  generalize ((POS_LIMIT - POS_LIMIT / 4 : Nat) : ENNReal) = g at hNe ⊢
  rw [show REJ_CAP + 1 = 15 from rfl, ← ENNReal.inv_pow, hR, ENNReal.le_inv_iff_mul_le]
  generalize (Ncap 15 0 : ENNReal) = N at hNe ⊢
  calc (2 : ENNReal) ^ 256 * ((g ^ 15)⁻¹ * N) * 2 ^ 129
      = N * (2 ^ 256 * 2 ^ 129) * (g ^ 15)⁻¹ := by ring
    _ = N * 2 ^ 385 * (g ^ 15)⁻¹ := by rw [← pow_add]
    _ ≤ 1 := by rw [← div_eq_mul_inv]; exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hNe)

open Classical in
/-- **Fixed structure answers**: the failing `(H_msg, H_wots)` tables are at most a `FAILURE` fraction. -/
theorem fiber_bound (href : OutputRefines) (glo : Dlo sk → BitVec 256) :
    (Fintype.card {p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) //
        evalWithAnswerFn (hOf sk glo p.1 p.2) (submission.everyMessageSucceeds sk) = false} : ENNReal) ≤
      FAILURE * ((Fintype.card (Dm sk → BitVec 256) : ENNReal) * (Fintype.card (Dw sk → BitVec 256) : ENNReal)) := by
  set A := Fintype.card (Dm sk → BitVec 256) with hA
  set Bw := Fintype.card (Dw sk → BitVec 256) with hBw
  set G0inv : ENNReal := ((POS_LIMIT - POS_LIMIT / 4 : Nat) : ENNReal)⁻¹ with hG0inv
  let NG : Message → Finset ((Dm sk → BitVec 256) × (Dw sk → BitVec 256)) := fun msg =>
    Finset.univ.filter fun p => ¬ ConcBad sk glo p.2 ∧ ∀ q ∈ Smsg sk glo msg, BadM sk glo p.2 (p.1 q)
  let CP : Message → Finset ((Dm sk → BitVec 256) × (Dw sk → BitVec 256)) := fun msg =>
    Finset.univ.filter fun p => ¬ ConcBad sk glo p.2 ∧ CapEv sk glo msg p.1 p.2
  -- gate carry: change of variables `gm ↦ gateRelabelT (tblFix sk glo) ∘ gm` (an involution of the `H_msg` table)
  let relP : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) → (Dm sk → BitVec 256) × (Dw sk → BitVec 256) :=
    fun p => (fun q => gateRelabelT (tblFix sk glo) (p.1 q), p.2)
  have hrelInj : ∀ s : Finset ((Dm sk → BitVec 256) × (Dw sk → BitVec 256)), Set.InjOn relP s := by
    intro s p _ p' _ hpp
    have h1 : (relP p).1 = (relP p').1 := congrArg Prod.fst hpp
    have h2 : (relP p).2 = (relP p').2 := congrArg Prod.snd hpp
    refine Prod.ext (funext fun q => ?_) h2
    have hq := congrFun h1 q
    dsimp only [relP] at hq
    rw [← gateRelabelT_invol (tblFix sk glo) (p.1 q), hq, gateRelabelT_invol]
  have hsub : ∀ p ∈ (Finset.univ.filter fun p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) =>
      evalWithAnswerFn (hOf sk glo p.1 p.2) (submission.everyMessageSucceeds sk) = false),
      relP p ∈ (Finset.univ.filter fun p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) => ConcBad sk glo p.2) ∪
      (Finset.univ : Finset Message).biUnion (fun msg => NG msg ∪ CP msg) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    by_cases hc : ConcBad sk glo p.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    · obtain ⟨msg, hmsg⟩ := fail_cases sk href glo p.1 p.2 hp.2
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨msg, Finset.mem_univ _, ?_⟩
      rcases hmsg with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, h2⟩)
  -- concentration part
  have hlayer : ∀ l, l < D_LAYERS →
      ((Finset.univ.filter fun gw : Dw sk → BitVec 256 => nL l / 16 ≤ (badSet sk glo gw l).card).card : ENNReal) ≤
        ENNReal.ofReal ((1 / 2) ^ 362) * Bw := by
    intro l hl
    have h := ratio_count_ge_dep (α := Dw sk) (nL l) (nL l / 16) (htMaxCtr l) (QB sk glo l)
      (fun x hx => QB_card sk glo hl hx) (QB_disj sk glo hl) (decB sk glo l)
      (failMass (decodeHWots l)) (fun x _ => (failMass_decB sk glo hl x).le)
    have h2 := (ENNReal.div_le_iff (card_fun_ne_zero _) (card_fun_ne_top _)).mp (h.trans (conc_tail hl))
    rw [Fintype.card_subtype] at h2
    unfold badSet
    convert h2 using 3
  have hconcGw : ((Finset.univ.filter fun gw : Dw sk → BitVec 256 => ConcBad sk glo gw).card : ENNReal) ≤
      (D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 362) * Bw) := by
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
      _ ≤ ∑ _l ∈ Finset.range D_LAYERS, ENNReal.ofReal ((1 / 2) ^ 362) * Bw :=
          Finset.sum_le_sum fun l hl => hlayer l (Finset.mem_range.mp hl)
      _ = (D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 362) * Bw) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hconc : ((Finset.univ.filter fun p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) =>
      ConcBad sk glo p.2).card : ENNReal) ≤ A * ((D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 362) * Bw)) := by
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
              EB (DecPos (goodPos sk glo gw)) (β.map (fun b => DecPos (hitPos sk glo gw b)))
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
        have hEB := card_EB_le (α := Dm sk) (DecPos (goodPos sk glo gw)) (card_good_ne_zero sk glo gw hC)
          (qsm sk glo msg) (qsm_nodup sk glo msg) (β.map (fun b => DecPos (hitPos sk glo gw b)))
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
            (Fintype.card {u : BitVec 256 // DecPos (goodPos sk glo gw) u} : ENNReal)) ∘
              (fun b => DecPos (hitPos sk glo gw b))) G0inv β (REJ_CAP + 1) hlen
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
            (G0inv ^ (REJ_CAP + 1) * A) * (qq ^ β.toFinset.card * Bw) := by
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
        evalWithAnswerFn (hOf sk glo p.1 p.2) (submission.everyMessageSucceeds sk) = false).card : ENNReal)
      ≤ ((Finset.univ.filter fun p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) => ConcBad sk glo p.2).card : ENNReal) +
        ∑ msg : Message, (((NG msg).card : ENNReal) + ((CP msg).card : ENNReal)) := by
        have h1 := Finset.card_le_card_of_injOn relP hsub (hrelInj _)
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
    _ ≤ A * ((D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 362) * Bw)) +
        ∑ _msg : Message, (Bw * (A * ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) ^ M_FTS) +
          G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) * (A * Bw)) :=
        add_le_add hconc (Finset.sum_le_sum fun msg _ => add_le_add (hmsgPart msg) (hcapPart msg))
    _ = ((D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 362) +
          (2 : ENNReal) ^ 256 * ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) ^ M_FTS +
          (2 : ENNReal) ^ 256 * (G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal))) * (A * Bw) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardMsg]; ring
    _ ≤ ((D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 362) + ENNReal.ofReal ((1 / 2) ^ 150) +
          ENNReal.ofReal ((1 / 2) ^ 129)) * (A * Bw) := by
        gcongr
        · exact msg_tail
        · exact cap_tail
    _ ≤ FAILURE * (A * Bw) := mul_le_mul' total_tail le_rfl

end Eager2

/-! ### 8. Completeness -/

/-- **Completeness (memoized signer)**: for every secret key, all `2^256` messages succeed with probability
    `≥ 1 - 2^-128` over the random oracle. -/
theorem completeness_core (href : OutputRefines) : submission.Completeness := by
  classical
  intro sk
  have hsum : Pr[= true | withRandomOracle (submission.everyMessageSucceeds sk)] +
      Pr[= false | withRandomOracle (submission.everyMessageSucceeds sk)] = 1 := by
    have hc := probEvent_compl (withRandomOracle (submission.everyMessageSucceeds sk))
      (fun b : Bool => b = true)
    have hfail : Pr[⊥ | withRandomOracle (submission.everyMessageSucceeds sk)] = 0 := by simp
    have hne : (fun b : Bool => ¬ (b = true)) = (fun b : Bool => b = false) := by
      funext b; cases b <;> simp
    rw [hfail, tsub_zero, hne, probEvent_eq_eq_probOutput, probEvent_eq_eq_probOutput] at hc
    exact hc
  suffices hfailBound : Pr[= false | withRandomOracle (submission.everyMessageSucceeds sk)] ≤ FAILURE by
    exact tsub_le_iff_right.mpr (by rw [← hsum]; exact add_le_add le_rfl hfailBound)
  have hfoot : footprint (submission.everyMessageSucceeds sk) ⊆ Dc sk :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have heager := hashEager (submission.everyMessageSucceeds sk) (Dc sk) hfoot ∅
  have hprobEq : Pr[= false | withRandomOracle (submission.everyMessageSucceeds sk)] =
      ((Fintype.card {g : Dc sk → BitVec 256 //
          evalWithAnswerFn (extend (Dc sk) ∅ g) (submission.everyMessageSucceeds sk) = false} : ENNReal) /
        (Fintype.card (Dc sk → BitVec 256) : ENNReal)) := by
    rw [probOutput_def, withRandomOracle, heager, ← probOutput_def,
      ← probEvent_eq_eq_probOutput, probEvent_bind_eq_tsum]
    have hstep : ∀ g : Dc sk → BitVec 256,
        Pr[fun b => b = false | (pure (evalWithAnswerFn (extend (Dc sk) ∅ g)
            (submission.everyMessageSucceeds sk)) : ProbComp Bool)] =
          if evalWithAnswerFn (extend (Dc sk) ∅ g) (submission.everyMessageSucceeds sk) = false then 1 else 0 := by
      intro g; by_cases hb : evalWithAnswerFn (extend (Dc sk) ∅ g) (submission.everyMessageSucceeds sk) = false
      · simp [hb]
      · simp [hb]
    simp_rw [hstep]
    let _ : SampleableType (Dc sk → BitVec 256) := tableSampler (Dc sk)
    have hprobUnif : ∀ g : Dc sk → BitVec 256,
        Pr[= g | tableDraw (Dc sk)] = (Fintype.card (Dc sk → BitVec 256) : ENNReal)⁻¹ := by
      intro g
      unfold tableDraw
      rw [probOutput_uniformSample]
    simp_rw [hprobUnif]
    rw [tsum_fintype, Finset.sum_congr rfl (fun g _ => by rw [mul_ite, mul_one, mul_zero]),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv, ← Fintype.card_subtype]
  rw [hprobEq]
  have hfiber : ∀ glo : Dlo sk → BitVec 256,
      (Fintype.card {ghi : Dhi sk → BitVec 256 //
          evalWithAnswerFn (extend (Dc sk) ∅ ((splitD sk).symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} : ENNReal) /
        (Fintype.card (Dhi sk → BitVec 256) : ENNReal) ≤ FAILURE := by
    intro glo
    have hc : Fintype.card {ghi : Dhi sk → BitVec 256 //
          evalWithAnswerFn (extend (Dc sk) ∅ ((splitD sk).symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} =
        Fintype.card {p : (Dm sk → BitVec 256) × (Dw sk → BitVec 256) //
          evalWithAnswerFn (hOf sk glo p.1 p.2) (submission.everyMessageSucceeds sk) = false} :=
      Fintype.card_congr ((splitH sk).subtypeEquiv (fun ghi => by
        simp only [hOf, Prod.mk.eta, Equiv.symm_apply_apply]))
    have hden : Fintype.card (Dhi sk → BitVec 256) =
        Fintype.card (Dm sk → BitVec 256) * Fintype.card (Dw sk → BitVec 256) := by
      rw [Fintype.card_congr (splitH sk), Fintype.card_prod]
    rw [hc, hden, Nat.cast_mul]
    exact ENNReal.div_le_of_le_mul (fiber_bound sk href glo)
  let eAll : {g : Dc sk → BitVec 256 //
      evalWithAnswerFn (extend (Dc sk) ∅ g) (submission.everyMessageSucceeds sk) = false} ≃
      (glo : Dlo sk → BitVec 256) × {ghi : Dhi sk → BitVec 256 //
        evalWithAnswerFn (extend (Dc sk) ∅ ((splitD sk).symm (glo, ghi)))
          (submission.everyMessageSucceeds sk) = false} := {
    toFun := fun ⟨g, hg⟩ =>
      ⟨((splitD sk) g).1, ⟨((splitD sk) g).2, by simpa [(splitD sk).symm_apply_apply] using hg⟩⟩
    invFun := fun ⟨glo, ⟨ghi, hgh⟩⟩ => ⟨(splitD sk).symm (glo, ghi), hgh⟩
    left_inv := fun ⟨g, _⟩ => by apply Subtype.ext; exact (splitD sk).symm_apply_apply g
    right_inv := fun ⟨glo, ⟨ghi, hgh⟩⟩ => by
      have h1 : ((splitD sk) ((splitD sk).symm (glo, ghi))).1 = glo :=
        congrArg Prod.fst ((splitD sk).apply_symm_apply (glo, ghi))
      have h2 : ((splitD sk) ((splitD sk).symm (glo, ghi))).2 = ghi :=
        congrArg Prod.snd ((splitD sk).apply_symm_apply (glo, ghi))
      exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [h1])).mpr h2)
  }
  have hcardAll :
      (Fintype.card {g : Dc sk → BitVec 256 //
          evalWithAnswerFn (extend (Dc sk) ∅ g) (submission.everyMessageSucceeds sk) = false} : ENNReal) =
      ∑ glo : Dlo sk → BitVec 256,
        (Fintype.card {ghi : Dhi sk → BitVec 256 //
          evalWithAnswerFn (extend (Dc sk) ∅ ((splitD sk).symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} : ENNReal) := by
    rw [Fintype.card_congr eAll, Fintype.card_sigma, Nat.cast_sum]
  have hcardDenom :
      (Fintype.card (Dc sk → BitVec 256) : ENNReal) =
        (Fintype.card (Dlo sk → BitVec 256) : ENNReal) *
        (Fintype.card (Dhi sk → BitVec 256) : ENNReal) := by
    rw [Fintype.card_congr (splitD sk), Fintype.card_prod, Nat.cast_mul]
  have hloPos : (Fintype.card (Dlo sk → BitVec 256) : ENNReal) ≠ 0 := card_fun_ne_zero _
  have hloTop : (Fintype.card (Dlo sk → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hhiPos : (Fintype.card (Dhi sk → BitVec 256) : ENNReal) ≠ 0 := card_fun_ne_zero _
  have hhiTop : (Fintype.card (Dhi sk → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hcardAll, hcardDenom]
  have hsumDiv : (∑ glo : Dlo sk → BitVec 256,
        (Fintype.card {ghi : Dhi sk → BitVec 256 //
          evalWithAnswerFn (extend (Dc sk) ∅ ((splitD sk).symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} : ENNReal)) /
        ((Fintype.card (Dlo sk → BitVec 256) : ENNReal) *
          (Fintype.card (Dhi sk → BitVec 256) : ENNReal)) =
      ∑ glo : Dlo sk → BitVec 256,
        (Fintype.card {ghi : Dhi sk → BitVec 256 //
          evalWithAnswerFn (extend (Dc sk) ∅ ((splitD sk).symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} : ENNReal) /
        ((Fintype.card (Dlo sk → BitVec 256) : ENNReal) *
          (Fintype.card (Dhi sk → BitVec 256) : ENNReal)) := by
    rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
    simp_rw [← ENNReal.div_eq_inv_mul]
  rw [hsumDiv]
  calc ∑ glo : Dlo sk → BitVec 256,
        (Fintype.card {ghi : Dhi sk → BitVec 256 //
          evalWithAnswerFn (extend (Dc sk) ∅ ((splitD sk).symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} : ENNReal) /
        ((Fintype.card (Dlo sk → BitVec 256) : ENNReal) *
          (Fintype.card (Dhi sk → BitVec 256) : ENNReal))
      = ∑ glo : Dlo sk → BitVec 256,
        ((Fintype.card {ghi : Dhi sk → BitVec 256 //
          evalWithAnswerFn (extend (Dc sk) ∅ ((splitD sk).symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} : ENNReal) /
          (Fintype.card (Dhi sk → BitVec 256) : ENNReal)) /
        (Fintype.card (Dlo sk → BitVec 256) : ENNReal) := by
          apply Finset.sum_congr rfl; intro glo _
          rw [mul_comm, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hhiPos) (Or.inl hhiTop)]
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
    _ ≤ ∑ _glo : Dlo sk → BitVec 256, FAILURE / (Fintype.card (Dlo sk → BitVec 256) : ENNReal) :=
        Finset.sum_le_sum fun glo _ => ENNReal.div_le_div_right (hfiber glo) _
    _ = FAILURE := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hloPos hloTop, one_mul]

end ShrincsGolfCandidate.Bgs4.Budgets
