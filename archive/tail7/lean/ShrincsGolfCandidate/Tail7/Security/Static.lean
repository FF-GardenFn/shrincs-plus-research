import ShrincsGolfCandidate.Tail7.Security.StaticNoHandle

/-!
# Tail7 security, package `Static`: the fixed-oracle reduction to the parent

`tail7/SECURITY-ROUTE.md`, section 2. For a fixed oracle `h`, if Tail7's search stops at counter `c`
(`winner h s = some c`), Tail7's key generation and signer on `h` are the parent's on `swapHash c h`
(the signer up to the dropped byte). Parts 1 and 2 (`StaticSwap.lean`, `StaticNoHandle.lean`) hold the swap
and the `NoHandle` device; this file holds:

* item 3, the tree: `canonSpine_swapHash`, the unchanged subtrees `l3Sub_swapHash_*`, the trials under the
  swap (`trialAt_swapHash_zero`, `trialAt_swapHash_self`, `trialAt_swapHash_other`, `trialAt_swapHash`), the
  built tree under the swap (`evalWithAnswerFn_buildL3CacheM_swapHash`) and its relation to the searched tree,
  equal up to the value stored at the top (`TopEq`, `topEq_buildL3CacheM_swapHash`), with the accessors that
  agree on such trees;
* item 4: `winner_eq_some_iff`, `winner_eq_some_iff'`, `evalWithAnswerFn_fparM`;
* item 5: `evalWithAnswerFn_keygenIdeal7_of_winner`, `evalWithAnswerFn_keygenIdeal7_of_winner_none`;
* item 6: `evalWithAnswerFn_signIdeal7_of_winner`, `evalWithAnswerFn_signIdeal7_of_winner_none`, through the
  signer's cache congruence (`signTryLoopMemo_congr`) and `noHandle_signTryLoopMemo`;
* item 7: `calls_buildL3CacheM` (`390,079` calls; the `392,639` of the route is the block count),
  `calls_keygenIdeal`, `calls_keygenIdeal7`, `calls_keygenIdeal7_ge`, `calls_signIdeal7_pos`.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind)
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (calls calls_bind calls_hQuery calls_pure)
open ShrincsGolfCandidate.Tail7

/-! ## Item 3 · The tree under the swap -/

theorem l3Sub_swapHash_of_noHandle {c : Nat} {h : Hash} {s : BitVec 128} {n b : Nat}
    (hn : NoHandle (buildTreeCacheM s 3 0 n b)) : l3Sub (swapHash c h) s n b = l3Sub h s n b :=
  evalWithAnswerFn_swapHash_of_noHandle hn c h

/-- Every subtree of height `≤ 5` is unchanged (in particular the handle's children, nodes `14`, `15`). -/
theorem l3Sub_swapHash_le5 (c : Nat) (h : Hash) (s : BitVec 128) {n : Nat} (hn : n ≤ 5) (b : Nat) :
    l3Sub (swapHash c h) s n b = l3Sub h s n b :=
  l3Sub_swapHash_of_noHandle (noHandle_buildTreeCacheM_le5 s 3 0 n b hn)

/-- Height `6` off the handle (node `6`, `s6`, among them). -/
theorem l3Sub_swapHash_6 (c : Nat) (h : Hash) (s : BitVec 128) {b : Nat} (hb : b % 4096 ≠ 7) :
    l3Sub (swapHash c h) s 6 b = l3Sub h s 6 b :=
  l3Sub_swapHash_of_noHandle (noHandle_buildTreeCacheM_6 s 3 0 b hb)

/-- Height `7` off the handle's ancestor (node `2`, `s7`, among them). -/
theorem l3Sub_swapHash_7 (c : Nat) (h : Hash) (s : BitVec 128) {b : Nat} (hb : b % 2048 ≠ 3) :
    l3Sub (swapHash c h) s 7 b = l3Sub h s 7 b :=
  l3Sub_swapHash_of_noHandle (noHandle_buildTreeCacheM_7 s 3 0 b hb)

/-- The left root child (node `0` at height field `7`), from its two height-`7` children. -/
theorem l3Sub_swapHash_8_0 (c : Nat) (h : Hash) (s : BitVec 128) : l3Sub (swapHash c h) s 8 0 = l3Sub h s 8 0 := by
  have e1 : l3Sub (swapHash c h) s 8 0 =
      .node (swapHash c h (wireH 3 0 0 7 (merkleNodeOf (l3Sub (swapHash c h) s 7 0).root)
          (merkleNodeOf (l3Sub (swapHash c h) s 7 1).root)))
        (l3Sub (swapHash c h) s 7 0) (l3Sub (swapHash c h) s 7 1) :=
    evalWithAnswerFn_buildTreeCacheM_node (swapHash c h) s 3 0 7 8 0 0 1 rfl rfl rfl
  have e2 : l3Sub h s 8 0 =
      .node (h (wireH 3 0 0 7 (merkleNodeOf (l3Sub h s 7 0).root) (merkleNodeOf (l3Sub h s 7 1).root)))
        (l3Sub h s 7 0) (l3Sub h s 7 1) :=
    evalWithAnswerFn_buildTreeCacheM_node h s 3 0 7 8 0 0 1 rfl rfl rfl
  rw [e1, e2, l3Sub_swapHash_7 c h s (b := 0) (by decide), l3Sub_swapHash_7 c h s (b := 1) (by decide),
    swapHash_wireH_of_not (l := 3) (i := 0) (ht := 7) (by decide)]

/-- Item 3: the search inputs are the same under the swap. -/
theorem canonSpine_swapHash (c : Nat) (h : Hash) (s : BitVec 128) :
    canonSpine (swapHash c h) s = canonSpine h s := by
  unfold canonSpine
  rw [l3Sub_swapHash_le5 c h s (n := 5) le_rfl 14, l3Sub_swapHash_le5 c h s (n := 5) le_rfl 15,
    l3Sub_swapHash_6 c h s (b := 6) (by decide), l3Sub_swapHash_7 c h s (b := 2) (by decide),
    l3Sub_swapHash_8_0 c h s]

/-! ### The trials under the swap -/

theorem trialA_swapHash_zero (c : Nat) (h : Hash) (kl kr : Node) :
    trialA (swapHash c h) kl kr 0 = trialA h kl kr c :=
  swapHash_wireH_zero c h kl kr

theorem trialA_swapHash_self (c : Nat) (h : Hash) (kl kr : Node) :
    trialA (swapHash c h) kl kr c = trialA h kl kr 0 :=
  swapHash_wireH_self c h kl kr

theorem trialA_swapHash_other {c j : Nat} (h : Hash) (kl kr : Node) (hc : c < 2 ^ 64) (hj : j < 2 ^ 64)
    (hj0 : j ≠ 0) (hjc : j ≠ c) : trialA (swapHash c h) kl kr j = trialA h kl kr j :=
  swapHash_wireH_other h hc hj hj0 hjc kl kr

/-- The counter that `swapQ c` sends counter `j` to. -/
def swapIdx (c j : Nat) : Nat := if j = 0 then c else if j = c then 0 else j

theorem trialA_swapHash {c j : Nat} (h : Hash) (kl kr : Node) (hc : c < 2 ^ 64) (hj : j < 2 ^ 64) :
    trialA (swapHash c h) kl kr j = trialA h kl kr (swapIdx c j) := by
  unfold swapIdx
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos rfl]
    exact trialA_swapHash_zero c h kl kr
  · rw [if_neg hj0]
    by_cases hjc : j = c
    · subst hjc
      rw [if_pos rfl]
      exact trialA_swapHash_self j h kl kr
    · rw [if_neg hjc]
      exact trialA_swapHash_other h kl kr hc hj hj0 hjc

theorem trialB_swapHash {c j : Nat} (h : Hash) (kl kr s6 : Node) (hc : c < 2 ^ 64) (hj : j < 2 ^ 64) :
    trialB (swapHash c h) kl kr s6 j = trialB h kl kr s6 (swapIdx c j) := by
  show @Eq (BitVec 256) (swapHash c h (wireH 3 0 3 6 s6 (merkleNodeOf (trialA (swapHash c h) kl kr j))))
    (h (wireH 3 0 3 6 s6 (merkleNodeOf (trialA h kl kr (swapIdx c j)))))
  rw [swapHash_wireH_of_not (l := 3) (i := 3) (ht := 6) (by decide), trialA_swapHash h kl kr hc hj]

theorem trialY_swapHash {c j : Nat} (h : Hash) (kl kr s6 s7 : Node) (hc : c < 2 ^ 64) (hj : j < 2 ^ 64) :
    trialY (swapHash c h) kl kr s6 s7 j = trialY h kl kr s6 s7 (swapIdx c j) := by
  show @Eq (BitVec 256) (swapHash c h (wireH 3 0 1 7 s7 (merkleNodeOf (trialB (swapHash c h) kl kr s6 j))))
    (h (wireH 3 0 1 7 s7 (merkleNodeOf (trialB h kl kr s6 (swapIdx c j)))))
  rw [swapHash_wireH_of_not (l := 3) (i := 1) (ht := 7) (by decide), trialB_swapHash h kl kr s6 hc hj]

/-- Item 3: the three answers of trial `j` under the swap are those of trial `swapIdx c j` under `h`. -/
theorem trialAt_swapHash {c j : Nat} (h : Hash) (kl kr s6 s7 : Node) (hc : c < 2 ^ 64) (hj : j < 2 ^ 64) :
    trialAt (swapHash c h) kl kr s6 s7 j = trialAt h kl kr s6 s7 (swapIdx c j) := by
  unfold trialAt
  rw [trialA_swapHash h kl kr hc hj, trialB_swapHash h kl kr s6 hc hj, trialY_swapHash h kl kr s6 s7 hc hj]

/-- Item 3: trial `0` under the swap is trial `c` under `h`. -/
theorem trialAt_swapHash_zero {c : Nat} (h : Hash) (kl kr s6 s7 : Node) (hc : c < 2 ^ 64) :
    trialAt (swapHash c h) kl kr s6 s7 0 = trialAt h kl kr s6 s7 c := by
  rw [trialAt_swapHash h kl kr s6 s7 hc (by norm_num)]
  simp [swapIdx]

/-- Item 3: trial `c` under the swap is trial `0` under `h`. -/
theorem trialAt_swapHash_self {c : Nat} (h : Hash) (kl kr s6 s7 : Node) (hc : c < 2 ^ 64) :
    trialAt (swapHash c h) kl kr s6 s7 c = trialAt h kl kr s6 s7 0 := by
  rw [trialAt_swapHash h kl kr s6 s7 hc hc]
  unfold swapIdx
  by_cases hc0 : c = 0
  · simp [hc0]
  · simp [hc0]

/-- Item 3: every other trial is unchanged. -/
theorem trialAt_swapHash_other {c j : Nat} (h : Hash) (kl kr s6 s7 : Node) (hc : c < 2 ^ 64)
    (hj : j < 2 ^ 64) (hj0 : j ≠ 0) (hjc : j ≠ c) :
    trialAt (swapHash c h) kl kr s6 s7 j = trialAt h kl kr s6 s7 j := by
  rw [trialAt_swapHash h kl kr s6 s7 hc hj]
  simp [swapIdx, hj0, hjc]

theorem trialHit_swapHash {c j : Nat} (h : Hash) (kl kr s6 s7 xL : Node) (hc : c < 2 ^ 64) (hj : j < 2 ^ 64) :
    trialHit (swapHash c h) kl kr s6 s7 xL j ↔ trialHit h kl kr s6 s7 xL (swapIdx c j) := by
  show f7 (merkleNodeOf (trialY (swapHash c h) kl kr s6 s7 j)) = f7 xL ↔
    f7 (merkleNodeOf (trialY h kl kr s6 s7 (swapIdx c j))) = f7 xL
  rw [trialY_swapHash h kl kr s6 s7 hc hj]

/-! ### The built tree under the swap -/

/-- Item 3: the parent's top tree built under `swapHash c h`, explicitly. The handle, its parent and the right
    root child carry trial `c`'s three answers; every other subtree is the parent's own under `h`; the stored
    top value is the hash of the root children `xL` and `merkleNodeOf y`. -/
theorem evalWithAnswerFn_buildL3CacheM_swapHash (c : Nat) (h : Hash) (s : BitVec 128) :
    evalWithAnswerFn (swapHash c h) (buildL3CacheM s) =
      .node (h (wireH 3 0 0 8 (canonSpine h s).xL
          (merkleNodeOf (trialY h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6
            (canonSpine h s).s7 c))))
        (l3Sub h s 8 0)
        (.node (trialY h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7 c)
          (l3Sub h s 7 2)
          (.node (trialB h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 c) (l3Sub h s 6 6)
            (.node (trialA h (canonSpine h s).kl (canonSpine h s).kr c) (l3Sub h s 5 14) (l3Sub h s 5 15)))) := by
  rw [evalWithAnswerFn_buildL3CacheM_eq, l3Sub_8_1, l3Sub_7_3, l3Sub_6_7,
    l3Sub_swapHash_8_0 c h s, l3Sub_swapHash_7 c h s (b := 2) (by decide),
    l3Sub_swapHash_6 c h s (b := 6) (by decide), l3Sub_swapHash_le5 c h s (n := 5) le_rfl 14,
    l3Sub_swapHash_le5 c h s (n := 5) le_rfl 15,
    swapHash_wireH_zero, swapHash_wireH_of_not (l := 3) (i := 3) (ht := 6) (by decide),
    swapHash_wireH_of_not (l := 3) (i := 1) (ht := 7) (by decide),
    swapHash_wireH_of_not (l := 3) (i := 0) (ht := 8) (by decide)]
  rfl

/-- Two trees equal up to the value stored at the top (both nodes, same children). -/
def TopEq (t1 t2 : MerkleTree) : Prop := ∃ v1 v2 L R, t1 = .node v1 L R ∧ t2 = .node v2 L R

theorem topEq_symm {t1 t2 : MerkleTree} (ht : TopEq t1 t2) : TopEq t2 t1 := by
  obtain ⟨v1, v2, L, R, rfl, rfl⟩ := ht
  exact ⟨v2, v1, L, R, rfl, rfl⟩

/-- Item 3: the parent's tree built under the swap equals the searched tree (the parent's tree under `h` with
    trial `c` written into the spine by `setSpine`) except for the value stored at the top: the swapped build
    stores the true new root there, `setSpine` keeps the stale one. -/
theorem topEq_buildL3CacheM_swapHash (c : Nat) (h : Hash) (s : BitVec 128) :
    TopEq (evalWithAnswerFn (swapHash c h) (buildL3CacheM s))
      (setSpine (trialA h (canonSpine h s).kl (canonSpine h s).kr c)
        (trialB h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 c)
        (trialY h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7 c)
        (evalWithAnswerFn h (buildL3CacheM s))) := by
  rw [evalWithAnswerFn_buildL3CacheM_swapHash, evalWithAnswerFn_buildL3CacheM_eq h s, l3Sub_8_1 h s,
    l3Sub_7_3 h s, l3Sub_6_7 h s]
  exact ⟨_, _, _, _, rfl, rfl⟩

theorem topEq_leftChild {t1 t2 : MerkleTree} (ht : TopEq t1 t2) : t1.leftChild = t2.leftChild := by
  obtain ⟨v1, v2, L, R, rfl, rfl⟩ := ht
  rfl

theorem topEq_rightChild {t1 t2 : MerkleTree} (ht : TopEq t1 t2) : t1.rightChild = t2.rightChild := by
  obtain ⟨v1, v2, L, R, rfl, rfl⟩ := ht
  rfl

theorem topEq_authPath {t1 t2 : MerkleTree} (ht : TopEq t1 t2) (n tl : Nat) :
    t1.authPath n tl = t2.authPath n tl := by
  obtain ⟨v1, v2, L, R, rfl, rfl⟩ := ht
  cases n <;> rfl

theorem topEq_leafAt {t1 t2 : MerkleTree} (ht : TopEq t1 t2) {n : Nat} (hn : 0 < n) (tl : Nat) :
    t1.leafAt n tl = t2.leafAt n tl := by
  obtain ⟨v1, v2, L, R, rfl, rfl⟩ := ht
  cases n with
  | zero => omega
  | succ n => rfl

theorem topEq_l3CarryFn {t1 t2 : MerkleTree} (ht : TopEq t1 t2) : l3CarryFn t1 = l3CarryFn t2 := by
  unfold l3CarryFn
  rw [topEq_leftChild ht, topEq_rightChild ht]

theorem topEq_spineOf {t1 t2 : MerkleTree} (ht : TopEq t1 t2) : spineOf t1 = spineOf t2 := by
  obtain ⟨v1, v2, L, R, rfl, rfl⟩ := ht
  rfl

/-! ### The signer reads the cache only through the accessors -/

theorem htHeight_pos (l : Nat) : 0 < htHeight l := by
  unfold htHeight; split <;> omega

theorem sibNodeM_congr {T T' : MerkleTree} (hT : TopEq T T') (skSeed : BitVec 128) :
    sibNodeM skSeed T = sibNodeM skSeed T' := by
  funext layer tree leaf
  unfold sibNodeM
  split_ifs
  · rfl
  · rw [topEq_leafAt hT (htHeight_pos layer)]

theorem htLayerSignM_congr {T T' : MerkleTree} (hT : TopEq T T') (skSeed : BitVec 128) :
    htLayerSignM skSeed T = htLayerSignM skSeed T' := by
  funext layer tree leaf vf
  unfold htLayerSignM
  split_ifs
  · rfl
  · rw [topEq_authPath hT]

theorem signHtLoopE_congr {T T' : MerkleTree} (hT : TopEq T T') (skSeed : BitVec 128) :
    signHtLoopE skSeed T = signHtLoopE skSeed T' := by
  funext rem
  induction rem with
  | zero => funext remPos cur s1s oths auths ctrs; rfl
  | succ rem ih =>
    funext remPos cur s1s oths auths ctrs
    simp only [signHtLoopE]
    rw [sibNodeM_congr hT, htLayerSignM_congr hT, ih]

/-- Item 6 (a): the signer's loop is the same computation on two caches equal up to the top stored value. -/
theorem signTryLoopMemo_congr {T T' : MerkleTree} (hT : TopEq T T') (skSeed : BitVec 128) (r0 : RVal)
    (msg : Message) : signTryLoopMemo skSeed r0 msg T = signTryLoopMemo skSeed r0 msg T' := by
  funext fuel
  induction fuel with
  | zero => funext i m k; rfl
  | succ fuel ih =>
    funext i m k
    simp only [signTryLoopMemo]
    rw [topEq_l3CarryFn hT, signHtLoopE_congr hT, ih]

/-! ## Item 4 · The search outcome in the parent's coordinates -/

private theorem lt_two64_of_lt_cap {j : Nat} (hj : j < SEARCH_CAP) : j < 2 ^ 64 := by
  have : (12288 : Nat) < 2 ^ 64 := by norm_num
  unfold SEARCH_CAP at hj
  omega

/-- `Fpar c (swapHash c h) s` is "trial `c` hits and every earlier trial misses" under `h`. -/
theorem fpar_swapHash_iff {c : Nat} (h : Hash) (s : BitVec 128) (hc : c < SEARCH_CAP) :
    Fpar c (swapHash c h) s ↔
      trialHit h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7
          (canonSpine h s).xL c ∧
        ∀ j, j < c → ¬ trialHit h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6
          (canonSpine h s).s7 (canonSpine h s).xL j := by
  have hc64 : c < 2 ^ 64 := lt_two64_of_lt_cap hc
  have hle : ∀ j, j ≤ c → j < 2 ^ 64 := fun j hj => lt_two64_of_lt_cap (lt_of_le_of_lt hj hc)
  simp only [Fpar, canonSpine_swapHash]
  rw [trialHit_swapHash (j := 0) h _ _ _ _ _ hc64 (by norm_num)]
  have hs0 : swapIdx c 0 = c := by simp [swapIdx]
  rw [hs0]
  constructor
  · rintro ⟨h0, hrest⟩
    refine ⟨h0, fun j hj => ?_⟩
    by_cases hj0 : j = 0
    · subst hj0
      have hcc := hrest c (by omega) le_rfl
      rw [trialHit_swapHash h _ _ _ _ _ hc64 hc64] at hcc
      have hsc : swapIdx c c = 0 := by simp [swapIdx, show c ≠ 0 by omega]
      rwa [hsc] at hcc
    · have hjj := hrest j (by omega) hj.le
      rw [trialHit_swapHash h _ _ _ _ _ hc64 (hle j hj.le)] at hjj
      have hsj : swapIdx c j = j := by simp [swapIdx, hj0, show j ≠ c by omega]
      rwa [hsj] at hjj
  · rintro ⟨h0, hmin⟩
    refine ⟨h0, fun j hj1 hjc => ?_⟩
    rw [trialHit_swapHash h _ _ _ _ _ hc64 (hle j hjc)]
    by_cases hjc' : j = c
    · subst hjc'
      have hsc : swapIdx j j = 0 := by simp [swapIdx, show j ≠ 0 by omega]
      rw [hsc]
      exact hmin 0 (by omega)
    · have hsj : swapIdx c j = j := by simp [swapIdx, show j ≠ 0 by omega, hjc']
      rw [hsj]
      exact hmin j (by omega)

/-- Item 4: the search stops at `c` exactly when `c` is below the cap and the parent's event `Fpar c` holds
    for the swapped oracle. -/
theorem winner_eq_some_iff' {h : Hash} {s : BitVec 128} {c : Nat} :
    winner h s = some c ↔ c < SEARCH_CAP ∧ Fpar c (swapHash c h) s := by
  unfold winner
  simp only []
  rw [firstMatch_eq_some_iff]
  constructor
  · rintro ⟨-, hlt, hhit, hmin⟩
    have hc : c < SEARCH_CAP := by omega
    exact ⟨hc, (fpar_swapHash_iff h s hc).2 ⟨hhit, fun j hj => hmin j (Nat.zero_le _) hj⟩⟩
  · rintro ⟨hc, hF⟩
    obtain ⟨hhit, hmin⟩ := (fpar_swapHash_iff h s hc).1 hF
    exact ⟨Nat.zero_le _, by omega, hhit, fun j _ hj => hmin j hj⟩

/-- Item 4, below the cap. -/
theorem winner_eq_some_iff {h : Hash} {s : BitVec 128} {c : Nat} (hc : c < SEARCH_CAP) :
    winner h s = some c ↔ Fpar c (swapHash c h) s := by
  rw [winner_eq_some_iff']
  exact ⟨fun hh => hh.2, fun hh => ⟨hc, hh⟩⟩

theorem winner_lt_cap {h : Hash} {s : BitVec 128} {c : Nat} (hw : winner h s = some c) : c < SEARCH_CAP :=
  (winner_eq_some_iff'.1 hw).1

theorem evalWithAnswerFn_trialM (h : Hash) (sp : Spine) (j : Nat) :
    evalWithAnswerFn h (trialM sp j) =
      (trialA h sp.kl sp.kr j, trialB h sp.kl sp.kr sp.s6 j, trialY h sp.kl sp.kr sp.s6 sp.s7 j) := by
  unfold trialM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  rfl

theorem evalWithAnswerFn_failLoop (h : Hash) (sp : Spine) :
    ∀ n j, evalWithAnswerFn h (failLoop sp n j) =
      decide (∀ i, j ≤ i → i < j + n → ¬ trialHit h sp.kl sp.kr sp.s6 sp.s7 sp.xL i) := by
  intro n
  induction n with
  | zero =>
    intro j
    simp only [failLoop, evalWithAnswerFn_pure]
    symm
    rw [decide_eq_true_iff]
    intro i h1 h2
    omega
  | succ n ih =>
    intro j
    simp only [failLoop, evalWithAnswerFn_bind, evalWithAnswerFn_trialM]
    by_cases hit : trialHit h sp.kl sp.kr sp.s6 sp.s7 sp.xL j
    · rw [if_pos hit, evalWithAnswerFn_pure]
      symm
      rw [decide_eq_false_iff_not]
      intro hall
      exact hall j le_rfl (by omega) hit
    · rw [if_neg hit, ih (j + 1)]
      apply decide_eq_decide.mpr
      constructor
      · intro hall i h1 h2
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · exact hit
        · exact hall i (by omega) (by omega)
      · intro hall i h1 h2
        exact hall i (by omega) (by omega)

/-- Item 4: the honest recomputation of the weight returns its truth value. -/
theorem evalWithAnswerFn_fparM (h : Hash) (c : Nat) (s : BitVec 128) :
    evalWithAnswerFn h (fparM c s) = decide (Fpar c h s) := by
  unfold fparM
  simp only [evalWithAnswerFn_bind, spineOf_buildL3CacheM, evalWithAnswerFn_trialM]
  by_cases h0 : trialHit h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7
      (canonSpine h s).xL 0
  · rw [if_pos h0, evalWithAnswerFn_failLoop]
    apply decide_eq_decide.mpr
    simp only [Fpar]
    constructor
    · intro hall
      exact ⟨h0, fun j h1 h2 => hall j h1 (by omega)⟩
    · rintro ⟨-, hall⟩ i h1 h2
      exact hall i h1 (by omega)
  · rw [if_neg h0, evalWithAnswerFn_pure]
    symm
    rw [decide_eq_false_iff_not]
    simp only [Fpar]
    exact fun hF => h0 hF.1

/-! ## Item 5 · Key generation -/

/-- The parent's key generation on any oracle: the public key is read from the root of the built top tree. -/
theorem evalWithAnswerFn_keygenIdeal_eq (g : Hash) (sk : SecretKey) :
    evalWithAnswerFn g (keygenIdeal sk) =
      some (pkRootOf (evalWithAnswerFn g (buildL3CacheM (skSeedOf sk))).root) := by
  have hr := (compBlocks_buildTreeCacheM g (skSeedOf sk) 3 0 (htHeight 3) 0).2
  unfold keygenIdeal buildL3CacheM
  rw [hr, evalWithAnswerFn_bind]
  generalize evalWithAnswerFn g (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = res
  rcases res with ⟨root, a, b⟩
  rfl

theorem evalWithAnswerFn_keygenIdeal_swapHash (c : Nat) (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn (swapHash c h) (keygenIdeal sk) =
      some (pkRootOf (h (wireH 3 0 0 8 (canonSpine h (skSeedOf sk)).xL
        (merkleNodeOf (trialY h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr
          (canonSpine h (skSeedOf sk)).s6 (canonSpine h (skSeedOf sk)).s7 c))))) := by
  rw [evalWithAnswerFn_keygenIdeal_eq, evalWithAnswerFn_buildL3CacheM_swapHash]
  rfl

/-- Item 5: if the search stops at `c`, Tail7's key generation on `h` is the parent's on `swapHash c h`. -/
theorem evalWithAnswerFn_keygenIdeal7_of_winner {h : Hash} {sk : SecretKey} {c : Nat}
    (hw : winner h (skSeedOf sk) = some c) :
    evalWithAnswerFn h (keygenIdeal7 sk) = evalWithAnswerFn (swapHash c h) (keygenIdeal sk) := by
  have hfm : firstMatch h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr
      (canonSpine h (skSeedOf sk)).s6 (canonSpine h (skSeedOf sk)).s7 (canonSpine h (skSeedOf sk)).xL
      SEARCH_CAP 0 = some c := hw
  rw [evalWithAnswerFn_keygenIdeal7 h sk (spineOf_buildL3CacheM h (skSeedOf sk)), hfm,
    evalWithAnswerFn_keygenIdeal_swapHash]
  rfl

/-- Item 5: at the cap Tail7's key generation fails. -/
theorem evalWithAnswerFn_keygenIdeal7_of_winner_none {h : Hash} {sk : SecretKey}
    (hw : winner h (skSeedOf sk) = none) : evalWithAnswerFn h (keygenIdeal7 sk) = none := by
  have hfm : firstMatch h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr
      (canonSpine h (skSeedOf sk)).s6 (canonSpine h (skSeedOf sk)).s7 (canonSpine h (skSeedOf sk)).xL
      SEARCH_CAP 0 = none := hw
  rw [evalWithAnswerFn_keygenIdeal7 h sk (spineOf_buildL3CacheM h (skSeedOf sk)), hfm]
  rfl

/-! ## Item 6 · Signing -/

/-- The parent's signer after its cache build: the trial loop on the cache `T`, then the encoder. -/
def signTail (sk : SecretKey) (msg : Message) (rAns : BitVec 256) (T : MerkleTree) :
    OracleComp HashSpec (Option (Bytes S_BYTES)) := do
  let res ← signTryLoopMemo (skSeedOf sk) (rOfAns rAns) msg T M_FTS 0 MemoPR.empty 0
  match res with
  | none => pure none
  | some (r, fts, (s1s, oths, auths, ctrsHt)) =>
      pure (some (encodeSig (mkParsedSig r fts s1s oths auths ctrsHt)))

theorem signIdeal_eq_tail (sk : SecretKey) (msg : Message) :
    signIdeal (sk, msg) = (hQuery (wirePrfMsg (skPrfOf sk) msg) >>= fun rAns =>
      buildL3CacheM (skSeedOf sk) >>= fun T => signTail sk msg rAns T) := rfl

theorem signTail_congr {T T' : MerkleTree} (hT : TopEq T T') (sk : SecretKey) (msg : Message)
    (rAns : BitVec 256) : signTail sk msg rAns T = signTail sk msg rAns T' := by
  unfold signTail
  rw [signTryLoopMemo_congr hT]

/-- Item 6 (b): the signer after its cache build never asks a handle-header query. -/
theorem noHandle_signTail (sk : SecretKey) (msg : Message) (rAns : BitVec 256) (T : MerkleTree) :
    NoHandle (signTail sk msg rAns T) := by
  unfold signTail
  apply onlyQueries_bind (noHandle_signTryLoopMemo _ _ _ _ _ _ _ _)
  intro res
  rcases res with _ | ⟨r, fts, s1s, oths, auths, ctrsHt⟩ <;> exact onlyQueries_pure _ _

theorem evalWithAnswerFn_signIdeal_tail (g : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn g (signIdeal (sk, msg)) =
      evalWithAnswerFn g (signTail sk msg (g (wirePrfMsg (skPrfOf sk) msg))
        (evalWithAnswerFn g (buildL3CacheM (skSeedOf sk)))) := by
  rw [signIdeal_eq_tail]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]

theorem evalWithAnswerFn_signIdeal7_eq (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (signIdeal7 (sk, msg)) =
      (evalWithAnswerFn h (matchSearch (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))))).bind
        (fun T => (evalWithAnswerFn h (signTail sk msg (h (wirePrfMsg (skPrfOf sk) msg)) T)).map dropByte) := by
  unfold signIdeal7
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  generalize evalWithAnswerFn h (matchSearch (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk)))) = found
  rcases found with _ | T
  · rfl
  · unfold signTail
    simp only [evalWithAnswerFn_bind, Option.bind_some]
    generalize evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk) (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg
      T M_FTS 0 MemoPR.empty 0) = res
    rcases res with _ | ⟨r, fts, s1s, oths, auths, ctrsHt⟩ <;> rfl

/-- Item 6: if the search stops at `c`, Tail7's signer on `h` is the parent's on `swapHash c h` with the last
    byte dropped. -/
theorem evalWithAnswerFn_signIdeal7_of_winner {h : Hash} {sk : SecretKey} {c : Nat} (msg : Message)
    (hw : winner h (skSeedOf sk) = some c) :
    evalWithAnswerFn h (signIdeal7 (sk, msg)) =
      (evalWithAnswerFn (swapHash c h) (signIdeal (sk, msg))).map dropByte := by
  have hfm : firstMatch h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr
      (canonSpine h (skSeedOf sk)).s6 (canonSpine h (skSeedOf sk)).s7 (canonSpine h (skSeedOf sk)).xL
      SEARCH_CAP 0 = some c := hw
  rw [evalWithAnswerFn_signIdeal7_eq, evalWithAnswerFn_matchSearch_of_some h (spineOf_buildL3CacheM h (skSeedOf sk)),
    hfm, evalWithAnswerFn_signIdeal_tail, swapHash_of_not (not_handleHdr_wirePrfMsg (skPrfOf sk) msg),
    evalWithAnswerFn_swapHash_of_noHandle (noHandle_signTail _ _ _ _) c h,
    signTail_congr (topEq_buildL3CacheM_swapHash c h (skSeedOf sk))]
  rfl

/-- Item 6: at the cap Tail7's signer fails. -/
theorem evalWithAnswerFn_signIdeal7_of_winner_none {h : Hash} {sk : SecretKey} (msg : Message)
    (hw : winner h (skSeedOf sk) = none) : evalWithAnswerFn h (signIdeal7 (sk, msg)) = none := by
  have hfm : firstMatch h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr
      (canonSpine h (skSeedOf sk)).s6 (canonSpine h (skSeedOf sk)).s7 (canonSpine h (skSeedOf sk)).xL
      SEARCH_CAP 0 = none := hw
  rw [evalWithAnswerFn_signIdeal7_eq, evalWithAnswerFn_matchSearch_of_some h (spineOf_buildL3CacheM h (skSeedOf sk)),
    hfm]
  rfl

/-! ## Item 7 · Call counts -/

theorem calls_chainM (h : Hash) (layer tree leaf chain : Nat) :
    ∀ steps start nd, calls h (chainM layer tree leaf chain start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [chainM]
  | succ steps ih =>
    intro start nd
    unfold chainM
    rw [calls_bind, calls_hQuery, evalWithAnswerFn_hQuery, ih]
    omega

theorem calls_chainWithSave_none (h : Hash) (layer tree leaf ci maxStep : Nat) (s : Node) :
    calls h (chainWithSave layer tree leaf ci maxStep none s) = maxStep := by
  simp only [chainWithSave]
  rw [calls_bind, calls_chainM, calls_pure, Nat.add_zero]

/-- Calls of one present hypertree leaf: `(L + 1) / 2` PRF calls, `L · (w - 1)` chain steps, one leaf hash. -/
def htLeafCalls (layer : Nat) : Nat := (htL layer + 1) / 2 + htL layer * (htW layer - 1) + 1

theorem calls_leafM_none (h : Hash) (skSeed : BitVec 128) (layer tree leaf : Nat) :
    calls h (leafM skSeed layer tree leaf none) = htLeafCalls layer := by
  unfold leafM
  dsimp only
  set L := htL layer
  set maxStep := htW layer - 1
  have hgo : ∀ rem pair ends saved, pair + rem = (L + 1) / 2 →
      calls h (leafM.goPairs skSeed layer tree leaf none L maxStep pair rem ends saved) =
        rem + (L - 2 * pair) * maxStep := by
    intro rem
    induction rem with
    | zero =>
      intro pair ends saved hsum
      have hge : L ≤ 2 * pair := by omega
      simp [leafM.goPairs, Nat.sub_eq_zero_of_le hge]
    | succ rem ih =>
      intro pair ends saved hsum
      unfold leafM.goPairs
      rw [calls_bind, calls_hQuery, calls_bind, calls_chainWithSave_none]
      dsimp only
      by_cases h1lt : 2 * pair + 1 < L
      · simp only [h1lt, ↓reduceIte]
        rw [calls_bind, calls_chainWithSave_none, ih (pair + 1) _ _ (by omega)]
        have hsub : L - 2 * pair = (L - 2 * (pair + 1)) + 2 := by omega
        rw [hsub]
        ring
      · simp only [h1lt, ↓reduceIte]
        rw [ih (pair + 1) _ _ (by omega)]
        have hsub1 : L - 2 * pair = 1 := by omega
        have hsub2 : L - 2 * (pair + 1) = 0 := by omega
        rw [hsub1, hsub2]
        omega
  rw [calls_bind, hgo ((L + 1) / 2) 0 [] [] (by omega), calls_bind, calls_hQuery, calls_pure]
  simp only [htLeafCalls, L, maxStep, Nat.mul_zero, Nat.sub_zero]

theorem calls_padLeafM (h : Hash) (skSeed : BitVec 128) (layer tree leaf : Nat) :
    calls h (padLeafM skSeed layer tree leaf) = 2 := by
  unfold padLeafM
  rw [calls_bind, calls_hQuery, calls_hQuery]

theorem calls_buildTreeCacheM (h : Hash) (skSeed : BitVec 128) (layer tree : Nat) :
    ∀ height base,
      calls h (buildTreeCacheM skSeed layer tree height base) =
        presentLeaves layer height base * htLeafCalls layer + padLeaves layer height base * 2 +
          (2 ^ height - 1) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold buildTreeCacheM
    split
    · rename_i hb
      rw [calls_bind, calls_pure, Nat.add_zero, calls_leafM_none]
      simp only [padLeaves, presentLeaves, pow_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero]
      rw [show min 1 (htN layer - base) = 1 by omega, Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    · rename_i hb
      rw [calls_bind, calls_padLeafM, calls_pure, Nat.add_zero]
      simp only [padLeaves, presentLeaves, pow_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero]
      rw [show min 1 (htN layer - base) = 0 by omega, Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.one_mul]
  | succ height ih =>
    intro base
    unfold buildTreeCacheM
    rw [calls_bind, ih (2 * base), calls_bind, ih (2 * base + 1), calls_bind, calls_hQuery, calls_pure]
    have hP : presentLeaves layer (height + 1) base =
        presentLeaves layer height (2 * base) + presentLeaves layer height (2 * base + 1) := by
      unfold presentLeaves
      rw [pow_succ, show 2 * base * 2 ^ height = base * (2 ^ height * 2) by ring,
        show (2 * base + 1) * 2 ^ height = base * (2 ^ height * 2) + 2 ^ height by ring]
      generalize 2 ^ height = P
      generalize htN layer = N
      have : N - (base * (P * 2) + P) = N - base * (P * 2) - P := by omega
      rw [this]
      generalize N - base * (P * 2) = X
      omega
    have hPad : padLeaves layer (height + 1) base =
        padLeaves layer height (2 * base) + padLeaves layer height (2 * base + 1) := by
      have h1 : presentLeaves layer height (2 * base) ≤ 2 ^ height := by unfold presentLeaves; omega
      have h2 : presentLeaves layer height (2 * base + 1) ≤ 2 ^ height := by unfold presentLeaves; omega
      unfold padLeaves
      rw [hP, pow_succ]
      omega
    rw [hPad, hP, pow_succ]
    have hpos : 1 ≤ 2 ^ height := Nat.one_le_two_pow
    rw [Nat.add_mul, Nat.add_mul]
    omega

/-- Calls of the parent's top-tree build: `416 · 936` present leaves, `96 · 2` pad leaves, `511` nodes. The
    route's `392,639` is the block count (`KEYGEN_PAD_BLOCKS`): each of the `512` WOTS leaf hashes is one call
    of `6` blocks. -/
def KEYGEN_CALLS : Nat := 390079

theorem calls_buildL3CacheM (h : Hash) (s : BitVec 128) : calls h (buildL3CacheM s) = KEYGEN_CALLS := by
  unfold buildL3CacheM
  rw [calls_buildTreeCacheM]
  simp only [htHeight, htLeafCalls, padLeaves, presentLeaves, htN, htL, htW, KEYGEN_CALLS]
  norm_num

/-- The parent's key generation makes `390,079` calls on every oracle. -/
theorem calls_keygenIdeal (h : Hash) (sk : SecretKey) : calls h (keygenIdeal sk) = KEYGEN_CALLS := by
  unfold keygenIdeal
  rw [calls_bind, calls_eq_length_queryTrace h (treehashM _ _ _ _ _ _ _), ← queryTrace_buildL3CacheM,
    ← calls_eq_length_queryTrace, calls_buildL3CacheM]
  generalize evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = res
  rcases res with ⟨root, a, b⟩
  rfl

theorem onlyQueries_blocks_matchLoop (kl kr s6 s7 xL : Node) :
    ∀ fuel c, OnlyQueries (fun q => q.blocks = 1) (matchLoop kl kr s6 s7 xL fuel c) := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [matchLoop]
  | succ fuel ih =>
    intro c
    rw [matchLoop_succ]
    refine onlyQueries_bind ?_ fun _ => onlyQueries_bind ?_ fun _ => onlyQueries_bind ?_ fun _ => ?_
    · rw [onlyQueries_hQuery]; exact blocks_wireH _ _ _ _ _ _
    · rw [onlyQueries_hQuery]; exact blocks_wireH _ _ _ _ _ _
    · rw [onlyQueries_hQuery]; exact blocks_wireH _ _ _ _ _ _
    · split_ifs
      · exact onlyQueries_pure _ _
      · exact ih _

theorem onlyQueries_blocks_matchSearch (t : MerkleTree) :
    OnlyQueries (fun q => q.blocks = 1) (matchSearch t) := by
  unfold matchSearch
  split
  · exact onlyQueries_pure _ _
  · apply onlyQueries_bind (onlyQueries_blocks_matchLoop _ _ _ _ _ _ _)
    intro r
    rcases r with _ | ⟨a, b, y⟩ <;> exact onlyQueries_pure _ _

/-- Item 7: Tail7's key generation makes the parent's `390,079` calls, `3` per executed trial, and `1` for the
    root hash on success. -/
theorem calls_keygenIdeal7 (h : Hash) (sk : SecretKey) :
    calls h (keygenIdeal7 sk) =
      KEYGEN_CALLS + 3 * trialCount h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr
          (canonSpine h (skSeedOf sk)).s6 (canonSpine h (skSeedOf sk)).s7 (canonSpine h (skSeedOf sk)).xL
          SEARCH_CAP 0 +
        (if (winner h (skSeedOf sk)).isSome then 1 else 0) := by
  have hsp := spineOf_buildL3CacheM h (skSeedOf sk)
  have hms : calls h (matchSearch (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk)))) =
      3 * trialCount h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr
          (canonSpine h (skSeedOf sk)).s6 (canonSpine h (skSeedOf sk)).s7 (canonSpine h (skSeedOf sk)).xL
          SEARCH_CAP 0 := by
    rw [calls_eq_compBlocks_of_blocks_one (onlyQueries_blocks_matchSearch _) h,
      compBlocks_matchSearch_of_some h hsp]
  unfold keygenIdeal7
  rw [calls_bind, calls_buildL3CacheM, calls_bind, hms, evalWithAnswerFn_matchSearch_of_some h hsp]
  unfold winner
  dsimp only
  cases firstMatch h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr
      (canonSpine h (skSeedOf sk)).s6 (canonSpine h (skSeedOf sk)).s7 (canonSpine h (skSeedOf sk)).xL
      SEARCH_CAP 0 with
  | none => simp
  | some k =>
    simp only [Option.map_some, Option.isSome_some, if_true]
    rw [calls_bind, calls_hQuery, calls_pure]
    omega

theorem trialCount_pos (h : Hash) (kl kr s6 s7 xL : Node) (fuel c : Nat) :
    1 ≤ trialCount h kl kr s6 s7 xL (fuel + 1) c := by
  rw [trialCount_succ]
  split_ifs <;> omega

/-- Item 7: Tail7's key generation makes at least the parent's `390,079` calls plus one trial. -/
theorem calls_keygenIdeal7_ge (h : Hash) (sk : SecretKey) : KEYGEN_CALLS + 3 ≤ calls h (keygenIdeal7 sk) := by
  rw [calls_keygenIdeal7]
  have := trialCount_pos h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr
    (canonSpine h (skSeedOf sk)).s6 (canonSpine h (skSeedOf sk)).s7 (canonSpine h (skSeedOf sk)).xL
    (SEARCH_CAP - 1) 0
  rw [show SEARCH_CAP - 1 + 1 = SEARCH_CAP by unfold SEARCH_CAP; rfl] at this
  omega

/-- Item 7: Tail7's key generation makes at least as many calls as the parent's on any oracle. -/
theorem calls_keygenIdeal_le_keygenIdeal7 (h h' : Hash) (sk : SecretKey) :
    calls h' (keygenIdeal sk) + 3 ≤ calls h (keygenIdeal7 sk) := by
  rw [calls_keygenIdeal]
  exact calls_keygenIdeal7_ge h sk

/-- Item 7: the signer's first query is always made. -/
theorem calls_signIdeal7_pos (h : Hash) (sk : SecretKey) (msg : Message) :
    1 ≤ calls h (signIdeal7 (sk, msg)) := by
  have hk : ∃ k, signIdeal7 (sk, msg) = hQuery (wirePrfMsg (skPrfOf sk) msg) >>= k := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hk
  rw [hk, calls_bind, calls_hQuery]
  exact Nat.le_add_right 1 _

/-! ## Axioms -/

#print axioms swapQ_swapQ
#print axioms swapQ_involutive
#print axioms handleHdr_wireH
#print axioms swapQ_wireH_zero
#print axioms swapQ_wireH_self
#print axioms swapQ_wireH_other
#print axioms evalWithAnswerFn_swapHash_of_noHandle
#print axioms calls_swapHash_of_noHandle
#print axioms canonSpine_swapHash
#print axioms trialAt_swapHash
#print axioms evalWithAnswerFn_buildL3CacheM_swapHash
#print axioms topEq_buildL3CacheM_swapHash
#print axioms signTryLoopMemo_congr
#print axioms noHandle_signTryLoopMemo
#print axioms winner_eq_some_iff
#print axioms winner_eq_some_iff'
#print axioms evalWithAnswerFn_fparM
#print axioms evalWithAnswerFn_keygenIdeal7_of_winner
#print axioms evalWithAnswerFn_keygenIdeal7_of_winner_none
#print axioms evalWithAnswerFn_signIdeal7_of_winner
#print axioms evalWithAnswerFn_signIdeal7_of_winner_none
#print axioms calls_buildL3CacheM
#print axioms calls_keygenIdeal7
#print axioms calls_keygenIdeal7_ge
#print axioms calls_signIdeal7_pos

end ShrincsGolfCandidate.Tail7.Security
