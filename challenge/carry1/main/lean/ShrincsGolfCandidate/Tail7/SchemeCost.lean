import ShrincsGolfCandidate.Tail7.SchemeSign

/-!
# Tail7 on the carry scheme: evaluation lemmas, part 3 (the verifier's top layer, block counts)

Part 3 of `SchemeLemmas.lean`; the overview is there.

Derived from the earlier tail versions of this project (`tail8/…/Tail7/SchemeLemmas.lean`, Apache License 2.0),
re-based on the carry scheme's top table (`topTableM`) instead of a tree cache.

- Bits: `getLsbD_copy7`, `f7_copy7`, `copy7_eq_self`, `f7_merkleNodeOf`; byte maps: `dropByte_padByte`,
  `padByte_injective`, `padByte_dropByte_iff`, `bytes_padByte`, `bytes_dropByte`.
- The table: `spineOf_setSpine`, `canonSpine` and `spineOf_topTable` (the carry table's spine is the canonical one),
  `canonTop_succ`, `trialAt_zero_canon` (trial `0` recomputes the table's three entries).
- The search under a fixed answer function: `evalWithAnswerFn_matchLoop` through `firstMatch`, with
  `firstMatch_eq_some_iff` / `firstMatch_eq_none_iff`; `winner h s` (the counter at which the search on the carry
  table stops), `winner_eq_some_iff`, `winner_eq_none_iff`; `searchedTable h s k` (the carry table with the three
  values of trial `k` written in), `evalWithAnswerFn_matchSearch_topTable`.
- Programs in terms of the carry scheme: `evalWithAnswerFn_keygenIdeal7` (root hash of `xL` and trial `k`'s right
  root child), `evalWithAnswerFn_signIdeal` (the carry signer is `PRF; topTableM; signWithTable`),
  `evalWithAnswerFn_signIdeal7` (the carry signer's continuation on `searchedTable h s k`, last byte dropped). The
  comparison with the carry programs under the swapped oracle is in `SchemeStatic.lean`.
- The verifier's top layer: `authClimbM_append`, `evalWithAnswerFn_topTail7` / `queryTrace_topTail7` (the carry
  climb on `topSpliceAuth auth (copy7 mid node)`).
- Costs: `compBlocks_topTableM` (`394,506`), `compBlocks_matchLoop` (`3` per executed trial, trial `0` included),
  `compBlocks_keygenIdeal7` (`394,506 + 3 · trials + [success]`; on a win at `k`: `KEYGEN_PAD_BLOCKS + 3 (k + 1)`),
  `compBlocks_verifyIdeal7_le` (`≤ 2,352`), `verify_blocks_le7` (`5024 · 2352 ≤ 4121 · 2873`).
-/

namespace ShrincsGolfCandidate.Tail7

/- A runaway evaluation must fail as a timeout, not exhaust the build host. -/
set_option maxHeartbeats 100000

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Carry1 (TopCarry topRecomp)

/- Kernel discipline: a failed match of two tree builds or two frames must never unfold them (`rw`, `generalize`
and `exact` compare candidate subterms by definitional equality). -/
attribute [local irreducible] wireH canonTop topTableM topTblM treehashM signTryLoopMemo signTryLoop

/-! ### The verifier's top layer -/

theorem authClimbM_append (layer tree : Nat) :
    ∀ (xs ys : List Node) (lvl idx : Nat) (cur : BitVec 256),
      authClimbM layer tree lvl idx (xs ++ ys) cur =
        (authClimbM layer tree lvl idx xs cur >>= fun c =>
          authClimbM layer tree (lvl + xs.length) (idx / 2 ^ xs.length) ys c) := by
  intro xs
  induction xs with
  | nil => intro ys lvl idx cur; simp [authClimbM]
  | cons sib rest ih =>
    intro ys lvl idx cur
    simp only [List.cons_append, authClimbM, bind_assoc, List.length_cons]
    congr 1
    funext ans
    rw [ih ys (lvl + 1) (idx / 2) ans, Nat.div_div_eq_div_mul,
      show lvl + 1 + rest.length = lvl + (rest.length + 1) by omega,
      show 2 * 2 ^ rest.length = 2 ^ (rest.length + 1) by rw [pow_succ]; ring]

/-- `topTail7` against the carry climb: the first eight levels, then one carry climb step on the spliced node. -/
theorem topTail7_eq (l tree leaf : Nat) (auth : List Node) (node : Node) (leafAns : BitVec 256) :
    topTail7 l tree leaf auth node leafAns =
      (authClimbM l tree 0 leaf (auth.take GC_LEVEL) leafAns >>= fun mid =>
        authClimbM l tree GC_LEVEL (leaf / 2 ^ GC_LEVEL) [copy7 (merkleNodeOf mid) node] mid) := rfl

/-- The on-path root child the verifier computes before the copy. -/
def topMid (h : Hash) (l tree leaf : Nat) (auth : List Node) (leafAns : BitVec 256) : BitVec 256 :=
  evalWithAnswerFn h (authClimbM l tree 0 leaf (auth.take GC_LEVEL) leafAns)

/-- Under `h`, the Tail7 top climb returns what the carry climb returns on the spliced list whose node carries the
    agreed field of the on-path root child. -/
theorem evalWithAnswerFn_topTail7 (h : Hash) (l tree leaf : Nat) (auth : List Node) (node : Node)
    (leafAns : BitVec 256) (hlen : GC_LEVEL ≤ auth.length) :
    evalWithAnswerFn h (topTail7 l tree leaf auth node leafAns) =
      evalWithAnswerFn h (authClimbM l tree 0 leaf
        (topSpliceAuth auth (copy7 (merkleNodeOf (topMid h l tree leaf auth leafAns)) node)) leafAns) := by
  have htake : (auth.take GC_LEVEL).length = GC_LEVEL := by
    rw [List.length_take]; exact Nat.min_eq_left hlen
  unfold topSpliceAuth topMid
  rw [topTail7_eq, authClimbM_append, evalWithAnswerFn_bind, evalWithAnswerFn_bind, htake, Nat.zero_add]

/-- Under `h`, the Tail7 top climb issues exactly the queries of the carry climb on that list, in the same order. -/
theorem queryTrace_topTail7 (h : Hash) (l tree leaf : Nat) (auth : List Node) (node : Node)
    (leafAns : BitVec 256) (hlen : GC_LEVEL ≤ auth.length) :
    queryTrace h (topTail7 l tree leaf auth node leafAns) =
      queryTrace h (authClimbM l tree 0 leaf
        (topSpliceAuth auth (copy7 (merkleNodeOf (topMid h l tree leaf auth leafAns)) node)) leafAns) := by
  have htake : (auth.take GC_LEVEL).length = GC_LEVEL := by
    rw [List.length_take]; exact Nat.min_eq_left hlen
  unfold topSpliceAuth topMid
  rw [topTail7_eq, authClimbM_append, queryTrace_bind, queryTrace_bind, htake, Nat.zero_add]

theorem compBlocks_topTail7 (h : Hash) (l tree leaf : Nat) (auth : List Node) (node : Node)
    (leafAns : BitVec 256) :
    compBlocks h (topTail7 l tree leaf auth node leafAns) = (auth.take GC_LEVEL).length + 1 := by
  rw [topTail7_eq, compBlocks_bind, compBlocks_authClimbM, compBlocks_authClimbM, List.length_singleton]

/-- The top layer's tail of `verifyHtLoop7`: the range-checked recomposition, then the climb with the copy. -/
theorem compBlocks_topTail7_le (h : Hash) (o : Option Node) (l tree leaf : Nat) (auth : List Node)
    (leafAns : BitVec 256) :
    compBlocks h (match o with
      | none => (pure none : OracleComp HashSpec (Option (BitVec 256)))
      | some node => do
          let top ← topTail7 l tree leaf auth node leafAns
          pure (some top)) ≤ (auth.take GC_LEVEL).length + 1 := by
  cases o with
  | none => simp
  | some node =>
    show compBlocks h (topTail7 l tree leaf auth node leafAns >>= fun top => pure (some top)) ≤ _
    rw [compBlocks_bind, compBlocks_topTail7, compBlocks_pure]

/-! ### Verifier blocks: the carry verifier's bound -/

theorem compBlocks_verifyHtLoop7_le (h : Hash) (p : ParsedSig) (cin : TopCarry) :
    ∀ rem remPos cur ds, rem ≤ D_LAYERS →
      compBlocks h (verifyHtLoop7 p cin rem remPos cur ds) ≤ htVerBound rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [verifyHtLoop7, htVerBound]
  | succ rem ih =>
    intro remPos cur ds hrem
    have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by unfold D_LAYERS at hrem; omega
    simp only [verifyHtLoop7]
    rw [compBlocks_bind]
    have hres := compBlocks_probeHWots_le h (D_LAYERS - (rem + 1))
      (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)))
      (p.ctrsHt ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS; omega⟩) cur
    split
    · simp only [compBlocks_pure]
      have : 1 ≤ htVerBound (rem + 1) := by rcases hcases with rfl | rfl | rfl | rfl <;> decide
      omega
    · rename_i vHt d hw
      obtain ⟨_, hw'⟩ := evalWithAnswerFn_probeHWots_some hw
      rw [compBlocks_bind, compBlocks_verifyLeafM,
        length_reconstructWotsChains _ _ _ (length_htOthersOf p _),
        htVf_sum (ShrincsGolfCandidate.Carry1.decodePairC_valid hw')]
      split
      · rename_i hm
        rw [compBlocks_bind, compBlocks_authClimbM, List.length_take, length_htAuthOf]
        have key : ∀ x, x ≤ htVerBound rem →
            1 + (htV (D_LAYERS - (rem + 1)) + htWotsLeafBlocks (D_LAYERS - (rem + 1)) +
              (min (htHeight (D_LAYERS - (rem + 1)) - 1) (htHeight (D_LAYERS - (rem + 1))) + x)) ≤
              htVerBound (rem + 1) := by
          intro x hx
          rcases hcases with rfl | rfl | rfl | rfl <;>
            simp_all [htMerged, D_LAYERS, htV, htWotsLeafBlocks, htHeight, htVerBound] <;> omega
        exact le_trans (Nat.add_le_add_right hres _) (key _ (ih _ _ _ (by omega)))
      · rename_i hm
        have htail := compBlocks_topTail7_le h
          (topRecomp ⟨cin.gate, cin.raw, ds ++ [d], cin.sq⟩) (D_LAYERS - (rem + 1))
          (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)))
          (htAuthOf p (D_LAYERS - (rem + 1)))
          (evalWithAnswerFn h (verifyLeafM (D_LAYERS - (rem + 1)) (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
            (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1))) (htVf vHt)
            (reconstructWotsChains (D_LAYERS - (rem + 1)) vHt (htStep1Of p (D_LAYERS - (rem + 1)))
              (htOthersOf p (D_LAYERS - (rem + 1))))))
        rw [List.length_take, length_htAuthOf] at htail
        have key2 : ∀ x, x ≤ min GC_LEVEL (htHeight (D_LAYERS - (rem + 1))) + 1 →
            1 + (htV (D_LAYERS - (rem + 1)) + htWotsLeafBlocks (D_LAYERS - (rem + 1)) + x) ≤
              htVerBound (rem + 1) := by
          intro x hx
          rcases hcases with rfl | rfl | rfl | rfl <;>
            simp_all [htMerged, D_LAYERS, htV, htWotsLeafBlocks, htHeight, htVerBound, GC_LEVEL] <;> omega
        exact le_trans (Nat.add_le_add_right hres _) (key2 _ htail)

/-- Verification stays within the carry scheme's `2,352` blocks. -/
theorem compBlocks_verifyIdeal7_le (h : Hash) (input : Message × PublicKey × Bytes S7_BYTES) :
    compBlocks h (verifyIdeal7 input) ≤ VERIFY_MAX_BLOCKS := by
  rcases input with ⟨msg, pk, sig⟩
  unfold verifyIdeal7
  dsimp only
  cases hdec : decodeSigW (padByte sig) with
  | none => dsimp only; simp
  | some ws =>
    dsimp only
    unfold verifyCore7
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHMsg, evalWithAnswerFn_hQuery]
    cases hd : decodeHMsgLo (h (wireHMsg ws.p.r msg)) with
    | none => simp [VERIFY_MAX_BLOCKS]
    | some gd =>
      dsimp only
      rw [compBlocks_bind, compBlocks_bgsVerifyFtsM, compBlocks_bind]
      have hht4 := compBlocks_verifyHtLoop7_le h ws.p (carryOfW (h (wireHMsg ws.p.r msg)) ws) D_LAYERS
        gd.pos.toNat (evalWithAnswerFn h (bgsVerifyFtsM gd (bgsNodesOf ws.p))) [] le_rfl
      generalize evalWithAnswerFn h (verifyHtLoop7 ws.p (carryOfW (h (wireHMsg ws.p.r msg)) ws) D_LAYERS
        gd.pos.toNat (evalWithAnswerFn h (bgsVerifyFtsM gd (bgsNodesOf ws.p))) []) = res
      simp only [D_LAYERS, BGS_VERIFY_BLOCKS, VERIFY_MAX_BLOCKS, htVerBound] at hht4 ⊢
      rcases res with _ | tr
      · simp only [compBlocks_pure]; omega
      · dsimp only
        split_ifs <;> simp only [compBlocks_pure] <;> omega

/-- The verifier's block ceiling at `S = 2,873`: `5024 · 2352 ≤ 4121 · 2873`. -/
theorem verify_blocks_le7 :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_BLOCKS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * S7_BYTES := by decide

/-! ### Key generation blocks -/

/-- The table build costs the treehash of its two halves. -/
theorem compBlocks_topTblM (h : Hash) (s : BitVec 128) :
    ∀ H base, compBlocks h (topTblM s H base) =
      presentLeaves 3 H base * htLeafBlocks 3 + padLeaves 3 H base * htPadBlocks 3 + (2 ^ H - 1) := by
  intro H
  induction H with
  | zero =>
    intro base
    unfold topTblM
    split
    · rename_i hb
      rw [compBlocks_bind, compBlocks_pure, Nat.add_zero, compBlocks_leafM h s 3 0 base none trivial]
      simp only [padLeaves, presentLeaves, pow_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero]
      rw [show min 1 (htN 3 - base) = 1 by omega, Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    · rename_i hb
      rw [compBlocks_bind, compBlocks_padLeafM, compBlocks_pure, Nat.add_zero]
      simp only [padLeaves, presentLeaves, pow_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero]
      rw [show min 1 (htN 3 - base) = 0 by omega, Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.one_mul]
  | succ H ih =>
    intro base
    unfold topTblM
    rw [compBlocks_bind, ih (2 * base), compBlocks_bind, ih (2 * base + 1),
      compBlocks_bind, compBlocks_hQuery, blocks_wireH, compBlocks_pure]
    have hP : presentLeaves 3 (H + 1) base =
        presentLeaves 3 H (2 * base) + presentLeaves 3 H (2 * base + 1) := by
      unfold presentLeaves
      rw [pow_succ, show 2 * base * 2 ^ H = base * (2 ^ H * 2) by ring,
        show (2 * base + 1) * 2 ^ H = base * (2 ^ H * 2) + 2 ^ H by ring]
      generalize 2 ^ H = P
      generalize htN 3 = N
      have : N - (base * (P * 2) + P) = N - base * (P * 2) - P := by omega
      rw [this]
      generalize N - base * (P * 2) = X
      omega
    have hPad : padLeaves 3 (H + 1) base =
        padLeaves 3 H (2 * base) + padLeaves 3 H (2 * base + 1) := by
      have h1 : presentLeaves 3 H (2 * base) ≤ 2 ^ H := by unfold presentLeaves; omega
      have h2 : presentLeaves 3 H (2 * base + 1) ≤ 2 ^ H := by unfold presentLeaves; omega
      unfold padLeaves
      rw [hP, pow_succ]
      omega
    rw [hPad, hP, pow_succ]
    have hpos : 1 ≤ 2 ^ H := Nat.one_le_two_pow
    rw [Nat.add_mul, Nat.add_mul]
    omega

/-- The carry signer's table build: `394,506` blocks (the carry key generation less its root hash). -/
theorem compBlocks_topTableM (h : Hash) (s : BitVec 128) :
    compBlocks h (topTableM s) = KEYGEN_PAD_BLOCKS - 1 := by
  unfold topTableM
  rw [compBlocks_bind, compBlocks_topTblM, compBlocks_bind, compBlocks_topTblM, compBlocks_pure]
  simp only [htHeight, htLeafBlocks, KEYGEN_PAD_BLOCKS, padLeaves, presentLeaves, htN, htPadBlocks,
    htWotsLeafBlocks]
  norm_num

/-- Key generation: the table build, `3` blocks per executed trial, and `1` for the root hash on success. -/
theorem compBlocks_keygenIdeal7 (h : Hash) (sk : SecretKey) :
    compBlocks h (keygenIdeal7 sk) =
      KEYGEN_PAD_BLOCKS - 1 + 3 * trialCount h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr
        (canonSpine h (skSeedOf sk)).s6 (canonSpine h (skSeedOf sk)).s7 (canonSpine h (skSeedOf sk)).xL SEARCH_CAP 0 +
        (if (winner h (skSeedOf sk)).isSome then 1 else 0) := by
  unfold keygenIdeal7
  rw [compBlocks_bind, compBlocks_topTableM, compBlocks_bind, compBlocks_matchSearch, spineOf_topTable,
    evalWithAnswerFn_matchSearch_topTable]
  cases winner h (skSeedOf sk) with
  | none => simp
  | some k =>
    simp only [Option.map_some, compBlocks_bind, compBlocks_hQuery, blocks_wireH, compBlocks_pure,
      Option.isSome_some, if_true]
    omega

/-- A win at counter `k`: `KEYGEN_PAD_BLOCKS + 3 (k + 1)` blocks (`k + 1` trials of `3`, the table build, the root). -/
theorem compBlocks_keygenIdeal7_of_winner {h : Hash} {sk : SecretKey} {k : Nat}
    (hw : winner h (skSeedOf sk) = some k) :
    compBlocks h (keygenIdeal7 sk) = KEYGEN_PAD_BLOCKS + 3 * (k + 1) := by
  rw [compBlocks_keygenIdeal7, trialCount_of_some _ _ _ _ _ _ SEARCH_CAP 0 k hw, hw]
  simp only [Option.isSome_some, if_true, KEYGEN_PAD_BLOCKS]
  omega

/-- At the cap: `KEYGEN_PAD_BLOCKS - 1 + 3 · 12,288` blocks. -/
theorem compBlocks_keygenIdeal7_of_winner_none {h : Hash} {sk : SecretKey}
    (hw : winner h (skSeedOf sk) = none) :
    compBlocks h (keygenIdeal7 sk) = KEYGEN_PAD_BLOCKS - 1 + 3 * SEARCH_CAP := by
  rw [compBlocks_keygenIdeal7, trialCount_of_none _ _ _ _ _ _ SEARCH_CAP 0 hw, hw]
  simp

/-- Worst case `KEYGEN_PAD_BLOCKS + 3 · 12,288 = 431,371` blocks (a win at the last counter). -/
theorem compBlocks_keygenIdeal7_le (h : Hash) (sk : SecretKey) :
    compBlocks h (keygenIdeal7 sk) ≤ KEYGEN_PAD_BLOCKS + 3 * SEARCH_CAP := by
  cases hw : winner h (skSeedOf sk) with
  | none => rw [compBlocks_keygenIdeal7_of_winner_none hw]; omega
  | some k =>
    rw [compBlocks_keygenIdeal7_of_winner hw]
    have := winner_lt_cap hw
    omega


end ShrincsGolfCandidate.Tail7
