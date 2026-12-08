import ShrincsGolfCandidate.F5_2871.SecBlindGame
import ShrincsGolfCandidate.F5_2871.Extraction

/-!
# F5_2871 Public Planting, Verifier Oracle Cost, and Residual Monitor

Provides:
- `fresh_of_distinct_labels`, `planting_law`, `referenceHash_eq_programmed`, `circuitOfDecoder`;
- `verifyOracle` matching `verifyStructF` and proving exact `hashCalls` = `verifyCallsF` on
  accepting signatures (`1 + 445 + 429 + 429 + 481 + 536 = 2,321` hash calls);
- `worldMonitor`, `Tracks`, `FreshReads`, `monitorEager` bridging lazy and eager residual tables.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinalTransfer

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Digits BgsCode Extraction SecCodec

private theorem fixed_readPlan_discard {α : Type} (h : Hash) (plan : SecBlindGame.Plan)
    (cache : SecBlindGame.Cache) (p : OracleComp World α) :
    simulateQ (SecTransfer.fixed h) (SecBlindGame.readPlan plan cache >>= fun _ => p) =
      simulateQ (SecTransfer.fixed h) p := by
  induction plan generalizing cache with
  | nil => simp only [SecBlindGame.readPlan, pure_bind]
  | cons next rest ih =>
    simp only [SecBlindGame.readPlan, bind_assoc, simulateQ_bind, simulateQ_spec_query,
      SecTransfer.fixed, pure_bind]
    simpa only [simulateQ_bind] using ih (cache.cacheQuery (next cache) (h (next cache)))

theorem fresh_of_distinct_labels {ι : Type} (label : Query → ι)
    (steps : List (ι × (SecBlindGame.Cache → Query))) (cache : SecBlindGame.Cache)
    (distinct : (steps.map Prod.fst).Nodup)
    (labels : ∀ e ∈ steps, ∀ c, label (e.2 c) = e.1)
    (uncached : ∀ q, label q ∈ steps.map Prod.fst → cache q = none) :
    SecBlindGame.Fresh (steps.map Prod.snd) cache := by
  induction steps generalizing cache with
  | nil => trivial
  | cons e rest ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct uncached
    change cache (e.2 cache) = none ∧
      ∀ value, SecBlindGame.Fresh (rest.map Prod.snd) (cache.cacheQuery (e.2 cache) value)
    have tag := labels e List.mem_cons_self cache
    refine ⟨uncached _ (by rw [tag]; exact List.mem_cons_self), ?_⟩
    intro value
    refine ih _ distinct.2 (fun u hu => labels u (List.mem_cons_of_mem _ hu)) ?_
    intro q hq
    have ne : q ≠ e.2 cache := by
      intro eq
      rw [eq, tag] at hq
      exact distinct.1 hq
    rw [QueryCache.cacheQuery_of_ne _ _ ne]
    exact uncached q (List.mem_cons_of_mem _ hq)

/-- An adaptively addressed planting plan can draw its rows before the
    experiment runs and supply the resulting cache to the shared oracle. -/
theorem planting_law {α : Type} (plan : SecBlindGame.Plan) (fresh : SecBlindGame.Fresh plan ∅)
    (p : OracleComp World α) :
    𝒮[(simulateQ SecTransfer.shared p).run' ∅] =
      𝒮[SecBlindGame.drawPlan plan ∅ >>= fun cache => (simulateQ SecTransfer.shared p).run' cache] := by
  rw [← SecBlindGame.readPlan_couples plan ∅ fresh (fun _ => p)]
  exact SecTransfer.shared_ext _ _ fun h => congrArg (fun c : ProbComp α => 𝒮[c])
    (fixed_readPlan_discard h plan ∅ p).symm

section PublicPlanting

open SecBlindGame (Frame)

variable {D : Type}

/-- A correct wire decoder makes the fixed monitor's reference hash equal
to the hash obtained by programming the circuit's canonical requests. -/
theorem referenceHash_eq_programmed {S : Type} (E : Finset Query) (C : SecPlanting.Circuit S E)
    (words : SecPlanting.Words S) (base : SecPlanting.Words E)
    (low : BlindCore.Table D) (high : SecBlindGame.HighTable D) (decode : Query → Option (Frame D))
    (outside : ∀ q, q ∉ E → decode q = none)
    (lookup : ∀ q : E, (∃ i, C.request words i = some q) ↔
      ∃ frame, decode q.val = some frame ∧ frame.Matches low)
    (labels : ∀ (q : E) i frame, C.request words i = some q → decode q.val = some frame →
      words i = low frame.site) :
    SecBlindGame.reference decode low high (SecTransfer.extend E ∅ base) =
      SecTransfer.extend E ∅ (C.overlay words base) := by
  classical
  let residual := SecTransfer.extend E ∅ base
  funext q
  by_cases mem : q ∈ E
  · let r : E := ⟨q, mem⟩
    have hr : residual q = base r := by
      simp only [residual, SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem, r]
    have ho : SecTransfer.extend E ∅ (C.overlay words base) q = C.overlay words base r := by
      simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem, r]
    change SecBlindGame.reference decode low high residual q = _
    rw [ho, SecBlindGame.reference]
    cases hd : decode q with
    | none =>
      change residual q = C.overlay words base r
      rw [hr]
      symm
      apply C.overlay_off
      intro i h
      obtain ⟨frame, hf, _⟩ := (lookup r).mp ⟨i, h⟩
      rw [show r.val = q by rfl, hd] at hf
      cases hf
    | some frame =>
      change (if frame.Matches low then low frame.site else residual q) =
        C.overlay words base r
      by_cases hit : frame.Matches low
      · obtain ⟨i, hi⟩ := (lookup r).mpr ⟨frame, hd, hit⟩
        rw [if_pos hit, C.overlay_at hi, labels r i frame hi hd]
      · rw [if_neg hit, hr]
        symm
        apply C.overlay_off
        intro i h
        obtain ⟨f, hf, known⟩ := (lookup r).mp ⟨i, h⟩
        have eq : frame = f := Option.some.inj (hd.symm.trans hf)
        subst f
        exact hit known
  · simp only [SecBlindGame.reference, outside q mem, SecTransfer.extend, QueryCache.empty_apply,
      Option.getD_none, dif_neg mem]

/-- Local conditions for selecting each canonical request from its decoded input frame. -/
structure DecoderLaw (E : Finset Query) (decode : Query → Option (Frame D))
    (rank : D → Nat) (low : SecPlanting.Words D → BlindCore.Table D) : Prop where
  causal : ∀ (g g' : SecPlanting.Words D) (q : E) (frame : Frame D),
    decode q.val = some frame → (∀ d, rank d < rank frame.site → g d = g' d) →
    (frame.Matches (low g) ↔ frame.Matches (low g'))
  unique : ∀ (g : SecPlanting.Words D) (q r : E) (f f' : Frame D),
    decode q.val = some f → decode r.val = some f' → f.site = f'.site →
    f.Matches (low g) → f'.Matches (low g) → q = r

private def Selects (decode : Query → Option (Frame D)) (low : BlindCore.Table D)
    (d : D) (q : Query) : Prop :=
  ∃ frame, decode q = some frame ∧ frame.site = d ∧ frame.Matches low

private noncomputable def chooseRequest {R : Type} (P : R → Prop) : Option R := by
  classical
  exact if h : ∃ q, P q then some (Classical.choose h) else none

private theorem chooseRequest_spec {R : Type} {P : R → Prop} {q : R} :
    chooseRequest P = some q → P q := by
  unfold chooseRequest
  split
  · rename_i h
    intro eq
    exact Option.some.inj eq ▸ Classical.choose_spec h
  · intro eq
    cases eq

private theorem chooseRequest_of_unique {R : Type} {P : R → Prop} {q : R}
    (hit : P q) (uniq : ∀ r, P r → r = q) : chooseRequest P = some q := by
  unfold chooseRequest
  rw [dif_pos ⟨q, hit⟩, uniq _ (Classical.choose_spec ⟨q, hit⟩)]

noncomputable def circuitOfDecoder (E : Finset Query) (decode : Query → Option (Frame D))
    (rank : D → Nat) (low : SecPlanting.Words D → BlindCore.Table D)
    (law : DecoderLaw E decode rank low) : SecPlanting.Circuit D E where
  rank := rank
  request := fun g d => chooseRequest (fun q : E => Selects decode (low g) d q.val)
  causal := by
    intro g g' d eq
    congr 1
    funext q
    apply propext
    constructor
    · rintro ⟨frame, hf, rfl, hm⟩
      exact ⟨frame, hf, rfl, (law.causal g g' q frame hf eq).mp hm⟩
    · rintro ⟨frame, hf, rfl, hm⟩
      exact ⟨frame, hf, rfl, (law.causal g g' q frame hf eq).mpr hm⟩
  unique := by
    intro g g' d e q h₁ h₂
    obtain ⟨f, hf, hd, _⟩ := chooseRequest_spec h₁
    obtain ⟨f', hf', he, _⟩ := chooseRequest_spec h₂
    have eq := Option.some.inj (hf.symm.trans hf')
    exact hd.symm.trans (eq ▸ he)

theorem circuitOfDecoder_lookup (E : Finset Query) (decode : Query → Option (Frame D))
    (rank : D → Nat) (low : SecPlanting.Words D → BlindCore.Table D)
    (law : DecoderLaw E decode rank low) (g : SecPlanting.Words D) (q : E) :
    (∃ i, (circuitOfDecoder E decode rank low law).request g i = some q) ↔
      ∃ frame, decode q.val = some frame ∧ frame.Matches (low g) := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨frame, hf, _, hit⟩ := chooseRequest_spec hd
    exact ⟨frame, hf, hit⟩
  · rintro ⟨frame, hf, hit⟩
    refine ⟨frame.site, chooseRequest_of_unique ⟨frame, hf, rfl, hit⟩ ?_⟩
    rintro r ⟨other, ho, same, matched⟩
    exact law.unique g r q other frame ho hf same matched hit

theorem circuitOfDecoder_output (E : Finset Query) (decode : Query → Option (Frame D))
    (rank : D → Nat) (low : SecPlanting.Words D → BlindCore.Table D)
    (law : DecoderLaw E decode rank low) (g : SecPlanting.Words D) (q : E) (i : D)
    (frame : Frame D) (read : (circuitOfDecoder E decode rank low law).request g i = some q)
    (decoded : decode q.val = some frame) : i = frame.site := by
  obtain ⟨f, hf, he, _⟩ := chooseRequest_spec read
  rw [Option.some.inj (hf.symm.trans decoded)] at he
  exact he.symm

end PublicPlanting

/-! ### `OracleComp HashSpec` model of `verifyStructF` and exact hash-call accounting -/

def queryH (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

theorem eval_queryH (h : Hash) (q : Query) : evalWithAnswerFn h (queryH q) = h q := rfl

theorem hashCalls_pure {α : Type} (h : Hash) (x : α) : hashCalls h (pure x) = 0 := rfl

theorem hashCalls_queryH (h : Hash) (q : Query) : hashCalls h (queryH q) = 1 := rfl

theorem hashCalls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    hashCalls h (p >>= k) = hashCalls h p + hashCalls h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind, hashCalls_pure, evalWithAnswerFn_pure, Nat.zero_add]
  | query_bind q f ih =>
    rw [bind_assoc]
    change 1 + hashCalls h (f (h q) >>= k) =
      1 + hashCalls h (f (h q)) + hashCalls h (k (evalWithAnswerFn h (f (h q))))
    rw [ih (h q)]
    omega

private theorem hashCalls_map {α β : Type} (h : Hash) (p : OracleComp HashSpec α) (f : α → β) :
    hashCalls h (f <$> p) = hashCalls h p := by
  rw [map_eq_pure_bind, hashCalls_bind]
  simp only [hashCalls_pure, Nat.add_zero]

def queryNodeM (q : Query) : OracleComp HashSpec NodeM := loNodeM <$> queryH q
def queryNodeC (q : Query) : OracleComp HashSpec NodeC := loNodeC <$> queryH q
def queryMerkleWords (q : Query) : OracleComp HashSpec Node := merkleWords <$> queryH q

theorem eval_queryNodeM (h : Hash) (q : Query) : evalWithAnswerFn h (queryNodeM q) = loNodeM (h q) := rfl
theorem eval_queryNodeC (h : Hash) (q : Query) : evalWithAnswerFn h (queryNodeC q) = loNodeC (h q) := rfl
theorem eval_queryMerkleWords (h : Hash) (q : Query) :
    evalWithAnswerFn h (queryMerkleWords q) = merkleWords (h q) := rfl

theorem hashCalls_nodeM (h : Hash) (q : Query) : hashCalls h (queryNodeM q) = 1 := by
  rw [queryNodeM, hashCalls_map, hashCalls_queryH]

theorem hashCalls_nodeC (h : Hash) (q : Query) : hashCalls h (queryNodeC q) = 1 := by
  rw [queryNodeC, hashCalls_map, hashCalls_queryH]

theorem hashCalls_merkleWords (h : Hash) (q : Query) : hashCalls h (queryMerkleWords q) = 1 := by
  rw [queryMerkleWords, hashCalls_map, hashCalls_queryH]

def chainOracle (req : Nat → NodeC → Query) (x : NodeC) (s : Nat) :
    Nat → OracleComp HashSpec NodeC
  | 0 => pure x
  | n + 1 => do
    let y ← queryNodeC (req s x)
    chainOracle req y (s + 1) n

theorem eval_chainOracle (h : Hash) (req : Nat → NodeC → Query) (x : NodeC) (s n : Nat) :
    evalWithAnswerFn h (chainOracle req x s n) = chain h req x s n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih =>
    simp only [chainOracle, chain, evalWithAnswerFn_bind, eval_queryNodeC, ih]

theorem hashCalls_chain (h : Hash) (req : Nat → NodeC → Query) (x : NodeC) (s n : Nat) :
    hashCalls h (chainOracle req x s n) = n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih =>
    rw [chainOracle, hashCalls_bind, hashCalls_nodeC, ih, Nat.add_comm]

def gather {α : Type} : (n : Nat) → (Fin n → OracleComp HashSpec α) → OracleComp HashSpec (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
    let x ← f 0
    let xs ← gather n (fun i => f i.succ)
    pure (Fin.cases x xs)

theorem eval_gather {α : Type} (h : Hash) (n : Nat) (f : Fin n → OracleComp HashSpec α) :
    evalWithAnswerFn h (gather n f) = fun j => evalWithAnswerFn h (f j) := by
  induction n with
  | zero => funext j; exact j.elim0
  | succ n ih =>
    simp only [gather, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ih]
    funext j
    cases j using Fin.cases <;> rfl

theorem hashCalls_gather {α : Type} (h : Hash) (n : Nat) (f : Fin n → OracleComp HashSpec α) :
    hashCalls h (gather n f) = ∑ j : Fin n, hashCalls h (f j) := by
  induction n with
  | zero => simp [gather, hashCalls_pure]
  | succ n ih =>
    simp only [gather, hashCalls_bind, hashCalls_pure, Nat.add_zero, Fin.sum_univ_succ, ih]

def xmssOracle (l : Fin 4) (tree : BitVec 64) (lf : Nat) (leaf : NodeM)
    (auth : Fin (htH l) → NodeM) : (k : Nat) → k ≤ htH l → OracleComp HashSpec NodeM
  | 0, _ => pure leaf
  | k + 1, hk => do
    let cur ← xmssOracle l tree lf leaf auth k (by omega)
    let i := lf / 2 ^ k
    let sib := auth ⟨k, by omega⟩
    queryNodeM (mergeRequestM (w0XmssNode l.val (k + 1) (i / 2)) tree (ordered i cur sib))

theorem eval_xmssOracle (h : Hash) (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) (k : Nat) (hk : k ≤ htH l) :
    evalWithAnswerFn h (xmssOracle l tree lf leaf auth k hk) =
      xmssClimbMF h l lf tree auth leaf k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xmssOracle, evalWithAnswerFn_bind, ih, eval_queryNodeM]
    unfold xmssClimbMF
    simp only [mergeRequestM, reqXmssNode, ordered]

theorem hashCalls_xmssOracle (h : Hash) (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) (k : Nat) (hk : k ≤ htH l) :
    hashCalls h (xmssOracle l tree lf leaf auth k hk) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xmssOracle, hashCalls_bind, ih, hashCalls_nodeM]

def xmssRootOracle (l : Fin 4) (tree : BitVec 64) (lf : Nat) (leaf : NodeM)
    (auth : Fin (htH l) → NodeM) : OracleComp HashSpec (BitVec 256) := do
  let h1 := htH l - 1
  let cur ← xmssOracle l tree lf leaf auth h1 (Nat.sub_le ..)
  let idx := lf / 2 ^ h1
  let sib := auth ⟨h1, by have := htH_pos l; omega⟩
  queryH (mergeRequestM (w0XmssNode l.val (htH l) 0) tree (ordered idx cur sib))

theorem eval_xmssRootOracle (h : Hash) (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) :
    evalWithAnswerFn h (xmssRootOracle l tree lf leaf auth) =
      let h1 := htH l - 1
      let cur := xmssClimbMF h l lf tree auth leaf h1 (Nat.sub_le ..)
      let idx := lf / 2 ^ h1
      let sib := auth ⟨h1, by have := htH_pos l; omega⟩
      let p := if idx % 2 = 0 then (cur, sib) else (sib, cur)
      h (reqXmssNode l.val (htH l) 0 tree p.1 p.2) := by
  unfold xmssRootOracle
  rw [evalWithAnswerFn_bind, eval_xmssOracle, eval_queryH]
  dsimp only
  by_cases hp : lf / 2 ^ (htH l - 1) % 2 = 0 <;> simp [ordered, mergeRequestM, reqXmssNode, hp]

theorem hashCalls_xmssRootOracle (h : Hash) (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) :
    hashCalls h (xmssRootOracle l tree lf leaf auth) = htH l := by
  unfold xmssRootOracle
  rw [hashCalls_bind, hashCalls_xmssOracle, hashCalls_queryH]
  have := htH_pos l
  omega

def htLayerOracle (t : Nat) (l : Fin 4) (s : HtLayerSig l) (cur : BitVec 256) :
    OracleComp HashSpec (Option (BitVec 256)) := do
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  if carryTarget l (s.auth (authZero l)) ≠ 0 then pure none
  else
    let d ← queryMerkleWords (reqWotsDigest l.val lf s.ctr.toNat tree cur)
    if !wotsValidC l d.1 d.2 then pure none
    else
      let ends ← gather (htL l) fun c =>
        let st := extractDigitC l d.1 d.2 c
        chainOracle (chainRequest (w0WotsStep l.val lf c.val) tree) (s.wots c) st (htW l - 1 - st)
      let leaf ← queryNodeM (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends)
      some <$> xmssRootOracle l tree lf leaf (splicedAuth l s (payloadC l d.1 d.2))

theorem eval_htLayerOracle (h : Hash) (t : Nat) (l : Fin 4) (s : HtLayerSig l) (cur : BitVec 256) :
    evalWithAnswerFn h (htLayerOracle t l s cur) = verifyHtLayer256F h t l cur s := by
  unfold htLayerOracle verifyHtLayer256F
  dsimp only
  split
  · rfl
  · rw [evalWithAnswerFn_bind, eval_queryMerkleWords]
    split
    · rfl
    · rw [evalWithAnswerFn_bind, eval_gather, evalWithAnswerFn_bind, eval_queryNodeM,
        evalWithAnswerFn_map, eval_xmssRootOracle]
      let lf := htLeafIdx t l
      let tree := htTreeAddr t l
      let d := merkleWords (h (reqWotsDigest l.val lf s.ctr.toNat tree cur))
      have hends :
          (fun c : Fin (htL l) => evalWithAnswerFn h
            (chainOracle (chainRequest (w0WotsStep l.val lf c.val) tree) (s.wots c)
              (extractDigitC l d.1 d.2 c) (htW l - 1 - extractDigitC l d.1 d.2 c))) =
          (fun c : Fin (htL l) => wotsChainF h l lf c.val tree
            (extractDigitC l d.1 d.2 c) (s.wots c) (htW l - 1 - extractDigitC l d.1 d.2 c)) := by
        funext c
        exact (eval_chainOracle ..).trans (wots_chain ..)
      rw [hends]

private def layerCost (l : Fin 4) : Nat :=
  htL l * (htW l - 1) - htTargetSum l + 2 + htH l

theorem hashCalls_htLayerOracle_of_some (h : Hash) (t : Nat) (l : Fin 4)
    (s : HtLayerSig l) (child root : BitVec 256)
    (ok : verifyHtLayer256F h t l child s = some root) :
    hashCalls h (htLayerOracle t l s child) = layerCost l := by
  rw [← eval_htLayerOracle] at ok
  unfold htLayerOracle at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · cases ok
  next hcl =>
    rw [if_neg hcl]
    rw [evalWithAnswerFn_bind, eval_queryMerkleWords] at ok
    rw [hashCalls_bind, hashCalls_merkleWords, eval_queryMerkleWords]
    let d := merkleWords (h (reqWotsDigest l.val (htLeafIdx t l) s.ctr.toNat (htTreeAddr t l) child))
    by_cases ha : wotsValidC l d.1 d.2 = true
    · have no : ¬(!wotsValidC l d.1 d.2) = true := by simp [ha]
      rw [if_neg no]
      rw [hashCalls_bind, hashCalls_gather, hashCalls_bind, hashCalls_nodeM,
        hashCalls_map, hashCalls_xmssRootOracle]
      simp only [hashCalls_chain, layerCost]
      rw [verify_steps_sumC l d.1 d.2 ha]
      have hvc : htVerifyChains l = htL l * (htW l - 1) - htTargetSum l := by fin_cases l <;> decide
      omega
    · have no : (!wotsValidC l d.1 d.2) = true := by simpa using ha
      rw [if_pos no] at ok
      cases ok

/-! ### BGS verifier oracle and exact 445 hash-call count -/

def bgsEdgeOracle4 (tree : BitVec 64) (ri ow lf : Nat) (digs : Fin 4 → Nat)
    (edges : Fin 4 → NodeC) (leaf : NodeC) : Nat → OracleComp HashSpec NodeC
  | 0 => pure leaf
  | k + 1 => do
    let cur ← bgsEdgeOracle4 tree ri ow lf digs edges leaf k
    if hk : k < 4 then
      let d := 3 - k
      let cap := rowCap ri d
      let dig := digs ⟨d, by omega⟩
      let i := lf / 2 ^ k
      let p ← chainOracle (chainRequest (w0BgsEdge ri ow d i) tree) cur 0 cap
      let s ← chainOracle (chainRequest (w0BgsEdge ri ow d (i ^^^ 1)) tree)
        (edges ⟨d, by omega⟩) (cap - dig) dig
      queryNodeC (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree (ordered i p s))
    else pure cur

theorem eval_bgsEdgeOracle4 (h : Hash) (tree : BitVec 64) (ri ow lf : Nat)
    (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (leaf : NodeC) (k : Nat) :
    evalWithAnswerFn h (bgsEdgeOracle4 tree ri ow lf digs edges leaf k) =
      bgsClimb4From h tree ri ow lf digs edges leaf k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsEdgeOracle4, evalWithAnswerFn_bind, ih, bgsClimb4From]
    by_cases hk : k < 4
    · rw [dif_pos hk, dif_pos hk, evalWithAnswerFn_bind, eval_chainOracle,
        evalWithAnswerFn_bind, eval_chainOracle, eval_queryNodeC, edge_chain, edge_chain]
    · rw [dif_neg hk, dif_neg hk, evalWithAnswerFn_pure]

private def edgeCost4 (ri : Nat) (digs : Fin 4 → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if hk : k < 4 then
      edgeCost4 ri digs k + rowCap ri (3 - k) + digs ⟨3 - k, by omega⟩ + 1
    else edgeCost4 ri digs k

theorem hashCalls_bgsEdge4 (h : Hash) (tree : BitVec 64) (ri ow lf : Nat)
    (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (leaf : NodeC) (k : Nat) :
    hashCalls h (bgsEdgeOracle4 tree ri ow lf digs edges leaf k) = edgeCost4 ri digs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsEdgeOracle4, edgeCost4, hashCalls_bind, ih]
    by_cases hk : k < 4
    · rw [dif_pos hk, dif_pos hk, hashCalls_bind, hashCalls_chain, hashCalls_bind,
        hashCalls_chain, hashCalls_nodeC]
      omega
    · rw [dif_neg hk, dif_neg hk, hashCalls_pure, Nat.add_zero]

def bgsRoundOracleGL4 (tree : BitVec 64) (ri ow lf : Nat) (digs : Fin 4 → Nat)
    (edges : Fin 4 → NodeC) (child : NodeC) : OracleComp HashSpec NodeC := do
  let leaf ← queryNodeC (reqBgsLeaf ri ow lf tree zeroNodeC child)
  bgsEdgeOracle4 tree ri ow lf digs edges leaf 4

theorem eval_bgsRoundOracleGL4 (h : Hash) (tree : BitVec 64) (ri ow lf : Nat)
    (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (child : NodeC) :
    evalWithAnswerFn h (bgsRoundOracleGL4 tree ri ow lf digs edges child) =
      bgsClimbGL4C h tree ri ow lf digs edges child := by
  rw [bgsRoundOracleGL4, evalWithAnswerFn_bind, eval_queryNodeC, eval_bgsEdgeOracle4,
    ← bgsClimbGL4C_eq_from]

theorem hashCalls_bgsRoundGL4_0 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (rk : Fin BGS_N0) (edges : Fin 4 → NodeC) (child : NodeC) :
    hashCalls h (bgsRoundOracleGL4 tree 0 ow lf (r0Digit rk) edges child) = 51 := by
  rw [bgsRoundOracleGL4, hashCalls_bind, hashCalls_nodeC, hashCalls_bgsEdge4]
  have hsum : r0Digit rk 0 + r0Digit rk 1 + r0Digit rk 2 + r0Digit rk 3 = 12 := by
    have hs := (r0WordEquiv rk).property.2
    simp only [Fin.sum_univ_four] at hs
    simp only [r0Digit_eq]
    omega
  change 1 + (0 + 9 + r0Digit rk 3 + 1 + 10 + r0Digit rk 2 + 1 +
    9 + r0Digit rk 1 + 1 + 6 + r0Digit rk 0 + 1) = 51
  omega

theorem hashCalls_bgsRoundGL4_mid (h : Hash) (tree : BitVec 64) (ri ow lf : Nat)
    (h0 : ri ≠ 0) (h5 : ri ≠ 5) (h11 : ri ≠ 11)
    (rk : Fin BGS_NGL) (edges : Fin 4 → NodeC) (child : NodeC) :
    hashCalls h (bgsRoundOracleGL4 tree ri ow lf (rglDigit rk) edges child) = 43 := by
  rw [bgsRoundOracleGL4, hashCalls_bind, hashCalls_nodeC, hashCalls_bgsEdge4]
  have hsum : rglDigit rk 0 + rglDigit rk 1 + rglDigit rk 2 + rglDigit rk 3 = 11 := by
    have hs := (rglWordEquiv rk).property.2
    simp only [Fin.sum_univ_four] at hs
    simp only [rglDigit_eq]
    omega
  have hrc : ∀ d, rowCap ri d = capListGL d := fun d => by simp [rowCap, h0, h5, h11]
  simp only [edgeCost4, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
    show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceDIte, hrc]
  change 1 + (0 + 4 + rglDigit rk 3 + 1 + 8 + rglDigit rk 2 + 1 +
    8 + rglDigit rk 1 + 1 + 7 + rglDigit rk 0 + 1) = 43
  omega

def bgsRoundOracleG4 (tree : BitVec 64) (ow lf : Nat) (digs : Fin 5 → Nat)
    (sg : BgsRoundG4Sig) (child : NodeC) : OracleComp HashSpec NodeC := do
  let gDig := digs ⟨4, by decide⟩
  let g ← chainOracle (chainRequest (w0BgsGuard 5 ow lf) tree) sg.guard (capListG 4 - gDig) gDig
  let leaf ← queryNodeC (reqBgsLeaf 5 ow lf tree g child)
  bgsEdgeOracle4 tree 5 ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leaf 4

theorem eval_bgsRoundOracleG4 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 5 → Nat) (sg : BgsRoundG4Sig) (child : NodeC) :
    evalWithAnswerFn h (bgsRoundOracleG4 tree ow lf digs sg child) =
      bgsClimbG4C h tree ow lf digs sg child := by
  rw [bgsRoundOracleG4, evalWithAnswerFn_bind, eval_chainOracle, guard_chain,
    evalWithAnswerFn_bind, eval_queryNodeC, eval_bgsEdgeOracle4, ← bgsClimbG4C_eq_from]

theorem hashCalls_bgsRoundG4 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (rk : Fin BGS_NG) (sg : BgsRoundG4Sig) (child : NodeC) :
    hashCalls h (bgsRoundOracleG4 tree ow lf (rgDigit rk) sg child) = 41 := by
  rw [bgsRoundOracleG4, hashCalls_bind, hashCalls_chain, hashCalls_bind, hashCalls_nodeC,
    hashCalls_bgsEdge4]
  have hsum : rgDigit rk 0 + rgDigit rk 1 + rgDigit rk 2 + rgDigit rk 3 + rgDigit rk 4 = 12 := by
    have hs := (rgWordEquiv rk).property.2
    simp only [Fin.sum_univ_five] at hs
    simp only [rgDigit_eq]
    omega
  change rgDigit rk 4 + (1 + (0 + 6 + rgDigit rk 3 + 1 + 7 + rgDigit rk 2 + 1 +
    6 + rgDigit rk 1 + 1 + 5 + rgDigit rk 0 + 1)) = 41
  omega

def bgsEdgeOracle3 (tree : BitVec 64) (ow lf : Nat) (digs : Fin 3 → Nat)
    (edges : Fin 3 → NodeC) (leaf : NodeC) : Nat → OracleComp HashSpec NodeC
  | 0 => pure leaf
  | k + 1 => do
    let cur ← bgsEdgeOracle3 tree ow lf digs edges leaf k
    if hk : k < 3 then
      let d := 2 - k
      let cap := capListL d
      let dig := digs ⟨d, by omega⟩
      let i := lf / 2 ^ k
      let p ← chainOracle (chainRequest (w0BgsEdge 11 ow d i) tree) cur 0 cap
      let s ← chainOracle (chainRequest (w0BgsEdge 11 ow d (i ^^^ 1)) tree)
        (edges ⟨d, by omega⟩) (cap - dig) dig
      queryNodeC (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree (ordered i p s))
    else pure cur

theorem eval_bgsEdgeOracle3 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 3 → Nat) (edges : Fin 3 → NodeC) (leaf : NodeC) (k : Nat) :
    evalWithAnswerFn h (bgsEdgeOracle3 tree ow lf digs edges leaf k) =
      bgsClimb3From h tree ow lf digs edges leaf k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsEdgeOracle3, evalWithAnswerFn_bind, ih, bgsClimb3From]
    by_cases hk : k < 3
    · rw [dif_pos hk, dif_pos hk, evalWithAnswerFn_bind, eval_chainOracle,
        evalWithAnswerFn_bind, eval_chainOracle, eval_queryNodeC, edge_chain, edge_chain]
    · rw [dif_neg hk, dif_neg hk, evalWithAnswerFn_pure]

private def edgeCost3 (digs : Fin 3 → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if hk : k < 3 then
      edgeCost3 digs k + capListL (2 - k) + digs ⟨2 - k, by omega⟩ + 1
    else edgeCost3 digs k

theorem hashCalls_bgsEdge3 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 3 → Nat) (edges : Fin 3 → NodeC) (leaf : NodeC) (k : Nat) :
    hashCalls h (bgsEdgeOracle3 tree ow lf digs edges leaf k) = edgeCost3 digs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsEdgeOracle3, edgeCost3, hashCalls_bind, ih]
    by_cases hk : k < 3
    · rw [dif_pos hk, dif_pos hk, hashCalls_bind, hashCalls_chain, hashCalls_bind,
        hashCalls_chain, hashCalls_nodeC]
      omega
    · rw [dif_neg hk, dif_neg hk, hashCalls_pure, Nat.add_zero]

def bgsRoundOracleG3 (tree : BitVec 64) (ow lf : Nat) (digs : Fin 4 → Nat)
    (sg : BgsRoundG3Sig) : OracleComp HashSpec NodeC := do
  let gDig := digs ⟨3, by decide⟩
  let g ← chainOracle (chainRequest (w0BgsGuard 11 ow lf) tree) sg.guard (capListL 3 - gDig) gDig
  let leaf ← queryNodeC (reqBgsLeaf 11 ow lf tree g zeroNodeC)
  bgsEdgeOracle3 tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leaf 3

theorem eval_bgsRoundOracleG3 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sg : BgsRoundG3Sig) :
    evalWithAnswerFn h (bgsRoundOracleG3 tree ow lf digs sg) =
      bgsClimbG3C h tree ow lf digs sg := by
  rw [bgsRoundOracleG3, evalWithAnswerFn_bind, eval_chainOracle, guard_chain,
    evalWithAnswerFn_bind, eval_queryNodeC, eval_bgsEdgeOracle3, ← bgsClimbG3C_eq_from]

theorem hashCalls_bgsRoundG3 (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (rk : Fin BGS_NL) (sg : BgsRoundG3Sig) :
    hashCalls h (bgsRoundOracleG3 tree ow lf (rlDigit rk) sg) = 44 := by
  rw [bgsRoundOracleG3, hashCalls_bind, hashCalls_chain, hashCalls_bind, hashCalls_nodeC,
    hashCalls_bgsEdge3]
  have hsum : rlDigit rk 0 + rlDigit rk 1 + rlDigit rk 2 + rlDigit rk 3 = 17 := by
    have hs := (rlWordEquiv rk).property.2
    simp only [Fin.sum_univ_four] at hs
    simp only [rlDigit_eq]
    omega
  change rlDigit rk 3 + (1 + (0 + 11 + rlDigit rk 2 + 1 + 7 + rlDigit rk 1 + 1 +
    5 + rlDigit rk 0 + 1)) = 44
  omega

def bgsTopOracleM (tree : BitVec 64) (u : Nat) (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (leaf0 : NodeC) : Nat → OracleComp HashSpec NodeM
  | 0 => queryNodeM (mergeRequestC (w0BgsTopMerge 5 (u / 2)) tree (ordered u leaf0 uPath0))
  | k + 1 => do
    let cur ← bgsTopOracleM tree u uPath0 uPath leaf0 k
    if hk : k < 3 then
      let idx := u / 2 ^ (k + 1)
      queryNodeM (mergeRequestM (w0BgsTopMerge (3 - k) (idx / 2)) tree
        (ordered idx cur (uPath ⟨k, by omega⟩)))
    else pure cur

theorem eval_bgsTopOracleM (h : Hash) (tree : BitVec 64) (u : Nat) (uPath0 : NodeC)
    (uPath : Fin 4 → NodeM) (leaf0 : NodeC) (k : Nat) :
    evalWithAnswerFn h (bgsTopOracleM tree u uPath0 uPath leaf0 k) =
      bgsTopClimbM h tree u uPath0 uPath leaf0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bgsTopOracleM, evalWithAnswerFn_bind, ih, bgsTopClimbM]
    by_cases hk : k < 3
    · rw [dif_pos hk, dif_pos hk, eval_queryNodeM]
    · rw [dif_neg hk, dif_neg hk, evalWithAnswerFn_pure]

theorem hashCalls_bgsTopOracleM (h : Hash) (tree : BitVec 64) (u : Nat) (uPath0 : NodeC)
    (uPath : Fin 4 → NodeM) (leaf0 : NodeC) (k : Nat) (hk : k ≤ 3) :
    hashCalls h (bgsTopOracleM tree u uPath0 uPath leaf0 k) = k + 1 := by
  induction k with
  | zero => exact hashCalls_nodeM ..
  | succ k ih =>
    rw [bgsTopOracleM, hashCalls_bind, ih (by omega), dif_pos (by omega), hashCalls_nodeM]

def bgsOracle (d : HMsgDecoded) (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) :
    OracleComp HashSpec (BitVec 256) := do
  let tree := bgsTree d
  let c11 ← bgsRoundOracleG3 tree (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val (rlDigit d.rkL) bgsL
  let c10 ← bgsRoundOracleGL4 tree 10 (bgsOwner d ⟨10, by decide⟩).addr (d.edges11 ⟨10, by decide⟩).val (rglDigit (d.rkGL ⟨8, by decide⟩)) (bgsLo ⟨4, by decide⟩) c11
  let c9  ← bgsRoundOracleGL4 tree 9  (bgsOwner d ⟨9, by decide⟩).addr  (d.edges11 ⟨9, by decide⟩).val  (rglDigit (d.rkGL ⟨7, by decide⟩)) (bgsLo ⟨3, by decide⟩) c10
  let c8  ← bgsRoundOracleGL4 tree 8  (bgsOwner d ⟨8, by decide⟩).addr  (d.edges11 ⟨8, by decide⟩).val  (rglDigit (d.rkGL ⟨6, by decide⟩)) (bgsLo ⟨2, by decide⟩) c9
  let c7  ← bgsRoundOracleGL4 tree 7  (bgsOwner d ⟨7, by decide⟩).addr  (d.edges11 ⟨7, by decide⟩).val  (rglDigit (d.rkGL ⟨5, by decide⟩)) (bgsLo ⟨1, by decide⟩) c8
  let c6  ← bgsRoundOracleGL4 tree 6  (bgsOwner d ⟨6, by decide⟩).addr  (d.edges11 ⟨6, by decide⟩).val  (rglDigit (d.rkGL ⟨4, by decide⟩)) (bgsLo ⟨0, by decide⟩) c7
  let c5  ← bgsRoundOracleG4  tree    (bgsOwner d ⟨5, by decide⟩).addr  (d.edges11 ⟨5, by decide⟩).val  (rgDigit d.rkG5)                     bgs5                   c6
  let c4  ← bgsRoundOracleGL4 tree 4  (bgsOwner d ⟨4, by decide⟩).addr  (d.edges11 ⟨4, by decide⟩).val  (rglDigit (d.rkGL ⟨3, by decide⟩)) (bgsHi ⟨3, by decide⟩) c5
  let c3  ← bgsRoundOracleGL4 tree 3  (bgsOwner d ⟨3, by decide⟩).addr  (d.edges11 ⟨3, by decide⟩).val  (rglDigit (d.rkGL ⟨2, by decide⟩)) (bgsHi ⟨2, by decide⟩) c4
  let c2  ← bgsRoundOracleGL4 tree 2  (bgsOwner d ⟨2, by decide⟩).addr  (d.edges11 ⟨2, by decide⟩).val  (rglDigit (d.rkGL ⟨1, by decide⟩)) (bgsHi ⟨1, by decide⟩) c3
  let c1  ← bgsRoundOracleGL4 tree 1  (bgsOwner d ⟨1, by decide⟩).addr  (d.edges11 ⟨1, by decide⟩).val  (rglDigit (d.rkGL ⟨0, by decide⟩)) (bgsHi ⟨0, by decide⟩) c2
  let leaf0 ← bgsRoundOracleGL4 tree 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val (r0Digit d.rk0) bgs0 c1
  let c3top ← bgsTopOracleM tree d.uInit.val uPath0 uPath leaf0 3
  queryH (mergeRequestM (w0BgsTopMerge 0 0) tree (ordered (d.uInit.val / 16) c3top (uPath ⟨3, by decide⟩)))

theorem eval_bgsOracle (h : Hash) (d : HMsgDecoded) (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) :
    evalWithAnswerFn h (bgsOracle d uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL) =
      bgsVerifyF h d uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL := by
  unfold bgsOracle bgsVerifyF
  simp only [evalWithAnswerFn_bind, eval_bgsRoundOracleG3, eval_bgsRoundOracleGL4,
    eval_bgsRoundOracleG4, eval_bgsTopOracleM, eval_queryH]
  rw [bgsVerifyTopClimbF_eq_topClimbM]
  rfl

theorem hashCalls_bgsOracle (h : Hash) (d : HMsgDecoded) (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) :
    hashCalls h (bgsOracle d uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL) = 528 := by
  unfold bgsOracle
  simp only [hashCalls_bind, hashCalls_bgsRoundG3, hashCalls_bgsRoundG4,
    hashCalls_bgsRoundGL4_0, hashCalls_bgsTopOracleM _ _ _ _ _ _ 3 le_rfl, hashCalls_queryH]
  rw [hashCalls_bgsRoundGL4_mid _ _ 10 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 9 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 8 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 7 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 6 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 4 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 3 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 2 _ _ (by decide) (by decide) (by decide),
      hashCalls_bgsRoundGL4_mid _ _ 1 _ _ (by decide) (by decide) (by decide)]

def htOracle (t : Nat) (s : Sig) :
    List (Fin 4) → BitVec 256 → OracleComp HashSpec (Option (BitVec 256))
  | [], cur => pure (some cur)
  | l :: ls, cur => do
    let some r ← htLayerOracle t l (s.ht l) cur | return none
    htOracle t s ls r

def htVerify (h : Hash) (t : Nat) (s : Sig) : List (Fin 4) → BitVec 256 → Option (BitVec 256)
  | [], cur => some cur
  | l :: ls, cur => (verifyHtLayer256F h t l cur (s.ht l)).bind (htVerify h t s ls)

theorem eval_htOracle (h : Hash) (t : Nat) (s : Sig) (layers : List (Fin 4)) (cur : BitVec 256) :
    evalWithAnswerFn h (htOracle t s layers cur) = htVerify h t s layers cur := by
  induction layers generalizing cur with
  | nil => rfl
  | cons l ls ih =>
    rw [htOracle, evalWithAnswerFn_bind, eval_htLayerOracle, htVerify]
    cases verifyHtLayer256F h t l cur (s.ht l) with
    | none => rfl
    | some r => exact ih r

def acceptRoot (pk : PublicKey) (r : Option (BitVec 256)) : Bool :=
  match r with
  | none => false
  | some root => decide (packNode16 (packNodeM (loNodeM root)) = pk)

def verifyOracle (msg : Message) (pk : PublicKey) (s : Sig) : OracleComp HashSpec Bool := do
  if !s.validTail then return false
  let ans ← queryH (reqHMsgFolded s.salt msg)
  if !hmsgAcceptLo ans then return false
  let d := decodeHMsg ans
  let b ← bgsOracle d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
  acceptRoot pk <$> htOracle d.pos.val (gcSpliceSig s (hmsgC16 ans)) [0, 1, 2, 3] b

private theorem htVerify_accept_cons (h : Hash) (t : Nat) (s : Sig) (p : PublicKey)
    (l : Fin 4) (ls : List (Fin 4)) (x : BitVec 256) :
    acceptRoot p (htVerify h t s (l :: ls) x) =
      match verifyHtLayer256F h t l x (s.ht l) with
      | none => false
      | some r => acceptRoot p (htVerify h t s ls r) := by
  rw [htVerify]
  cases verifyHtLayer256F h t l x (s.ht l) <;> rfl

private theorem htVerify_match (h : Hash) (t : Nat) (s : Sig) (p : PublicKey) (b : BitVec 256) :
    acceptRoot p (htVerify h t s [0, 1, 2, 3] b) =
      (match verifyHtLayer256F h t 0 b (s.ht 0) with
      | none => false
      | some r0 =>
        match verifyHtLayer256F h t 1 r0 (s.ht 1) with
        | none => false
        | some r1 =>
          match verifyHtLayer256F h t 2 r1 (s.ht 2) with
          | none => false
          | some r2 =>
            match verifyHtLayerTopF h t r2 (s.ht 3) with
            | none => false
            | some pkNode => decide (packNode16 (packNodeM pkNode) = p)) := by
  simp only [htVerify_accept_cons]
  simp only [htVerify, acceptRoot, verifyHtLayerTopF_eq_map]
  cases h0 : verifyHtLayer256F h t 0 b (s.ht 0) with
  | none => rfl
  | some r0 =>
    dsimp only
    cases h1 : verifyHtLayer256F h t 1 r0 (s.ht 1) with
    | none => rfl
    | some r1 =>
      dsimp only
      cases h2 : verifyHtLayer256F h t 2 r1 (s.ht 2) with
      | none => rfl
      | some r2 =>
        dsimp only
        have h3eq : verifyHtLayer256F h t ⟨3, by decide⟩ r2 (s.ht 3) = verifyHtLayer256F h t 3 r2 (s.ht 3) := rfl
        rw [h3eq]
        cases verifyHtLayer256F h t 3 r2 (s.ht 3) <;> rfl

theorem eval_verifyOracle (h : Hash) (msg : Message) (pk : PublicKey) (s : Sig) :
    evalWithAnswerFn h (verifyOracle msg pk s) = verifyStructF h pk msg s := by
  unfold verifyOracle verifyStructF
  dsimp only
  split
  · rfl
  · rw [evalWithAnswerFn_bind, eval_queryH]
    split
    · rfl
    · rw [evalWithAnswerFn_bind, eval_bgsOracle, evalWithAnswerFn_map, eval_htOracle, htVerify_match]
      rfl

private theorem hashCalls_htOracle_of_some (h : Hash) (t : Nat) (s : Sig)
    (layers : List (Fin 4)) (x root : BitVec 256) (ok : htVerify h t s layers x = some root) :
    hashCalls h (htOracle t s layers x) = (layers.map layerCost).sum := by
  induction layers generalizing x with
  | nil => rfl
  | cons l ls ih =>
    rw [htOracle, hashCalls_bind, eval_htLayerOracle]
    cases hs : verifyHtLayer256F h t l x (s.ht l) with
    | none => rw [htVerify, hs] at ok; cases ok
    | some r =>
      rw [htVerify, hs] at ok
      rw [hashCalls_htLayerOracle_of_some h t l (s.ht l) x r hs]
      exact congrArg (layerCost l + ·) (ih r ok)

theorem hashCalls_verifyOracle_of_accept (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (ok : verifyStructF h (keygenF h sk) msg s = true) :
    hashCalls h (verifyOracle msg (keygenF h sk) s) = verifyCallsF h msg s := by
  obtain ⟨hv, accept, r0, r1, r2, path⟩ := verification_path h sk msg s ok
  let d := decipher h msg s
  let rb := bgsVerifyF h d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
  let t := d.pos.val
  let e := effSig h msg s
  obtain ⟨h0, h1, h2, r3, h3, _⟩ := path
  have h0e : verifyHtLayer256F h t 0 rb (e.ht 0) = some r0 := h0
  have h1e : verifyHtLayer256F h t 1 r0 (e.ht 1) = some r1 := h1
  have h2e : verifyHtLayer256F h t 2 r1 (e.ht 2) = some r2 := h2
  have h3e : verifyHtLayer256F h t 3 r2 (e.ht 3) = some r3 := h3
  have layers : htVerify h t e [0, 1, 2, 3] rb = some r3 := by
    simp only [htVerify, h0e, h1e, h2e, h3e, Option.bind]
  have noTail : ¬(!s.validTail) = true := by simp [hv]
  have noAcc : ¬(!hmsgAcceptLo (h (reqHMsgFolded s.salt msg))) = true := by simp [accept]
  unfold verifyOracle verifyCallsF
  rw [if_neg noTail, if_neg noTail, hashCalls_bind, hashCalls_queryH, eval_queryH]
  dsimp only
  rw [if_neg noAcc, if_neg noAcc, hashCalls_bind, hashCalls_bgsOracle, eval_bgsOracle, hashCalls_map]
  rw [show decodeHMsg (h (reqHMsgFolded s.salt msg)) = d from rfl]
  rw [show gcSpliceSig s (hmsgC16 (h (reqHMsgFolded s.salt msg))) = e from rfl]
  rw [hashCalls_htOracle_of_some h t e _ rb r3 layers]
  have h3' : verifyHtLayerTopF h t r2 (gcSpliceTop (s.ht ⟨3, by decide⟩) (hmsgC16 (h (reqHMsgFolded s.salt msg)))) =
      some (loNodeM r3) := by
    rw [verifyHtLayerTopF_eq_map]; exact congrArg (Option.map loNodeM) h3
  have h0' : verifyHtLayer256F h (↑d.pos) ⟨0, by decide⟩
      (bgsVerifyF h d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL) (s.ht ⟨0, by decide⟩) = some r0 := h0
  have h1' : verifyHtLayer256F h (↑d.pos) ⟨1, by decide⟩ r0 (s.ht ⟨1, by decide⟩) = some r1 := h1
  have h2' : verifyHtLayer256F h (↑d.pos) ⟨2, by decide⟩ r1 (s.ht ⟨2, by decide⟩) = some r2 := h2
  simp only [h0', h1', h2', h3', t]
  decide

/-! ### Residual monitor: bridging lazy and eager residual oracle evaluation -/

section ResidualMonitor

open BlindCore (Blind Table Record)

variable {D : Type} [DecidableEq D]

abbrev ResidualCache := QueryCache HashSpec
abbrev MonitorState (D : Type) := Record D × Bool

def worldMonitor (g : Table D) : QueryImpl (Blind D) (StateT (MonitorState D) (OracleComp World))
  | .inl (.inl w) => fun s => (fun x => (x, s)) <$> World.query w
  | .inl (.inr (.inl d)) => fun s => pure (g d, Function.update s.1 d (some (g d)), s.2)
  | .inl (.inr (.inr t)) => fun s => pure ((), s.1, s.2 || decide (t.Hit s.1 g))
  | .inr (q, target) => fun s =>
    (fun y : BitVec 256 => (y, s.1, s.2 || decide ((BlindCore.resolveTarget g target).Matches y))) <$>
      World.query (.inr q)

omit [DecidableEq D] in
def Tracks {α : Type} (p : OracleComp (Blind D) α) (post : α → ResidualCache → Prop) :
    ResidualCache → Prop :=
  OracleComp.construct post (fun q _ k c =>
    match q with
    | .inl (.inl (.inr r)) => c r = none ∧ ∀ y, k y (c.cacheQuery r y)
    | .inr (r, _) => c r = none ∧ ∀ y, k y (c.cacheQuery r y)
    | .inl (.inl (.inl _)) => ∀ x, k x c
    | .inl (.inr _) => ∀ x, k x c) p

omit [DecidableEq D] in
abbrev FreshReads {α : Type} (p : OracleComp (Blind D) α) : ResidualCache → Prop :=
  Tracks p (fun _ _ => True)

private theorem monitorFixed {α : Type} (g : Table D) (residual : Hash) (p : OracleComp (Blind D) α)
    (s : MonitorState D) :
    simulateQ (SecTransfer.fixed residual) ((simulateQ (worldMonitor g) p).run s) =
      (simulateQ (BlindCore.fixedMonitor g residual) p).run s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, simulateQ_bind]
    rcases q with (w | access) | test
    · cases w with
      | inl n =>
        simp only [worldMonitor, StateT.run, simulateQ_map, simulateQ_spec_query, SecTransfer.fixed,
          BlindCore.fixedMonitor, BlindCore.records, BlindCore.observe, bind_map_left]
        apply bind_congr; intro x; exact ih x s
      | inr r =>
        simp only [worldMonitor, StateT.run, simulateQ_map, simulateQ_spec_query, SecTransfer.fixed,
          BlindCore.fixedMonitor, map_pure, pure_bind]
        exact ih _ _
    · cases access with
      | inl d =>
        simp only [worldMonitor, StateT.run, simulateQ_pure, BlindCore.fixedMonitor, BlindCore.records, pure_bind]
        exact ih _ _
      | inr probe =>
        simp only [worldMonitor, StateT.run, simulateQ_pure, BlindCore.fixedMonitor, BlindCore.records, pure_bind]
        exact ih _ _
    · obtain ⟨r, target⟩ := test
      simp only [worldMonitor, StateT.run, simulateQ_map, simulateQ_spec_query, SecTransfer.fixed,
        BlindCore.fixedMonitor, map_pure, pure_bind]
      exact ih _ _

private theorem shared_bind {α β : Type} (p : OracleComp World α) (k : α → OracleComp World β)
    (c : ResidualCache) :
    (simulateQ SecTransfer.shared (p >>= k)).run' c =
      (simulateQ SecTransfer.shared p).run c >>= fun x =>
        (simulateQ SecTransfer.shared (k x.1)).run' x.2 := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]

private theorem shared_map {α : Type} {q : World.Domain} (f : World.Range q → α) (c : ResidualCache) :
    (simulateQ SecTransfer.shared (f <$> World.query q : OracleComp World α)).run c =
      (fun x => (f x.1, x.2)) <$> (SecTransfer.shared q).run c := by
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]

private theorem monitorShared {α : Type} (g : Table D) (p : OracleComp (Blind D) α) (s : MonitorState D)
    (c : ResidualCache) (fresh : FreshReads p c) :
    (simulateQ SecTransfer.shared ((simulateQ (worldMonitor g) p).run s)).run' c =
      (simulateQ (BlindCore.monitor g) p).run s := by
  induction p using OracleComp.inductionOn generalizing s c with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, StateT.run'_eq, map_pure]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, shared_bind]
    simp only [FreshReads, Tracks, construct_query_bind] at fresh
    rcases q with (w | access) | test
    · cases w with
      | inl n =>
        simp only [worldMonitor, StateT.run, BlindCore.monitor, BlindCore.records,
          BlindCore.observe, bind_map_left]
        change (((fun x => (x, c)) <$> query (spec := unifSpec) n) >>= fun x =>
          (simulateQ SecTransfer.shared ((simulateQ (worldMonitor g) (k x.1)).run s)).run' x.2) = _
        rw [bind_map_left]
        exact bind_congr (fun x => ih x s c (fresh x))
      | inr r =>
        have step : (simulateQ SecTransfer.shared ((worldMonitor g (.inl (.inl (.inr r)))).run s)).run c =
            (fun x : BitVec 256 × ResidualCache => ((x.1, s), x.2)) <$> (HashSpec.randomOracle r).run c :=
          shared_map (q := .inr r) (fun x => (x, s)) c
        rw [step, bind_map_left, randomOracle.run_eq, fresh.1]
        simp only [BlindCore.monitor, BlindCore.records, BlindCore.observe, StateT.run,
          bind_map_left, bind_assoc, pure_bind]
        exact bind_congr (fun x => ih x s _ (fresh.2 x))
    · cases access with
      | inl d =>
        simp only [worldMonitor, StateT.run, simulateQ_pure, pure_bind,
          BlindCore.monitor, BlindCore.records]
        exact ih (g d) _ c (fresh (g d))
      | inr probe =>
        simp only [worldMonitor, StateT.run, simulateQ_pure, pure_bind,
          BlindCore.monitor, BlindCore.records]
        exact ih () _ c (fresh ())
    · obtain ⟨r, target⟩ := test
      let next (x : BitVec 256) : MonitorState D := (s.1, s.2 || decide ((BlindCore.resolveTarget g target).Matches x))
      have step : (simulateQ SecTransfer.shared ((worldMonitor g (.inr (r, target))).run s)).run c =
          (fun x : BitVec 256 × ResidualCache => ((x.1, next x.1), x.2)) <$> (HashSpec.randomOracle r).run c :=
        shared_map (q := .inr r) (fun x => (x, next x)) c
      rw [step, bind_map_left, randomOracle.run_eq, fresh.1]
      simp only [BlindCore.monitor, StateT.run, bind_map_left, bind_assoc, pure_bind]
      exact bind_congr (fun x => ih x (next x) _ (fresh.2 x))

theorem monitorEager {α : Type} (g : Table D) (p : OracleComp (Blind D) α) (s : MonitorState D)
    (fresh : FreshReads p ∅)
    (queries : Finset Query) (covers : SecTransfer.footprint ((simulateQ (worldMonitor g) p).run s) ⊆ queries) :
    𝒮[(simulateQ (BlindCore.monitor g) p).run s] =
      𝒮[($ᵗ (queries → BitVec 256)) >>= fun draws =>
        (simulateQ (BlindCore.fixedMonitor g (SecTransfer.extend queries ∅ draws)) p).run s] := by
  rw [← monitorShared g p s ∅ fresh, SecTransfer.shared_eager _ queries covers ∅]
  exact evalSPMF_bind_congr' _ fun draws => congrArg (fun m => 𝒮[m]) (monitorFixed g _ p s)

end ResidualMonitor

end ShrincsGolfCandidate.F5_2871.SecFinalTransfer
