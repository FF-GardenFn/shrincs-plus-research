import ShrincsGolfCandidate.F5_2871.SecBlindGame
import ShrincsGolfCandidate.F5_2871.CarryFacts
import ShrincsGolfCandidate.F5_2871.BgsCover

/-!
# F5_2871 Forgery Extraction and Exposure Audit

Proves deterministic extraction of every field of an accepting `F5_2871` signature (`uPath0`,
`uPath`, all 12 BGS rounds, and all 4 WOTS+C carry hypertree layers) whenever no collision
occurs on the verifier's hash checks (`Clear`), plus `bgs_covered_of_exposures` connecting
query-level guard/edge exposures to `BgsCover.bgsCoveredList`.
-/

namespace ShrincsGolfCandidate.F5_2871.Extraction

open ShrincsGolf
open Requests Spec Digits BgsCode SecCodec SecBlindGame OccOwner OccFirewall BgsCover

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-! ### Output-form agreement and collision-free check lists -/

/-- Two 256-bit answers agree in the form the verifier consumes at `q`. -/
def Agree (q : Query) (a b : BitVec 256) : Prop :=
  (outputForm q).label a = (outputForm q).label b

/-- No pair in `checks` collides at the output form consumed by the verifier. -/
def Clear (h : Hash) (checks : List (Query × Query)) : Prop :=
  ∀ p ∈ checks, Agree p.1 (h p.1) (h p.2) → p.1 = p.2

theorem Clear.mono {h : Hash} {a b : List (Query × Query)} (clear : Clear h b)
    (sub : a ⊆ b) : Clear h a :=
  fun p hp => clear p (sub hp)

theorem Clear.append {h : Hash} {a b : List (Query × Query)} (clear : Clear h (a ++ b)) :
    Clear h a ∧ Clear h b :=
  ⟨clear.mono (fun _ hp => List.mem_append_left b hp),
   clear.mono (fun _ hp => List.mem_append_right a hp)⟩

theorem Clear.cons {h : Hash} {p : Query × Query} {ps : List (Query × Query)}
    (clear : Clear h (p :: ps)) :
    (Agree p.1 (h p.1) (h p.2) → p.1 = p.2) ∧ Clear h ps :=
  ⟨clear p (List.mem_cons_self ..), clear.mono (fun _ hq => List.mem_cons_of_mem p hq)⟩

theorem agree_of_eq (q : Query) {a b : BitVec 256} (e : a = b) : Agree q a b := by
  subst e; rfl

theorem agree_chain {q : Query} (form : outputForm q = .chain) {a b : BitVec 256}
    (eq : loNodeC a = loNodeC b) : Agree q a b := by
  unfold Agree
  rw [form]
  exact congrArg BlindCore.Label.chain eq

theorem agree_merkle {q : Query} (form : outputForm q = .merkle) {a b : BitVec 256}
    (eq : loNodeM a = loNodeM b) : Agree q a b := by
  unfold Agree
  rw [form]
  exact congrArg BlindCore.Label.merkle eq

/-! ### Request constructors and output-form classification -/

def mergeRequestM (header : BitVec 64) (tree : BitVec 64) (p : NodeM × NodeM) : Query :=
  qBlock1 header tree (packNodeM p.1).1 (packNodeM p.1).2 (packNodeM p.2).1 (packNodeM p.2).2 0#64 0#64

def mergeRequestC (header : BitVec 64) (tree : BitVec 64) (p : NodeC × NodeC) : Query :=
  qBlock1 header tree (nodeCTo128 p.1).1 (nodeCTo128 p.1).2 (nodeCTo128 p.2).1 (nodeCTo128 p.2).2
    (quint64 p.1.2.2) (quint64 p.2.2.2)

private theorem header_nat (n : Nat) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem outputForm_of_word0 (q : Query) (n : Nat) (hn : n < 2 ^ 64)
    (hw : word0Of q = BitVec.ofNat 64 n) :
    outputForm q =
      let kind := n / 4 % 64
      let a := n / 2 ^ 8 % 16
      let ht := n / 2 ^ 12 % 16
      if [1, 2, 3, 4, 6].contains kind then .chain
      else if kind = 5 ∧ a = 0 then .raw
      else if kind = 8 ∧ ((a = 0 ∧ ht = 10) ∨ (a = 1 ∧ ht = 10) ∨ (a = 2 ∧ ht = 9)) then .raw
      else .merkle := by
  have hto : (word0Of q).toNat = n := by rw [hw, header_nat n hn]
  have hkind : kindOf q = n / 4 % 64 := by
    unfold kindOf
    rw [hto]
  simp only [outputForm, wideOutput, hkind, hto]

theorem htH_lt_16 (l : Fin 4) : htH l < 16 := by fin_cases l <;> decide

theorem form_xmss (l : Fin 4) (ht p : Nat) (tree : BitVec 64) (pr : NodeM × NodeM) (hh : ht < 16) :
    outputForm (mergeRequestM (w0XmssNode l.val ht p) tree pr) =
      if ht = htH l ∧ l.val < 3 then .raw else .merkle := by
  have hl : l.val < 16 := l.isLt.trans (by decide)
  have hp : p % 4096 < 4096 := Nat.mod_lt p (by decide)
  let n := 32 + 2 ^ 8 * (l.val % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096)
  have hn : n < 2 ^ 64 := by dsimp [n]; omega
  unfold mergeRequestM w0XmssNode
  rw [outputForm_of_word0 _ n hn (word0Of_qBlock1 ..)]
  have hk : n / 4 % 64 = 8 := by dsimp [n]; omega
  have ha : n / 2 ^ 8 % 16 = l.val := by dsimp [n]; rw [Nat.mod_eq_of_lt hl]; omega
  have hht : n / 2 ^ 12 % 16 = ht := by dsimp [n]; rw [Nat.mod_eq_of_lt hh]; omega
  simp only [hk, ha, hht]
  fin_cases l <;> simp [htH]

theorem form_top (lvl p : Nat) (tree : BitVec 64) (pr : NodeM × NodeM) (hl : lvl < 16) :
    outputForm (mergeRequestM (w0BgsTopMerge lvl p) tree pr) =
      if lvl = 0 then .raw else .merkle := by
  have hp : p % 64 < 64 := Nat.mod_lt p (by decide)
  let n := 20 + 2 ^ 8 * (lvl % 16) + 2 ^ 12 * (p % 64)
  have hn : n < 2 ^ 64 := by dsimp [n]; omega
  unfold mergeRequestM w0BgsTopMerge
  rw [outputForm_of_word0 _ n hn (word0Of_qBlock1 ..)]
  have hk : n / 4 % 64 = 5 := by dsimp [n]; omega
  have ha : n / 2 ^ 8 % 16 = lvl := by dsimp [n]; rw [Nat.mod_eq_of_lt hl]; omega
  simp only [hk, ha]
  by_cases h0 : lvl = 0 <;> simp [h0]

theorem form_top5 (p : Nat) (tree : BitVec 64) (pr : NodeC × NodeC) :
    outputForm (mergeRequestC (w0BgsTopMerge 5 p) tree pr) = .merkle := by
  have hp : p % 64 < 64 := Nat.mod_lt p (by decide)
  let n := 20 + 2 ^ 8 * (5 % 16) + 2 ^ 12 * (p % 64)
  have hn : n < 2 ^ 64 := by dsimp [n]; omega
  unfold mergeRequestC w0BgsTopMerge
  rw [outputForm_of_word0 _ n hn (word0Of_qBlock1 ..)]
  have hk : n / 4 % 64 = 5 := by dsimp [n]; omega
  have ha : n / 2 ^ 8 % 16 = 5 := by dsimp [n]; omega
  simp only [hk, ha]
  simp

theorem form_bgsMerge (ri ow d p : Nat) (tree : BitVec 64) (pr : NodeC × NodeC) :
    outputForm (mergeRequestC (w0BgsMerge ri ow d p) tree pr) = .chain :=
  outputForm_wide (by
    change [1, 2, 3, 4, 6].contains (kindOf (reqBgsMerge ri ow d p tree pr.1 pr.2)) = true
    rw [kindOf_reqBgsMerge]; decide)

theorem form_compress (l : Fin 4) (lf : Nat) (tree : BitVec 64) (ends : Fin (htL l) → NodeC) :
    outputForm (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends) = .merkle := by
  simp [outputForm, wideOutput, kindOf_reqWotsCompress]

theorem form_leaf (ri ow lf : Nat) (tree : BitVec 64) (g c : NodeC) :
    outputForm (reqBgsLeaf ri ow lf tree g c) = .chain :=
  outputForm_wide (by simp [wideOutput, kindOf_reqBgsLeaf])

/-! ### Chain extraction (`guard`, `edge`, `wots`) -/

def chain (h : Hash) (req : Nat → NodeC → Query) (x : NodeC) (s : Nat) : Nat → NodeC
  | 0 => x
  | n + 1 => chain h req (loNodeC (h (req s x))) (s + 1) n

def chainChecks (h : Hash) (req : Nat → NodeC → Query) (x y : NodeC) (s : Nat) :
    Nat → List (Query × Query)
  | 0 => []
  | n + 1 => (req s x, req s y) ::
      chainChecks h req (loNodeC (h (req s x))) (loNodeC (h (req s y))) (s + 1) n

def chainRequest (header : Nat → BitVec 64) (addr : BitVec 64) (s : Nat) (x : NodeC) : Query :=
  qBlock1 (header s) addr (nodeCTo128 x).1 (nodeCTo128 x).2 0#64 0#64 (quint64 x.2.2) 0#64

theorem chain_add (h : Hash) (req : Nat → NodeC → Query) (x : NodeC) (s m n : Nat) :
    chain h req x s (m + n) = chain h req (chain h req x s m) (s + m) n := by
  induction m generalizing x s with
  | zero => simp [chain]
  | succ m ih =>
    rw [Nat.succ_add, chain, chain, ih]
    simp [Nat.add_assoc, Nat.add_comm 1 m]

theorem guard_form (ri ow lf : Nat) (tree : BitVec 64) (j : Nat) (x : NodeC) :
    outputForm (chainRequest (w0BgsGuard ri ow lf) tree j x) = .chain :=
  outputForm_wide (by
    change [1, 2, 3, 4, 6].contains (kindOf (reqBgsGuard ri ow lf j tree x)) = true
    rw [kindOf_reqBgsGuard]; decide)

theorem edge_form (ri ow d idx : Nat) (tree : BitVec 64) (j : Nat) (x : NodeC) :
    outputForm (chainRequest (w0BgsEdge ri ow d idx) tree j x) = .chain :=
  outputForm_wide (by
    change [1, 2, 3, 4, 6].contains (kindOf (reqBgsEdge ri ow d idx j tree x)) = true
    rw [kindOf_reqBgsEdge]; decide)

theorem step_form (layer lf ch : Nat) (tree : BitVec 64) (j : Nat) (x : NodeC) :
    outputForm (chainRequest (w0WotsStep layer lf ch) tree j x) = .chain :=
  outputForm_wide (by
    change [1, 2, 3, 4, 6].contains (kindOf (reqWotsStep layer lf ch j tree x)) = true
    rw [kindOf_reqWotsStep]; decide)

theorem chain_extract (h : Hash) (header : Nat → BitVec 64) (addr : BitVec 64)
    (x y : NodeC) (s n : Nat)
    (form : ∀ j z, outputForm (chainRequest header addr j z) = .chain)
    (clear : Clear h (chainChecks h (chainRequest header addr) x y s n))
    (eq : chain h (chainRequest header addr) x s n = chain h (chainRequest header addr) y s n) :
    x = y := by
  induction n generalizing x y s with
  | zero => exact eq
  | succ n ih =>
    obtain ⟨head, tail⟩ := Clear.cons clear
    have next := ih _ _ (s + 1) tail eq
    have hw := qBlock1_words (head (agree_chain (form s x) next))
    exact nodeCTo128_quint_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) hw.2.2.2.2.2.2.1

theorem chainChecks_first (h : Hash) (req : Nat → NodeC → Query) (x y : NodeC) (s n : Nat)
    (pos : 0 < n) : (req s x, req s y) ∈ chainChecks h req x y s n := by
  cases n with
  | zero => cases pos
  | succ m => exact List.mem_cons_self ..

theorem guard_chain (h : Hash) (r o f : Nat) (t : BitVec 64) (x : NodeC) (s n : Nat) :
    chain h (chainRequest (w0BgsGuard r o f) t) x s n = bgsGuardChainF h r o f t s x n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih => exact ih _ (s + 1)

theorem edge_chain (h : Hash) (r o d i : Nat) (t : BitVec 64) (x : NodeC) (s n : Nat) :
    chain h (chainRequest (w0BgsEdge r o d i) t) x s n = bgsEdgeChainF h r o d i t s x n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih => exact ih _ (s + 1)

theorem wots_chain (h : Hash) (l : Fin 4) (f c : Nat) (t : BitVec 64)
    (x : NodeC) (s n : Nat) :
    chain h (chainRequest (w0WotsStep l.val f c) t) x s n = wotsChainF h l f c t s x n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih => exact ih _ (s + 1)

/-! ### Counter search properties (`findCtrAux` / `findFtsCtrF`) -/

theorem findCtrAux_some (p : Nat → Bool) (fuel start c : Nat)
    (h : findCtrAux p fuel start = some c) :
    start ≤ c ∧ c < start + fuel ∧ p c = true ∧ ∀ j, start ≤ j → j < c → p j = false := by
  induction fuel generalizing start with
  | zero => simp [findCtrAux] at h
  | succ k ih =>
    unfold findCtrAux at h
    cases hp : p start with
    | true =>
      rw [hp, if_pos rfl] at h
      cases h
      exact ⟨le_rfl, by omega, hp, fun j h1 h2 => by omega⟩
    | false =>
      rw [hp, if_neg (by decide)] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (start + 1) h
      refine ⟨by omega, by omega, h3, fun j hlo hhi => ?_⟩
      by_cases hj : j = start
      · subst hj; exact hp
      · exact h4 j (by omega) hhi

theorem findCtrAux_none (p : Nat → Bool) (fuel start : Nat)
    (h : findCtrAux p fuel start = none) :
    ∀ j, start ≤ j → j < start + fuel → p j = false := by
  induction fuel generalizing start with
  | zero => intro j h1 h2; omega
  | succ k ih =>
    unfold findCtrAux at h
    cases hp : p start with
    | true => simp [hp] at h
    | false =>
      rw [hp, if_neg (by decide)] at h
      intro j hlo hhi
      by_cases hj : j = start
      · subst hj; exact hp
      · exact ih (start + 1) h j (by omega) (by omega)

theorem findCtrAux_eq_some (p : Nat → Bool) (fuel start c : Nat)
    (lo : start ≤ c) (hi : c < start + fuel) (good : p c = true)
    (earlier : ∀ j, start ≤ j → j < c → p j = false) :
    findCtrAux p fuel start = some c := by
  cases h : findCtrAux p fuel start with
  | none =>
    have bad := findCtrAux_none p fuel start h c lo hi
    rw [good] at bad
    cases bad
  | some k =>
    obtain ⟨klo, _, kgood, kless⟩ := findCtrAux_some p fuel start k h
    have eq : k = c := by
      rcases lt_trichotomy k c with lt | eq | gt
      · have bad := earlier k klo lt; rw [kgood] at bad; cases bad
      · exact eq
      · have bad := kless c lo gt; rw [good] at bad; cases bad
    rw [eq]

theorem hMsg_accepted_of_signed_counter (h : Hash) (tgt : Nat → Nat) (baseSalt : Salt) (m : Message)
    (c : Nat) (found : findFtsCtrF h tgt baseSalt m = some c) :
    hmsgAcceptT tgt (h (reqHMsgFolded (foldSalt baseSalt c) m)) = true :=
  (findCtrAux_some _ _ _ _ found).2.2.1

theorem hMsg_after_rejected_prefix (h : Hash) (tgt : Nat → Nat) (baseSalt : Salt) (m : Message)
    (c : Nat) (bound : c < FTS_MAX_CTR + 1)
    (good : hmsgAcceptT tgt (h (reqHMsgFolded (foldSalt baseSalt c) m)) = true)
    (earlier : ∀ j, j < c → hmsgAcceptT tgt (h (reqHMsgFolded (foldSalt baseSalt j) m)) = false) :
    findFtsCtrF h tgt baseSalt m = some c :=
  findCtrAux_eq_some _ _ 0 c (Nat.zero_le c) (by omega) good (fun j _ lt => earlier j lt)

/-! ### Ordered binary merge extraction -/

def ordered {α : Type} (i : Nat) (path sibling : α) : α × α :=
  if i % 2 = 0 then (path, sibling) else (sibling, path)

theorem ordered_pair {α : Type} (i : Nat) (a b : α) :
    (if i % 2 = 0 then a else b, if i % 2 = 0 then b else a) = ordered i a b := by
  unfold ordered
  split <;> rfl

theorem ordered_injective {α : Type} (i : Nat) {a b u v : α}
    (eq : ordered i a b = ordered i u v) : a = u ∧ b = v := by
  unfold ordered at eq
  split at eq
  · exact Prod.mk.inj eq
  · exact (Prod.mk.inj eq).symm

theorem ordered_nodes {α : Type} (i : Nat) (node : Nat → α) :
    ordered i (node i) (node (i ^^^ 1)) = (node (2 * (i / 2)), node (2 * (i / 2) + 1)) := by
  obtain ⟨left, right⟩ := child_indices i
  unfold ordered
  split
  next even =>
    simp only [even, if_true] at left right
    exact Prod.ext (congrArg node left) (congrArg node right)
  next odd =>
    simp only [odd, if_false] at left right
    exact Prod.ext (congrArg node left) (congrArg node right)

private theorem pairsM_eq {hdr tree : BitVec 64} {p q : NodeM × NodeM}
    (eq : mergeRequestM hdr tree p = mergeRequestM hdr tree q) : p = q := by
  have hw := qBlock1_words eq
  exact Prod.ext (packNodeM_injective (Prod.ext hw.2.2.1 hw.2.2.2.1))
    (packNodeM_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1))

private theorem pairsC_eq {hdr tree : BitVec 64} {p q : NodeC × NodeC}
    (eq : mergeRequestC hdr tree p = mergeRequestC hdr tree q) : p = q := by
  have hw := qBlock1_words eq
  exact Prod.ext
    (nodeCTo128_quint_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) hw.2.2.2.2.2.2.1)
    (nodeCTo128_quint_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1) hw.2.2.2.2.2.2.2)

theorem merge_extractM (h : Hash) (header : BitVec 64) (tree : BitVec 64) (i : Nat)
    (a b u v : NodeM)
    (clear : Clear h [(mergeRequestM header tree (ordered i a b),
      mergeRequestM header tree (ordered i u v))])
    (eq : Agree (mergeRequestM header tree (ordered i a b))
      (h (mergeRequestM header tree (ordered i a b)))
      (h (mergeRequestM header tree (ordered i u v)))) : a = u ∧ b = v :=
  ordered_injective i (pairsM_eq (clear _ (List.mem_singleton.mpr rfl) eq))

theorem merge_extractC (h : Hash) (header : BitVec 64) (tree : BitVec 64) (i : Nat)
    (a b u v : NodeC)
    (clear : Clear h [(mergeRequestC header tree (ordered i a b),
      mergeRequestC header tree (ordered i u v))])
    (eq : Agree (mergeRequestC header tree (ordered i a b))
      (h (mergeRequestC header tree (ordered i a b)))
      (h (mergeRequestC header tree (ordered i u v)))) : a = u ∧ b = v :=
  ordered_injective i (pairsC_eq (clear _ (List.mem_singleton.mpr rfl) eq))

private theorem div_pow_succ (n k : Nat) : n / 2 ^ (k + 1) = n / 2 ^ k / 2 := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

/-! ### Depth-5 BGS top-tree extraction (`reqBgsTopMerge5` + 4 `reqBgsTopMerge` levels) -/

/-- Recursive Merkle climb above level 5 of the depth-5 BGS top tree. -/
def bgsTopClimbM (h : Hash) (tree : BitVec 64) (u : Nat)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM) (leaf0 : NodeC) : Nat → NodeM
  | 0 => loNodeM (h (mergeRequestC (w0BgsTopMerge 5 (u / 2)) tree (ordered u leaf0 uPath0)))
  | k + 1 =>
    let cur := bgsTopClimbM h tree u uPath0 uPath leaf0 k
    if hk : k < 3 then
      let idx := u / 2 ^ (k + 1)
      loNodeM (h (mergeRequestM (w0BgsTopMerge (3 - k) (idx / 2)) tree
        (ordered idx cur (uPath ⟨k, by omega⟩))))
    else cur

theorem bgsVerifyTopClimbF_eq_topClimbM (h : Hash) (tree : BitVec 64) (u : Nat)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM) (leaf0 : NodeC) :
    bgsVerifyTopClimbF h tree u uPath0 uPath leaf0 =
      h (mergeRequestM (w0BgsTopMerge 0 0) tree
        (ordered (u / 16) (bgsTopClimbM h tree u uPath0 uPath leaf0 3) (uPath ⟨3, by decide⟩))) := by
  unfold bgsVerifyTopClimbF
  simp only [bgsTopClimbM, show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide,
    show (2 : Nat) < 3 by decide, ↓reduceDIte]
  simp only [mergeRequestM, mergeRequestC, reqBgsTopMerge, reqBgsTopMerge5, ordered]
  rfl

def topChecks (h : Hash) (sk : Node) (tree : BitVec 64) (u : Nat)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM) (leaf0 : NodeC) : List (Query × Query) :=
  let a := bgsTopClimbM h tree u uPath0 uPath leaf0
  let c0 := (mergeRequestC (w0BgsTopMerge 5 (u / 2)) tree (ordered u leaf0 uPath0),
    mergeRequestC (w0BgsTopMerge 5 (u / 2)) tree
      (ordered u (bgsTopLeafC h sk tree u) (bgsTopLeafC h sk tree (u ^^^ 1))))
  let mid := (List.finRange 3).map fun k =>
    let idx := u / 2 ^ (k.val + 1)
    let req := mergeRequestM (w0BgsTopMerge (3 - k.val) (idx / 2)) tree
    (req (ordered idx (a k.val) (uPath ⟨k.val, by omega⟩)),
     req (ordered idx (bgsTopNodeM h sk tree k.val idx) (bgsTopNodeM h sk tree k.val (idx ^^^ 1))))
  let top := (mergeRequestM (w0BgsTopMerge 0 0) tree (ordered (u / 16) (a 3) (uPath ⟨3, by decide⟩)),
    mergeRequestM (w0BgsTopMerge 0 0) tree
      (ordered (u / 16) (bgsTopNodeM h sk tree 3 (u / 16)) (bgsTopNodeM h sk tree 3 ((u / 16) ^^^ 1))))
  c0 :: (top :: mid)

theorem top_extract (h : Hash) (sk : Node) (tree : BitVec 64) (u : Nat)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM) (leaf0 : NodeC) (hu : u < 32)
    (clear : Clear h (topChecks h sk tree u uPath0 uPath leaf0))
    (root : bgsVerifyTopClimbF h tree u uPath0 uPath leaf0 = bgsRoot256F h sk tree) :
    leaf0 = bgsTopLeafC h sk tree u ∧
      uPath0 = bgsSignUPath0F h sk tree u ∧
      uPath = bgsSignUPathF h sk tree u := by
  let a := bgsTopClimbM h tree u uPath0 uPath leaf0
  obtain ⟨hc0, hrest⟩ := Clear.cons clear
  obtain ⟨htop, hmid⟩ := Clear.cons hrest
  have hdiv4 : u / 16 / 2 = 0 := by omega
  have hrootA : bgsVerifyTopClimbF h tree u uPath0 uPath leaf0 =
      h (mergeRequestM (w0BgsTopMerge 0 0) tree (ordered (u / 16) (a 3) (uPath ⟨3, by decide⟩))) :=
    bgsVerifyTopClimbF_eq_topClimbM h tree u uPath0 uPath leaf0
  have hrootC : bgsRoot256F h sk tree =
      h (mergeRequestM (w0BgsTopMerge 0 0) tree
        (ordered (u / 16) (bgsTopNodeM h sk tree 3 (u / 16)) (bgsTopNodeM h sk tree 3 ((u / 16) ^^^ 1)))) := by
    rw [ordered_nodes (u / 16) (bgsTopNodeM h sk tree 3), hdiv4]
    rfl
  obtain ⟨ha3, hu3⟩ := merge_extractM h (w0BgsTopMerge 0 0) tree (u / 16)
    (a 3) (uPath ⟨3, by decide⟩) (bgsTopNodeM h sk tree 3 (u / 16)) (bgsTopNodeM h sk tree 3 ((u / 16) ^^^ 1))
    (fun p hp => (List.mem_singleton.mp hp) ▸ htop)
    (agree_of_eq _ (hrootA.symm.trans (root.trans hrootC)))
  have pullMid (k : Fin 3)
      (heq : a (k.val + 1) = bgsTopNodeM h sk tree (k.val + 1) (u / 2 ^ (k.val + 2))) :
      a k.val = bgsTopNodeM h sk tree k.val (u / 2 ^ (k.val + 1)) ∧
        uPath ⟨k.val, by omega⟩ = bgsSignUPathF h sk tree u ⟨k.val, by omega⟩ := by
    let idx := u / 2 ^ (k.val + 1)
    have hidx : u / 2 ^ (k.val + 2) = idx / 2 := div_pow_succ u (k.val + 1)
    have hstepA : a (k.val + 1) =
        loNodeM (h (mergeRequestM (w0BgsTopMerge (3 - k.val) (idx / 2)) tree
          (ordered idx (a k.val) (uPath ⟨k.val, by omega⟩)))) := by
      simp [a, bgsTopClimbM, k.isLt, idx]
    have hstepC : bgsTopNodeM h sk tree (k.val + 1) (idx / 2) =
        loNodeM (h (mergeRequestM (w0BgsTopMerge (3 - k.val) (idx / 2)) tree
          (ordered idx (bgsTopNodeM h sk tree k.val idx) (bgsTopNodeM h sk tree k.val (idx ^^^ 1))))) := by
      rw [ordered_nodes idx (bgsTopNodeM h sk tree k.val), show 3 - k.val = 4 - (k.val + 1) by omega]
      rfl
    rw [hstepA, hidx, hstepC] at heq
    have hmem : (mergeRequestM (w0BgsTopMerge (3 - k.val) (idx / 2)) tree
          (ordered idx (a k.val) (uPath ⟨k.val, by omega⟩)),
        mergeRequestM (w0BgsTopMerge (3 - k.val) (idx / 2)) tree
          (ordered idx (bgsTopNodeM h sk tree k.val idx) (bgsTopNodeM h sk tree k.val (idx ^^^ 1)))) ∈
        (List.finRange 3).map (fun j : Fin 3 =>
          let i := u / 2 ^ (j.val + 1)
          let req := mergeRequestM (w0BgsTopMerge (3 - j.val) (i / 2)) tree
          (req (ordered i (a j.val) (uPath ⟨j.val, by omega⟩)),
           req (ordered i (bgsTopNodeM h sk tree j.val i) (bgsTopNodeM h sk tree j.val (i ^^^ 1))))) :=
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    have hform : outputForm (mergeRequestM (w0BgsTopMerge (3 - k.val) (idx / 2)) tree
        (ordered idx (a k.val) (uPath ⟨k.val, by omega⟩))) = .merkle := by
      rw [form_top _ _ _ _ (by omega), if_neg (by omega)]
    exact merge_extractM h _ tree idx _ _ _ _
      (fun p hp => (List.mem_singleton.mp hp) ▸ hmid _ hmem) (agree_merkle hform heq)
  obtain ⟨ha2, hu2⟩ := pullMid ⟨2, by decide⟩ (by simpa [show (2 ^ 4 : Nat) = 16 by decide] using ha3)
  obtain ⟨ha1, hu1⟩ := pullMid ⟨1, by decide⟩ ha2
  obtain ⟨ha0, hu0⟩ := pullMid ⟨0, by decide⟩ ha1
  have hstep0A : a 0 = loNodeM (h (mergeRequestC (w0BgsTopMerge 5 (u / 2)) tree (ordered u leaf0 uPath0))) := rfl
  have hstep0C : bgsTopNodeM h sk tree 0 (u / 2) =
      loNodeM (h (mergeRequestC (w0BgsTopMerge 5 (u / 2)) tree
        (ordered u (bgsTopLeafC h sk tree u) (bgsTopLeafC h sk tree (u ^^^ 1))))) := by
    rw [ordered_nodes u (bgsTopLeafC h sk tree)]
    rfl
  rw [show u / 2 ^ (0 + 1) = u / 2 by simp, hstep0A, hstep0C] at ha0
  obtain ⟨hl0, hp0⟩ := merge_extractC h (w0BgsTopMerge 5 (u / 2)) tree u
    leaf0 uPath0 (bgsTopLeafC h sk tree u) (bgsTopLeafC h sk tree (u ^^^ 1))
    (fun p hp => (List.mem_singleton.mp hp) ▸ hc0)
    (agree_merkle (form_top5 ..) ha0)
  refine ⟨hl0, hp0, funext fun j => ?_⟩
  fin_cases j
  · exact hu0
  · exact hu1
  · exact hu2
  · simpa [bgsSignUPathF, show (2 ^ (3 + 1) : Nat) = 16 by decide] using hu3

/-! ### Pure power-of-2 XMSS extraction -/

/-- Full 256-bit XMSS top output (raw for `l < 3`, consumed via `loNodeM` for `l = 3`). -/
def xmssClimb256F (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (auth : Fin (htH l) → NodeM) (leaf : NodeM) : BitVec 256 :=
  let h1 := htH l - 1
  let cur := xmssClimbMF h l lf tree auth leaf h1 (Nat.sub_le ..)
  let idx := lf / 2 ^ h1
  let sib := auth ⟨h1, by have := htH_pos l; omega⟩
  h (mergeRequestM (w0XmssNode l.val (htH l) (idx / 2)) tree (ordered idx cur sib))

def xmssChecks (h : Hash) (sk : Node) (l : Fin 4) (tree : BitVec 64) (idx : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) : List (Query × Query) :=
  (List.finRange (htH l)).map fun k =>
    let i := idx / 2 ^ k.val
    let cur := xmssClimbMF h l idx tree auth leaf k.val (Nat.le_of_lt k.isLt)
    let canon := xmssNodeMF h sk l tree k.val
    let req := mergeRequestM (w0XmssNode l.val (k.val + 1) (i / 2)) tree
    (req (ordered i cur (auth k)), req (ordered i (canon i) (canon (i ^^^ 1))))

/-- Agreement at the top of an XMSS layer: full 256 bits on layers `0..2`, `loNodeM` on layer `3`. -/
def TopMatch (l : Fin 4) (r r' : BitVec 256) : Prop :=
  if l.val = 3 then loNodeM r = loNodeM r' else r = r'

theorem TopMatch.of_eq (l : Fin 4) {r r' : BitVec 256} (e : r = r') : TopMatch l r r' := by
  subst e
  unfold TopMatch
  split <;> rfl

theorem agree_top {l : Fin 4} {p : Nat} {tree : BitVec 64} {pr : NodeM × NodeM} {r r' : BitVec 256}
    (m : TopMatch l r r') : Agree (mergeRequestM (w0XmssNode l.val (htH l) p) tree pr) r r' := by
  have hh := htH_lt_16 l
  unfold TopMatch at m
  split at m
  next e =>
    exact agree_merkle (by rw [form_xmss l (htH l) p tree pr hh, if_neg (by omega)]) m
  next =>
    exact agree_of_eq _ m

theorem xmss_extract (h : Hash) (sk : Node) (l : Fin 4) (tree : BitVec 64) (idx : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) (hi : idx < 2 ^ htH l)
    (clear : Clear h (xmssChecks h sk l tree idx leaf auth))
    (top : TopMatch l (xmssClimb256F h l idx tree auth leaf) (xmssRoot256F h sk l tree)) :
    leaf = wotsLeafF h sk l tree idx ∧ auth = xmssAuthF h sk l tree idx := by
  let c := xmssNodeMF h sk l tree
  have hH := htH_pos l
  have descend (k : Nat) (hk : k < htH l)
      (eq : xmssClimbMF h l idx tree auth leaf k (Nat.le_of_lt hk) = c k (idx / 2 ^ k)) :
      leaf = wotsLeafF h sk l tree idx ∧
        ∀ j : Fin (htH l), j.val < k → auth j = xmssAuthF h sk l tree idx j := by
    induction k with
    | zero =>
      exact ⟨by simpa only [xmssClimbMF, c, xmssNodeMF, pow_zero, Nat.div_one] using eq,
        fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
    | succ k ih =>
      have bound : k < htH l := by omega
      let j : Fin (htH l) := ⟨k, bound⟩
      let i := idx / 2 ^ k
      have hc : idx / 2 ^ (k + 1) = i / 2 := div_pow_succ idx k
      let req := mergeRequestM (w0XmssNode l.val (k + 1) (i / 2)) tree
      let cur := xmssClimbMF h l idx tree auth leaf k (Nat.le_of_lt bound)
      have hstepA : xmssClimbMF h l idx tree auth leaf (k + 1) (Nat.le_of_lt hk) =
          loNodeM (h (req (ordered i cur (auth j)))) := by
        unfold xmssClimbMF
        simp only [req, mergeRequestM, reqXmssNode, ordered, i, cur, j]
      have hstepC : c (k + 1) (i / 2) =
          loNodeM (h (req (ordered i (c k i) (c k (i ^^^ 1))))) := by
        rw [ordered_nodes i (c k)]
        rfl
      rw [hstepA, hc, hstepC] at eq
      have mem : (req (ordered i cur (auth j)),
          req (ordered i (c k i) (c k (i ^^^ 1)))) ∈ xmssChecks h sk l tree idx leaf auth :=
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      have merkle : outputForm (req (ordered i cur (auth j))) = .merkle := by
        rw [form_xmss l (k + 1) (i / 2) tree _ (by have := htH_lt_16 l; omega), if_neg (by omega)]
      obtain ⟨hx, hAuth⟩ := merge_extractM h _ tree i cur (auth j) (c k i) (c k (i ^^^ 1))
        (fun p hp => (List.mem_singleton.mp hp) ▸ clear _ mem) (agree_merkle merkle eq)
      obtain ⟨atLeaf, lower⟩ := ih bound hx
      refine ⟨atLeaf, fun u hu => ?_⟩
      by_cases last : u.val = k
      · exact (Fin.ext last : u = j) ▸ hAuth
      · exact lower u (by omega)
  have hk0 : htH l - 1 + 1 = htH l := Nat.sub_add_cancel hH
  have hpow : 2 ^ htH l = 2 ^ (htH l - 1) * 2 := by rw [← pow_succ, hk0]
  have hi2 : idx / 2 ^ (htH l - 1) / 2 = 0 := by
    have : idx / 2 ^ (htH l - 1) < 2 := Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hi)
    exact Nat.div_eq_of_lt this
  let h1 := htH l - 1
  let jTop : Fin (htH l) := ⟨h1, by omega⟩
  let iTop := idx / 2 ^ h1
  let curTop := xmssClimbMF h l idx tree auth leaf h1 (Nat.sub_le ..)
  have mem : (mergeRequestM (w0XmssNode l.val (htH l) (iTop / 2)) tree (ordered iTop curTop (auth jTop)),
      mergeRequestM (w0XmssNode l.val (htH l) (iTop / 2)) tree
        (ordered iTop (c h1 iTop) (c h1 (iTop ^^^ 1)))) ∈
      xmssChecks h sk l tree idx leaf auth := by
    unfold xmssChecks
    refine List.mem_map.mpr ⟨jTop, List.mem_finRange jTop, ?_⟩
    have hj : jTop.val + 1 = htH l := hk0
    rw [hj]
  have honest : xmssRoot256F h sk l tree =
      h (mergeRequestM (w0XmssNode l.val (htH l) (iTop / 2)) tree
        (ordered iTop (c h1 iTop) (c h1 (iTop ^^^ 1)))) := by
    rw [ordered_nodes iTop (c h1), hi2]
    rfl
  have tm : TopMatch l
      (h (mergeRequestM (w0XmssNode l.val (htH l) (iTop / 2)) tree (ordered iTop curTop (auth jTop))))
      (h (mergeRequestM (w0XmssNode l.val (htH l) (iTop / 2)) tree
        (ordered iTop (c h1 iTop) (c h1 (iTop ^^^ 1))))) := by
    rw [← honest]
    exact top
  obtain ⟨hx, hAuthTop⟩ := merge_extractM h _ tree iTop curTop (auth jTop)
    (c h1 iTop) (c h1 (iTop ^^^ 1))
    (fun p hp => (List.mem_singleton.mp hp) ▸ clear _ mem) (agree_top tm)
  obtain ⟨atLeaf, lower⟩ := descend h1 (by omega) hx
  refine ⟨atLeaf, funext fun u => ?_⟩
  by_cases last : u.val = h1
  · exact (Fin.ext last : u = jTop) ▸ hAuthTop
  · exact lower u (by omega)

/-! ### BGS 12-round extraction -/

theorem bgsMerge_collision (h : Hash) (ri ow d p i : Nat) (tree : BitVec 64)
    (a b u v : NodeC) (checks : List (Query × Query))
    (clear : Clear h ((mergeRequestC (w0BgsMerge ri ow d p) tree (ordered i a b),
      mergeRequestC (w0BgsMerge ri ow d p) tree (ordered i u v)) :: checks))
    (eq : loNodeC (h (mergeRequestC (w0BgsMerge ri ow d p) tree (ordered i a b))) =
      loNodeC (h (mergeRequestC (w0BgsMerge ri ow d p) tree (ordered i u v)))) :
    a = u ∧ b = v :=
  ordered_injective i (pairsC_eq (clear _ (List.mem_cons_self ..)
    (agree_chain (form_bgsMerge ri ow d p tree (ordered i a b)) eq)))

/-- Recursive 4-level climb from a BGS leaf output `leafVal` (shared by rounds `0..10`). -/
def bgsClimb4From (h : Hash) (tree : BitVec 64) (ri ow lf : Nat)
    (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (leafVal : NodeC) : Nat → NodeC
  | 0 => leafVal
  | k + 1 =>
    let cur := bgsClimb4From h tree ri ow lf digs edges leafVal k
    if hk : k < 4 then
      let d := 3 - k
      let i := lf / 2 ^ k
      let sib := i ^^^ 1
      let cap := rowCap ri d
      let dig := digs ⟨d, by omega⟩
      let myEnd := bgsEdgeChainF h ri ow d i tree 0 cur cap
      let sibEnd := bgsEdgeChainF h ri ow d sib tree (cap - dig) (edges ⟨d, by omega⟩) dig
      loNodeC (h (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree (ordered i myEnd sibEnd)))
    else cur

/-- Recursive 3-level climb from a BGS leaf output `leafVal` (round `11`). -/
def bgsClimb3From (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 3 → Nat) (edges : Fin 3 → NodeC) (leafVal : NodeC) : Nat → NodeC
  | 0 => leafVal
  | k + 1 =>
    let cur := bgsClimb3From h tree ow lf digs edges leafVal k
    if hk : k < 3 then
      let d := 2 - k
      let i := lf / 2 ^ k
      let sib := i ^^^ 1
      let cap := capListL d
      let dig := digs ⟨d, by omega⟩
      let myEnd := bgsEdgeChainF h 11 ow d i tree 0 cur cap
      let sibEnd := bgsEdgeChainF h 11 ow d sib tree (cap - dig) (edges ⟨d, by omega⟩) dig
      loNodeC (h (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree (ordered i myEnd sibEnd)))
    else cur

theorem bgsClimbGL4C_eq_from (h : Hash) (tree : BitVec 64) (ri ow lf : Nat)
    (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (childRoot : NodeC) :
    bgsClimbGL4C h tree ri ow lf digs edges childRoot =
      bgsClimb4From h tree ri ow lf digs edges
        (loNodeC (h (reqBgsLeaf ri ow lf tree zeroNodeC childRoot))) 4 := by
  unfold bgsClimbGL4C
  simp only [bgsClimb4From, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
    show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceDIte]
  simp only [mergeRequestC, reqBgsMerge, ordered]
  rfl

theorem bgsClimbG4C_eq_from (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 5 → Nat) (sg : BgsRoundG4Sig) (childRoot : NodeC) :
    bgsClimbG4C h tree ow lf digs sg childRoot =
      bgsClimb4From h tree 5 ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges
        (loNodeC (h (reqBgsLeaf 5 ow lf tree
          (bgsGuardChainF h 5 ow lf tree (capListG 4 - digs ⟨4, by decide⟩) sg.guard (digs ⟨4, by decide⟩))
          childRoot))) 4 := by
  unfold bgsClimbG4C
  simp only [bgsClimb4From, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
    show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceDIte]
  simp only [mergeRequestC, reqBgsMerge, ordered]
  rfl

theorem bgsClimbG3C_eq_from (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sg : BgsRoundG3Sig) :
    bgsClimbG3C h tree ow lf digs sg =
      bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges
        (loNodeC (h (reqBgsLeaf 11 ow lf tree
          (bgsGuardChainF h 11 ow lf tree (capListL 3 - digs ⟨3, by decide⟩) sg.guard (digs ⟨3, by decide⟩))
          zeroNodeC))) 3 := by
  unfold bgsClimbG3C
  simp only [bgsClimb3From, show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide,
    show (2 : Nat) < 3 by decide, ↓reduceDIte]
  simp only [mergeRequestC, reqBgsMerge, ordered]
  rfl

/-- Collision checks for one merge level `k : Fin 4` (`d = 3 - k`) of a 4-level BGS round (`ri ≠ 11`). -/
def bgsLevelChecks4 (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC)
    (cur : NodeC) (k : Fin 4) : List (Query × Query) :=
  let d := 3 - k.val
  let cap := rowCap ri d
  let dig := digs ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsSubtreeF h sk tree ri ow nextRoot k.val
  let rp := chainRequest (w0BgsEdge ri ow d i) tree
  let rs := chainRequest (w0BgsEdge ri ow d sib) tree
  let req := mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree
  let v := edges ⟨d, by omega⟩
  let honestStart := chain h rs (raw sib) 0 (cap - dig)
  let pathEnd := chain h rp cur 0 cap
  let sibEnd := chain h rs v (cap - dig) dig
  let honestPathEnd := chain h rp (raw i) 0 cap
  let honestSibEnd := chain h rs (raw sib) 0 cap
  (req (ordered i pathEnd sibEnd), req (ordered i honestPathEnd honestSibEnd)) ::
    (chainChecks h rp cur (raw i) 0 cap ++
      chainChecks h rs v honestStart (cap - dig) dig)

theorem bgs_level_extract4 (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (hri11 : ri ≠ 11) (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat)
    (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val)
    (edges : Fin 4 → NodeC) (cur : NodeC) (k : Fin 4)
    (clear : Clear h (bgsLevelChecks4 h sk tree ri ow lf nextRoot digs edges cur k))
    (eq :
      let d := 3 - k.val
      let i := lf / 2 ^ k.val
      let sib := i ^^^ 1
      let cap := rowCap ri d
      let dig := digs ⟨d, by omega⟩
      let myEnd := bgsEdgeChainF h ri ow d i tree 0 cur cap
      let sibEnd := bgsEdgeChainF h ri ow d sib tree (cap - dig) (edges ⟨d, by omega⟩) dig
      loNodeC (h (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree (ordered i myEnd sibEnd))) =
        bgsSubtreeF h sk tree ri ow nextRoot (k.val + 1) (i / 2)) :
    cur = bgsSubtreeF h sk tree ri ow nextRoot k.val (lf / 2 ^ k.val) ∧
      edges ⟨3 - k.val, by omega⟩ =
        bgsEdgeChainF h ri ow (3 - k.val) ((lf / 2 ^ k.val) ^^^ 1) tree 0
          (bgsSubtreeF h sk tree ri ow nextRoot k.val ((lf / 2 ^ k.val) ^^^ 1))
          (rowCap ri (3 - k.val) - digs ⟨3 - k.val, by omega⟩) := by
  let d := 3 - k.val
  let cap := rowCap ri d
  let dig := digs ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsSubtreeF h sk tree ri ow nextRoot k.val
  let rp := chainRequest (w0BgsEdge ri ow d i) tree
  let rs := chainRequest (w0BgsEdge ri ow d sib) tree
  let v := edges ⟨d, by omega⟩
  have hsub : bgsSubtreeF h sk tree ri ow nextRoot (k.val + 1) (i / 2) =
      loNodeC (h (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree
        (ordered i (chain h rp (raw i) 0 cap) (chain h rs (raw sib) 0 cap)))) := by
    rw [ordered_nodes i (fun x => chain h (chainRequest (w0BgsEdge ri ow d x) tree) (raw x) 0 cap)]
    rw [edge_chain, edge_chain]
    unfold bgsSubtreeF
    dsimp only
    have hdd : rowDepth ri - (k.val + 1) = d := by
      have hrd : rowDepth ri = 4 := by simp [rowDepth, hri11]
      omega
    rw [hdd]; rfl
  have hEq' :
      loNodeC (h (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree
        (ordered i (chain h rp cur 0 cap) (chain h rs v (cap - dig) dig)))) =
      loNodeC (h (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree
        (ordered i (chain h rp (raw i) 0 cap) (chain h rs (raw sib) 0 cap)))) := by
    rw [← hsub]
    dsimp only [rp, rs, cap, dig, v]
    rw [edge_chain, edge_chain]
    exact eq
  obtain ⟨hPathEnd, hSibEnd⟩ := bgsMerge_collision h ri ow d (i / 2) i tree _ _ _ _ _ clear hEq'
  obtain ⟨hPathClear, hSibClear⟩ := (Clear.cons clear).2.append
  have hCur : cur = raw i :=
    chain_extract h (w0BgsEdge ri ow d i) tree cur (raw i) 0 cap
      (edge_form ri ow d i tree) hPathClear hPathEnd
  have hSplit : chain h rs (raw sib) 0 cap =
      chain h rs (chain h rs (raw sib) 0 (cap - dig)) (cap - dig) dig := by
    have hadd := chain_add h rs (raw sib) 0 (cap - dig) dig
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨d, by omega⟩)] at hadd
    exact hadd
  have hSib : v = chain h rs (raw sib) 0 (cap - dig) :=
    chain_extract h (w0BgsEdge ri ow d sib) tree v (chain h rs (raw sib) 0 (cap - dig))
      (cap - dig) dig (edge_form ri ow d sib tree) hSibClear (hSibEnd.trans hSplit)
  exact ⟨hCur, hSib.trans (edge_chain ..)⟩

def bgsLevels4Checks (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (leafVal : NodeC) :
    List (Query × Query) :=
  (List.finRange 4).flatMap fun k =>
    bgsLevelChecks4 h sk tree ri ow lf nextRoot digs edges
      (bgsClimb4From h tree ri ow lf digs edges leafVal k.val) k

theorem bgs_levels4_extract (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (hri11 : ri ≠ 11) (hlf : lf < 16) (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat)
    (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val)
    (edges : Fin 4 → NodeC) (leafVal : NodeC)
    (clear : Clear h (bgsLevels4Checks h sk tree ri ow lf nextRoot digs edges leafVal))
    (eq : bgsClimb4From h tree ri ow lf digs edges leafVal 4 =
      bgsSubtreeF h sk tree ri ow nextRoot 4 0) :
    leafVal = bgsSubtreeF h sk tree ri ow nextRoot 0 lf ∧
      edges = bgsSignRoundGL4F h sk tree ri ow lf digs nextRoot := by
  have lvlClear (k : Fin 4) :
      Clear h (bgsLevelChecks4 h sk tree ri ow lf nextRoot digs edges
        (bgsClimb4From h tree ri ow lf digs edges leafVal k.val) k) :=
    clear.mono (fun p hp => List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hp⟩)
  have step (k : Fin 4)
      (he : bgsClimb4From h tree ri ow lf digs edges leafVal (k.val + 1) =
        bgsSubtreeF h sk tree ri ow nextRoot (k.val + 1) (lf / 2 ^ k.val / 2)) :
      bgsClimb4From h tree ri ow lf digs edges leafVal k.val =
        bgsSubtreeF h sk tree ri ow nextRoot k.val (lf / 2 ^ k.val) ∧
      edges ⟨3 - k.val, by omega⟩ =
        bgsSignRoundGL4F h sk tree ri ow lf digs nextRoot ⟨3 - k.val, by omega⟩ := by
    have he' :
        let d := 3 - k.val
        let i := lf / 2 ^ k.val
        let sib := i ^^^ 1
        let cap := rowCap ri d
        let dig := digs ⟨d, by omega⟩
        let myEnd := bgsEdgeChainF h ri ow d i tree 0
          (bgsClimb4From h tree ri ow lf digs edges leafVal k.val) cap
        let sibEnd := bgsEdgeChainF h ri ow d sib tree (cap - dig) (edges ⟨d, by omega⟩) dig
        loNodeC (h (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree (ordered i myEnd sibEnd))) =
          bgsSubtreeF h sk tree ri ow nextRoot (k.val + 1) (i / 2) := by
      simpa only [bgsClimb4From, k.isLt, ↓reduceDIte] using he
    obtain ⟨h1, h2⟩ := bgs_level_extract4 h sk tree ri ow lf hri11 nextRoot digs hle edges
      (bgsClimb4From h tree ri ow lf digs edges leafVal k.val) k (lvlClear k) he'
    refine ⟨h1, ?_⟩
    simpa only [bgsSignRoundGL4F, show 3 - (3 - k.val) = k.val by omega] using h2
  have hdiv4 : lf / 2 ^ 3 / 2 = 0 := by rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hlf
  obtain ⟨hc3, he0⟩ := step ⟨3, by decide⟩ (by simpa only [hdiv4] using eq)
  obtain ⟨hc2, he1⟩ := step ⟨2, by decide⟩ (by simpa only [← div_pow_succ] using hc3)
  obtain ⟨hc1, he2⟩ := step ⟨1, by decide⟩ (by simpa only [← div_pow_succ] using hc2)
  obtain ⟨hc0, he3⟩ := step ⟨0, by decide⟩ (by simpa only [← div_pow_succ] using hc1)
  refine ⟨by simpa only [bgsClimb4From, pow_zero, Nat.div_one] using hc0, funext fun j => ?_⟩
  fin_cases j
  · exact he0
  · exact he1
  · exact he2
  · exact he3

/-- Collision checks for a guardless 4-level BGS round (`ri ∈ {0..4, 6..10}`). -/
def bgsRoundChecksGL4 (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (child : NodeC) :
    List (Query × Query) :=
  let leafQ := reqBgsLeaf ri ow lf tree zeroNodeC child
  let honestLeafQ := reqBgsLeaf ri ow lf tree zeroNodeC (nextRoot lf)
  (leafQ, honestLeafQ) :: bgsLevels4Checks h sk tree ri ow lf nextRoot digs edges (loNodeC (h leafQ))

theorem bgs_round_extractGL4 (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (hri11 : ri ≠ 11) (hri5 : ri ≠ 5) (hlf : lf < 16)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat)
    (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val)
    (edges : Fin 4 → NodeC) (child : NodeC)
    (clear : Clear h (bgsRoundChecksGL4 h sk tree ri ow lf nextRoot digs edges child))
    (eq : bgsClimbGL4C h tree ri ow lf digs edges child =
      bgsSubtreeF h sk tree ri ow nextRoot 4 0) :
    edges = bgsSignRoundGL4F h sk tree ri ow lf digs nextRoot ∧ child = nextRoot lf := by
  obtain ⟨hLeafC, hLvlsC⟩ := Clear.cons clear
  rw [bgsClimbGL4C_eq_from] at eq
  obtain ⟨hLeafEq, hEdges⟩ := bgs_levels4_extract h sk tree ri ow lf hri11 hlf nextRoot digs hle
    edges (loNodeC (h (reqBgsLeaf ri ow lf tree zeroNodeC child))) hLvlsC eq
  have hSub0 : bgsSubtreeF h sk tree ri ow nextRoot 0 lf =
      loNodeC (h (reqBgsLeaf ri ow lf tree zeroNodeC (nextRoot lf))) := by
    unfold bgsSubtreeF
    have hg : rowHasGuard ri = false := by simp [rowHasGuard, hri5, hri11]
    rw [hg]; rfl
  rw [hSub0] at hLeafEq
  have hQEq := hLeafC (agree_chain (form_leaf ri ow lf tree zeroNodeC child) hLeafEq)
  exact ⟨hEdges, (reqBgsLeaf_payload_injective ri ow lf tree hQEq).2⟩

/-- Collision checks for guarded round 5 (`shapeG`, depth 4 + guard). -/
def bgsRoundChecksG4 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 5 → Nat) (sg : BgsRoundG4Sig) (child : NodeC) :
    List (Query × Query) :=
  let gDig := digs ⟨4, by decide⟩
  let gCap := capListG 4
  let rg := chainRequest (w0BgsGuard 5 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 5 ow lf tree sk))
  let gTop := chain h rg sg.guard (gCap - gDig) gDig
  let gHonestTop := chain h rg gSk 0 gCap
  let gHonestStart := chain h rg gSk 0 (gCap - gDig)
  let leafQ := reqBgsLeaf 5 ow lf tree gTop child
  let honestLeafQ := reqBgsLeaf 5 ow lf tree gHonestTop (nextRoot lf)
  (leafQ, honestLeafQ) ::
    (chainChecks h rg sg.guard gHonestStart (gCap - gDig) gDig ++
      bgsLevels4Checks h sk tree 5 ow lf nextRoot (fun d => digs ⟨d.val, by omega⟩) sg.edges
        (loNodeC (h leafQ)))

theorem bgs_round_extractG4 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (hlf : lf < 16) (nextRoot : Nat → NodeC) (digs : Fin 5 → Nat)
    (hle : ∀ j : Fin 5, digs j ≤ capListG j.val)
    (sg : BgsRoundG4Sig) (child : NodeC)
    (clear : Clear h (bgsRoundChecksG4 h sk tree ow lf nextRoot digs sg child))
    (eq : bgsClimbG4C h tree ow lf digs sg child =
      bgsSubtreeF h sk tree 5 ow nextRoot 4 0) :
    sg = bgsSignRoundG4F h sk tree ow lf digs nextRoot ∧ child = nextRoot lf := by
  let gDig := digs ⟨4, by decide⟩
  let gCap := capListG 4
  let rg := chainRequest (w0BgsGuard 5 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 5 ow lf tree sk))
  obtain ⟨hLeafC, hRest⟩ := Clear.cons clear
  obtain ⟨hGuardC, hLvlsC⟩ := hRest.append
  rw [bgsClimbG4C_eq_from] at eq
  have hrc5 : ∀ j : Fin 4, digs ⟨j.val, by omega⟩ ≤ rowCap 5 j.val :=
    fun j => hle ⟨j.val, by omega⟩
  have eq' : bgsClimb4From h tree 5 ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges
      (loNodeC (h (reqBgsLeaf 5 ow lf tree (chain h rg sg.guard (gCap - gDig) gDig) child))) 4 =
      bgsSubtreeF h sk tree 5 ow nextRoot 4 0 := by
    dsimp only [rg, gCap, gDig]
    rw [guard_chain]
    exact eq
  obtain ⟨hLeafEq, hEdges⟩ := bgs_levels4_extract h sk tree 5 ow lf (by decide) hlf nextRoot
    (fun d => digs ⟨d.val, by omega⟩) hrc5 sg.edges
    (loNodeC (h (reqBgsLeaf 5 ow lf tree (chain h rg sg.guard (gCap - gDig) gDig) child)))
    hLvlsC eq'
  have hSub0 : bgsSubtreeF h sk tree 5 ow nextRoot 0 lf =
      loNodeC (h (reqBgsLeaf 5 ow lf tree (chain h rg gSk 0 gCap) (nextRoot lf))) := by
    dsimp only [rg, gCap, gSk]
    rw [guard_chain]
    rfl
  rw [hSub0] at hLeafEq
  have hQEq := hLeafC (agree_chain (form_leaf 5 ow lf tree _ child) hLeafEq)
  obtain ⟨hGTop, hChild⟩ := reqBgsLeaf_payload_injective 5 ow lf tree hQEq
  have hSplit : chain h rg gSk 0 gCap = chain h rg (chain h rg gSk 0 (gCap - gDig)) (gCap - gDig) gDig := by
    have hadd := chain_add h rg gSk 0 (gCap - gDig) gDig
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨4, by decide⟩)] at hadd
    exact hadd
  have hGuard : sg.guard = chain h rg gSk 0 (gCap - gDig) :=
    chain_extract h (w0BgsGuard 5 ow lf) tree sg.guard (chain h rg gSk 0 (gCap - gDig))
      (gCap - gDig) gDig (guard_form 5 ow lf tree) hGuardC (hGTop.trans hSplit)
  refine ⟨?_, hChild⟩
  cases sg
  simp only [bgsSignRoundG4F, BgsRoundG4Sig.mk.injEq]
  refine ⟨hGuard.trans (guard_chain ..), ?_⟩
  exact hEdges

/-- Collision checks for one merge level `k : Fin 3` (`d = 2 - k`) of terminal round `11`. -/
def bgsLevelChecks3 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 3 → Nat) (edges : Fin 3 → NodeC) (cur : NodeC) (k : Fin 3) :
    List (Query × Query) :=
  let d := 2 - k.val
  let cap := capListL d
  let dig := digs ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) k.val
  let rp := chainRequest (w0BgsEdge 11 ow d i) tree
  let rs := chainRequest (w0BgsEdge 11 ow d sib) tree
  let req := mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree
  let v := edges ⟨d, by omega⟩
  let honestStart := chain h rs (raw sib) 0 (cap - dig)
  let pathEnd := chain h rp cur 0 cap
  let sibEnd := chain h rs v (cap - dig) dig
  let honestPathEnd := chain h rp (raw i) 0 cap
  let honestSibEnd := chain h rs (raw sib) 0 cap
  (req (ordered i pathEnd sibEnd), req (ordered i honestPathEnd honestSibEnd)) ::
    (chainChecks h rp cur (raw i) 0 cap ++
      chainChecks h rs v honestStart (cap - dig) dig)

theorem bgs_level_extract3 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 3 → Nat) (hle : ∀ j : Fin 3, digs j ≤ capListL j.val)
    (edges : Fin 3 → NodeC) (cur : NodeC) (k : Fin 3)
    (clear : Clear h (bgsLevelChecks3 h sk tree ow lf digs edges cur k))
    (eq :
      let d := 2 - k.val
      let i := lf / 2 ^ k.val
      let sib := i ^^^ 1
      let cap := capListL d
      let dig := digs ⟨d, by omega⟩
      let myEnd := bgsEdgeChainF h 11 ow d i tree 0 cur cap
      let sibEnd := bgsEdgeChainF h 11 ow d sib tree (cap - dig) (edges ⟨d, by omega⟩) dig
      loNodeC (h (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree (ordered i myEnd sibEnd))) =
        bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) (k.val + 1) (i / 2)) :
    cur = bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) k.val (lf / 2 ^ k.val) ∧
      edges ⟨2 - k.val, by omega⟩ =
        bgsEdgeChainF h 11 ow (2 - k.val) ((lf / 2 ^ k.val) ^^^ 1) tree 0
          (bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) k.val ((lf / 2 ^ k.val) ^^^ 1))
          (capListL (2 - k.val) - digs ⟨2 - k.val, by omega⟩) := by
  let d := 2 - k.val
  let cap := capListL d
  let dig := digs ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) k.val
  let rp := chainRequest (w0BgsEdge 11 ow d i) tree
  let rs := chainRequest (w0BgsEdge 11 ow d sib) tree
  let v := edges ⟨d, by omega⟩
  have hsub : bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) (k.val + 1) (i / 2) =
      loNodeC (h (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree
        (ordered i (chain h rp (raw i) 0 cap) (chain h rs (raw sib) 0 cap)))) := by
    rw [ordered_nodes i (fun x => chain h (chainRequest (w0BgsEdge 11 ow d x) tree) (raw x) 0 cap)]
    rw [edge_chain, edge_chain]
    unfold bgsSubtreeF
    dsimp only
    have hdd : rowDepth 11 - (k.val + 1) = d := by
      have hrd : rowDepth 11 = 3 := rfl
      omega
    have hrc : rowCap 11 = capListL := funext fun _ => rfl
    rw [hdd, hrc]; rfl
  have hEq' :
      loNodeC (h (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree
        (ordered i (chain h rp cur 0 cap) (chain h rs v (cap - dig) dig)))) =
      loNodeC (h (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree
        (ordered i (chain h rp (raw i) 0 cap) (chain h rs (raw sib) 0 cap)))) := by
    rw [← hsub]
    dsimp only [rp, rs, cap, dig, v]
    rw [edge_chain, edge_chain]
    exact eq
  obtain ⟨hPathEnd, hSibEnd⟩ := bgsMerge_collision h 11 ow d (i / 2) i tree _ _ _ _ _ clear hEq'
  obtain ⟨hPathClear, hSibClear⟩ := (Clear.cons clear).2.append
  have hCur : cur = raw i :=
    chain_extract h (w0BgsEdge 11 ow d i) tree cur (raw i) 0 cap
      (edge_form 11 ow d i tree) hPathClear hPathEnd
  have hSplit : chain h rs (raw sib) 0 cap =
      chain h rs (chain h rs (raw sib) 0 (cap - dig)) (cap - dig) dig := by
    have hadd := chain_add h rs (raw sib) 0 (cap - dig) dig
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨d, by omega⟩)] at hadd
    exact hadd
  have hSib : v = chain h rs (raw sib) 0 (cap - dig) :=
    chain_extract h (w0BgsEdge 11 ow d sib) tree v (chain h rs (raw sib) 0 (cap - dig))
      (cap - dig) dig (edge_form 11 ow d sib tree) hSibClear (hSibEnd.trans hSplit)
  exact ⟨hCur, hSib.trans (edge_chain ..)⟩

def bgsRoundChecksG3 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sg : BgsRoundG3Sig) : List (Query × Query) :=
  let gDig := digs ⟨3, by decide⟩
  let gCap := capListL 3
  let rg := chainRequest (w0BgsGuard 11 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 11 ow lf tree sk))
  let gTop := chain h rg sg.guard (gCap - gDig) gDig
  let gHonestTop := chain h rg gSk 0 gCap
  let gHonestStart := chain h rg gSk 0 (gCap - gDig)
  let leafQ := reqBgsLeaf 11 ow lf tree gTop zeroNodeC
  let honestLeafQ := reqBgsLeaf 11 ow lf tree gHonestTop zeroNodeC
  (leafQ, honestLeafQ) ::
    (chainChecks h rg sg.guard gHonestStart (gCap - gDig) gDig ++
      (List.finRange 3).flatMap fun k =>
        bgsLevelChecks3 h sk tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges
          (bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges (loNodeC (h leafQ)) k.val) k)

theorem bgs_round_extractG3 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (hlf : lf < 8) (digs : Fin 4 → Nat) (hle : ∀ j : Fin 4, digs j ≤ capListL j.val)
    (sg : BgsRoundG3Sig)
    (clear : Clear h (bgsRoundChecksG3 h sk tree ow lf digs sg))
    (eq : bgsClimbG3C h tree ow lf digs sg = bgsRoundRootC h sk tree 0 ow) :
    sg = bgsSignRoundG3F h sk tree ow lf digs := by
  let gDig := digs ⟨3, by decide⟩
  let gCap := capListL 3
  let rg := chainRequest (w0BgsGuard 11 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 11 ow lf tree sk))
  let leafVal := loNodeC (h (reqBgsLeaf 11 ow lf tree (chain h rg sg.guard (gCap - gDig) gDig) zeroNodeC))
  obtain ⟨hLeafC, hRest⟩ := Clear.cons clear
  obtain ⟨hGuardC, hLvlsC⟩ := hRest.append
  rw [bgsClimbG3C_eq_from] at eq
  have lvlClear (k : Fin 3) :
      Clear h (bgsLevelChecks3 h sk tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges
        (bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leafVal k.val) k) :=
    hLvlsC.mono (fun p hp => List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hp⟩)
  have step (k : Fin 3)
      (he : bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leafVal (k.val + 1) =
        bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) (k.val + 1) (lf / 2 ^ k.val / 2)) :
      bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leafVal k.val =
        bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) k.val (lf / 2 ^ k.val) ∧
      sg.edges ⟨2 - k.val, by omega⟩ =
        (bgsSignRoundG3F h sk tree ow lf digs).edges ⟨2 - k.val, by omega⟩ := by
    have he' :
        let d := 2 - k.val
        let i := lf / 2 ^ k.val
        let sib := i ^^^ 1
        let cap := capListL d
        let dig := digs ⟨d, by omega⟩
        let myEnd := bgsEdgeChainF h 11 ow d i tree 0
          (bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leafVal k.val) cap
        let sibEnd := bgsEdgeChainF h 11 ow d sib tree (cap - dig) (sg.edges ⟨d, by omega⟩) dig
        loNodeC (h (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree (ordered i myEnd sibEnd))) =
          bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) (k.val + 1) (i / 2) := by
      simpa only [bgsClimb3From, k.isLt, ↓reduceDIte] using he
    obtain ⟨h1, h2⟩ := bgs_level_extract3 h sk tree ow lf (fun d => digs ⟨d.val, by omega⟩)
      (fun j => hle ⟨j.val, by omega⟩) sg.edges
      (bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leafVal k.val) k
      (lvlClear k) he'
    refine ⟨h1, ?_⟩
    simpa only [bgsSignRoundG3F, show 2 - (2 - k.val) = k.val by omega] using h2
  have hdiv3 : lf / 2 ^ 2 / 2 = 0 := by rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hlf
  have eq' : bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leafVal 3 =
      bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) 3 (lf / 2 ^ 2 / 2) := by
    rw [hdiv3]
    dsimp only [leafVal, rg, gCap, gDig]
    rw [guard_chain]
    exact eq
  obtain ⟨hc2, he0⟩ := step ⟨2, by decide⟩ eq'
  obtain ⟨hc1, he1⟩ := step ⟨1, by decide⟩ (by simpa only [← div_pow_succ] using hc2)
  obtain ⟨hc0, he2⟩ := step ⟨0, by decide⟩ (by simpa only [← div_pow_succ] using hc1)
  have hSub0 : bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) 0 lf =
      loNodeC (h (reqBgsLeaf 11 ow lf tree (chain h rg gSk 0 gCap) zeroNodeC)) := by
    dsimp only [rg, gCap, gSk]
    rw [guard_chain]
    rfl
  have hLeafEq : leafVal = loNodeC (h (reqBgsLeaf 11 ow lf tree (chain h rg gSk 0 gCap) zeroNodeC)) := by
    rw [← hSub0]
    simpa only [bgsClimb3From, pow_zero, Nat.div_one] using hc0
  have hQEq := hLeafC (agree_chain (form_leaf 11 ow lf tree _ zeroNodeC) hLeafEq)
  have hGTop := (reqBgsLeaf_payload_injective 11 ow lf tree hQEq).1
  have hSplit : chain h rg gSk 0 gCap = chain h rg (chain h rg gSk 0 (gCap - gDig)) (gCap - gDig) gDig := by
    have hadd := chain_add h rg gSk 0 (gCap - gDig) gDig
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨3, by decide⟩)] at hadd
    exact hadd
  have hGuard : sg.guard = chain h rg gSk 0 (gCap - gDig) :=
    chain_extract h (w0BgsGuard 11 ow lf) tree sg.guard (chain h rg gSk 0 (gCap - gDig))
      (gCap - gDig) gDig (guard_form 11 ow lf tree) hGuardC (hGTop.trans hSplit)
  cases sg
  simp only [bgsSignRoundG3F, BgsRoundG3Sig.mk.injEq]
  refine ⟨hGuard.trans (guard_chain ..), funext fun j => ?_⟩
  fin_cases j
  · exact he0
  · exact he1
  · exact he2

/-! ### Full 12-round BGS verification checks and extraction -/

def bgsTree (d : HMsgDecoded) : BitVec 64 := BitVec.ofNat 64 d.pos.val

/-- Intermediate BGS verifier chain values from round `11` upward:
    `bgsVerifyState h d s 0 = c11`, ..., `bgsVerifyState h d s 11 = leaf0`. -/
def bgsVerifyState (h : Hash) (d : HMsgDecoded)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) : Nat → NodeC
  | 0 => bgsClimbG3C h (bgsTree d) (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val (rlDigit d.rkL) bgsL
  | k + 1 =>
    let prev := bgsVerifyState h d bgs0 bgsHi bgs5 bgsLo bgsL k
    if hk : k < 5 then
      let ri := 10 - k
      bgsClimbGL4C h (bgsTree d) ri (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
        (d.edges11 ⟨ri, by omega⟩).val (rglDigit (d.rkGL ⟨8 - k, by omega⟩))
        (bgsLo ⟨4 - k, by omega⟩) prev
    else if hk5 : k = 5 then
      bgsClimbG4C h (bgsTree d) (bgsOwner d ⟨5, by decide⟩).addr
        (d.edges11 ⟨5, by decide⟩).val (rgDigit d.rkG5) bgs5 prev
    else if hk9 : k < 10 then
      let ri := 10 - k
      bgsClimbGL4C h (bgsTree d) ri (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
        (d.edges11 ⟨ri, by omega⟩).val (rglDigit (d.rkGL ⟨9 - k, by omega⟩))
        (bgsHi ⟨9 - k, by omega⟩) prev
    else if k = 10 then
      bgsClimbGL4C h (bgsTree d) 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val
        (r0Digit d.rk0) bgs0 prev
    else prev

theorem bgsVerifyF_eq_state (h : Hash) (d : HMsgDecoded)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) :
    bgsVerifyF h d uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL =
      bgsVerifyTopClimbF h (bgsTree d) d.uInit.val uPath0 uPath
        (bgsVerifyState h d bgs0 bgsHi bgs5 bgsLo bgsL 11) := by
  rfl

def honestBgs0 (h : Hash) (sk : Node) (d : HMsgDecoded) : Fin 4 → NodeC :=
  bgsSignRoundGL4F h sk (bgsTree d) 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val
    (r0Digit d.rk0) (fun lf => bgsRoundRootC h sk (bgsTree d) 10 ((d.uInit.val % 16) * 16 + lf))

def honestBgsHi (h : Hash) (sk : Node) (d : HMsgDecoded) : Fin 4 → Fin 4 → NodeC :=
  fun r =>
    let ri := r.val + 1
    let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (d.edges11 ⟨ri, by omega⟩).val
    let nextFn : Nat → NodeC := fun x => bgsRoundRootC h sk (bgsTree d) (9 - r.val) ((ow % 16) * 16 + x)
    bgsSignRoundGL4F h sk (bgsTree d) ri ow lf (rglDigit (d.rkGL ⟨r.val, by omega⟩)) nextFn

def honestBgs5 (h : Hash) (sk : Node) (d : HMsgDecoded) : BgsRoundG4Sig :=
  let ow5 := (bgsOwner d ⟨5, by decide⟩).addr
  bgsSignRoundG4F h sk (bgsTree d) ow5 (d.edges11 ⟨5, by decide⟩).val
    (rgDigit d.rkG5) (fun x => bgsRoundRootC h sk (bgsTree d) 5 ((ow5 % 16) * 16 + x))

def honestBgsLo (h : Hash) (sk : Node) (d : HMsgDecoded) : Fin 5 → Fin 4 → NodeC :=
  fun r =>
    let ri := r.val + 6
    let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (d.edges11 ⟨ri, by omega⟩).val
    let nextFn : Nat → NodeC := fun x => bgsRoundRootC h sk (bgsTree d) (4 - r.val) ((ow % 16) * 16 + x)
    bgsSignRoundGL4F h sk (bgsTree d) ri ow lf (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩)) nextFn

def honestBgsL (h : Hash) (sk : Node) (d : HMsgDecoded) : BgsRoundG3Sig :=
  bgsSignRoundG3F h sk (bgsTree d) (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val (rlDigit d.rkL)

def bgsChecks (h : Hash) (sk : Node) (d : HMsgDecoded)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) :
    List (Query × Query) :=
  let tree := bgsTree d
  let st := bgsVerifyState h d bgs0 bgsHi bgs5 bgsLo bgsL
  let cTop := topChecks h sk tree d.uInit.val uPath0 uPath (st 11)
  let c0 := bgsRoundChecksGL4 h sk tree 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val
    (fun lf => bgsRoundRootC h sk tree 10 ((d.uInit.val % 16) * 16 + lf))
    (r0Digit d.rk0) bgs0 (st 10)
  let cHi := (List.finRange 4).flatMap fun r =>
    let ri := r.val + 1
    let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (d.edges11 ⟨ri, by omega⟩).val
    let nextFn := fun x => bgsRoundRootC h sk tree (9 - r.val) ((ow % 16) * 16 + x)
    bgsRoundChecksGL4 h sk tree ri ow lf nextFn
      (rglDigit (d.rkGL ⟨r.val, by omega⟩)) (bgsHi r) (st (9 - r.val))
  let ow5 := (bgsOwner d ⟨5, by decide⟩).addr
  let c5 := bgsRoundChecksG4 h sk tree ow5 (d.edges11 ⟨5, by decide⟩).val
    (fun x => bgsRoundRootC h sk tree 5 ((ow5 % 16) * 16 + x))
    (rgDigit d.rkG5) bgs5 (st 5)
  let cLo := (List.finRange 5).flatMap fun r =>
    let ri := r.val + 6
    let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (d.edges11 ⟨ri, by omega⟩).val
    let nextFn := fun x => bgsRoundRootC h sk tree (4 - r.val) ((ow % 16) * 16 + x)
    bgsRoundChecksGL4 h sk tree ri ow lf nextFn
      (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩)) (bgsLo r) (st (4 - r.val))
  let cL := bgsRoundChecksG3 h sk tree (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val
    (rlDigit d.rkL) bgsL
  cTop ++ c0 ++ cHi ++ c5 ++ cLo ++ cL

theorem bgs_extract (h : Hash) (sk : Node) (d : HMsgDecoded)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig)
    (clear : Clear h (bgsChecks h sk d uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL))
    (root : bgsVerifyF h d uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL = bgsRoot256F h sk (bgsTree d)) :
    uPath0 = bgsSignUPath0F h sk (bgsTree d) d.uInit.val ∧
    uPath = bgsSignUPathF h sk (bgsTree d) d.uInit.val ∧
    bgs0 = honestBgs0 h sk d ∧
    bgsHi = honestBgsHi h sk d ∧
    bgs5 = honestBgs5 h sk d ∧
    bgsLo = honestBgsLo h sk d ∧
    bgsL = honestBgsL h sk d := by
  let tree := bgsTree d
  let st := bgsVerifyState h d bgs0 bgsHi bgs5 bgsLo bgsL
  obtain ⟨hPre5, hCL⟩ := clear.append
  obtain ⟨hPre4, hCLo⟩ := hPre5.append
  obtain ⟨hPre3, hC5⟩ := hPre4.append
  obtain ⟨hPre2, hCHi⟩ := hPre3.append
  obtain ⟨hCTop, hC0⟩ := hPre2.append
  obtain ⟨hSt11, hU0, hU⟩ := top_extract h sk tree d.uInit.val uPath0 uPath (st 11) d.uInit.isLt hCTop root
  have hsh (r : Fin 11) :
      (bgsOwner d ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr =
        ((bgsOwner d ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 + (d.edges11 r).val := by
    rw [bgsOwner_succ d r, Owner.shift_addr]
  have h0 : bgs0 = honestBgs0 h sk d ∧
      st 10 = bgsRoundRootC h sk tree 10 (bgsOwner d ⟨1, by decide⟩).addr := by
    obtain ⟨hb0, hch⟩ := bgs_round_extractGL4 h sk tree 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val
      (by decide) (by decide) (d.edges11 ⟨0, by decide⟩).isLt
      (fun lf => bgsRoundRootC h sk tree 10 ((d.uInit.val % 16) * 16 + lf))
      (r0Digit d.rk0) (fun j => by
        have := r0Digit_le d.rk0 j; fin_cases j <;> simpa [rowCap, capList0, r0Caps] using this)
      bgs0 (st 10) hC0 hSt11
    refine ⟨hb0, ?_⟩
    rw [hsh ⟨0, by decide⟩, bgsOwner_zero, initOwner_addr]
    exact hch
  have pullHi (r : Fin 4)
      (he : st (10 - r.val) = bgsRoundRootC h sk tree (10 - r.val)
        (bgsOwner d ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr) :
      bgsHi r = honestBgsHi h sk d r ∧
      st (9 - r.val) = bgsRoundRootC h sk tree (9 - r.val)
        (bgsOwner d ⟨r.val + 2, by unfold BGS_ROUNDS; omega⟩).addr := by
    let ri := r.val + 1
    let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (d.edges11 ⟨ri, by omega⟩).val
    let nextFn := fun x => bgsRoundRootC h sk tree (9 - r.val) ((ow % 16) * 16 + x)
    have hClearR : Clear h (bgsRoundChecksGL4 h sk tree ri ow lf nextFn
        (rglDigit (d.rkGL ⟨r.val, by omega⟩)) (bgsHi r) (st (9 - r.val))) :=
      hCHi.mono (fun p hp => List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hp⟩)
    have hStEq : st (10 - r.val) =
        bgsClimbGL4C h tree ri ow lf (rglDigit (d.rkGL ⟨r.val, by omega⟩)) (bgsHi r) (st (9 - r.val)) := by
      fin_cases r <;> rfl
    have hSubEq : bgsRoundRootC h sk tree (10 - r.val) ow =
        bgsSubtreeF h sk tree ri ow nextFn 4 0 := by
      have hk : 10 - r.val = (9 - r.val) + 1 := by omega
      rw [hk]; unfold bgsRoundRootC
      have h11 : 11 - ((9 - r.val) + 1) = ri := by omega
      simp only [h11, nextFn]
    rw [hStEq, hSubEq] at he
    obtain ⟨hb, hch⟩ := bgs_round_extractGL4 h sk tree ri ow lf (by omega) (by omega)
      (d.edges11 ⟨ri, by omega⟩).isLt nextFn (rglDigit (d.rkGL ⟨r.val, by omega⟩))
      (fun j => by
        have := rglDigit_le (d.rkGL ⟨r.val, by omega⟩) j
        unfold rowCap
        simp only [show ri ≠ 0 by omega, show ri ≠ 5 by omega, show ri ≠ 11 by omega, ↓reduceIte]
        fin_cases j <;> simpa [capListGL, rglCaps] using this)
      (bgsHi r) (st (9 - r.val)) hClearR he
    refine ⟨hb, ?_⟩
    rw [hsh ⟨ri, by omega⟩]
    exact hch
  obtain ⟨hHi0, hSt9⟩ := pullHi ⟨0, by decide⟩ h0.2
  obtain ⟨hHi1, hSt8⟩ := pullHi ⟨1, by decide⟩ hSt9
  obtain ⟨hHi2, hSt7⟩ := pullHi ⟨2, by decide⟩ hSt8
  obtain ⟨hHi3, hSt6⟩ := pullHi ⟨3, by decide⟩ hSt7
  have h5 : bgs5 = honestBgs5 h sk d ∧
      st 5 = bgsRoundRootC h sk tree 5 (bgsOwner d ⟨6, by decide⟩).addr := by
    let ow5 := (bgsOwner d ⟨5, by decide⟩).addr
    obtain ⟨hb5, hch⟩ := bgs_round_extractG4 h sk tree ow5 (d.edges11 ⟨5, by decide⟩).val
      (d.edges11 ⟨5, by decide⟩).isLt
      (fun x => bgsRoundRootC h sk tree 5 ((ow5 % 16) * 16 + x))
      (rgDigit d.rkG5) (fun j => by
        have := rgDigit_le d.rkG5 j; fin_cases j <;> simpa [capListG, rgCaps] using this)
      bgs5 (st 5) hC5 hSt6
    refine ⟨hb5, ?_⟩
    rw [hsh ⟨5, by decide⟩]
    exact hch
  have pullLo (r : Fin 5)
      (he : st (5 - r.val) = bgsRoundRootC h sk tree (5 - r.val)
        (bgsOwner d ⟨r.val + 6, by unfold BGS_ROUNDS; omega⟩).addr) :
      bgsLo r = honestBgsLo h sk d r ∧
      st (4 - r.val) = bgsRoundRootC h sk tree (4 - r.val)
        (bgsOwner d ⟨r.val + 7, by unfold BGS_ROUNDS; omega⟩).addr := by
    let ri := r.val + 6
    let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (d.edges11 ⟨ri, by omega⟩).val
    let nextFn := fun x => bgsRoundRootC h sk tree (4 - r.val) ((ow % 16) * 16 + x)
    have hClearR : Clear h (bgsRoundChecksGL4 h sk tree ri ow lf nextFn
        (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩)) (bgsLo r) (st (4 - r.val))) :=
      hCLo.mono (fun p hp => List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hp⟩)
    have hStEq : st (5 - r.val) =
        bgsClimbGL4C h tree ri ow lf (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩)) (bgsLo r) (st (4 - r.val)) := by
      fin_cases r <;> rfl
    have hSubEq : bgsRoundRootC h sk tree (5 - r.val) ow =
        bgsSubtreeF h sk tree ri ow nextFn 4 0 := by
      have hk : 5 - r.val = (4 - r.val) + 1 := by omega
      rw [hk]; unfold bgsRoundRootC
      have h11 : 11 - ((4 - r.val) + 1) = ri := by omega
      simp only [h11, nextFn]
    rw [hStEq, hSubEq] at he
    obtain ⟨hb, hch⟩ := bgs_round_extractGL4 h sk tree ri ow lf (by omega) (by omega)
      (d.edges11 ⟨ri, by omega⟩).isLt nextFn (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩))
      (fun j => by
        have := rglDigit_le (d.rkGL ⟨4 + r.val, by omega⟩) j
        unfold rowCap
        simp only [show ri ≠ 0 by omega, show ri ≠ 5 by omega, show ri ≠ 11 by omega, ↓reduceIte]
        fin_cases j <;> simpa [capListGL, rglCaps] using this)
      (bgsLo r) (st (4 - r.val)) hClearR he
    refine ⟨hb, ?_⟩
    rw [hsh ⟨ri, by omega⟩]
    exact hch
  obtain ⟨hLo0, hSt4⟩ := pullLo ⟨0, by decide⟩ h5.2
  obtain ⟨hLo1, hSt3⟩ := pullLo ⟨1, by decide⟩ hSt4
  obtain ⟨hLo2, hSt2⟩ := pullLo ⟨2, by decide⟩ hSt3
  obtain ⟨hLo3, hSt1⟩ := pullLo ⟨3, by decide⟩ hSt2
  obtain ⟨hLo4, hSt0⟩ := pullLo ⟨4, by decide⟩ hSt1
  have hL : bgsL = honestBgsL h sk d :=
    bgs_round_extractG3 h sk tree (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val d.edge11.isLt
      (rlDigit d.rkL) (fun j => by
        have := rlDigit_le d.rkL j; fin_cases j <;> simpa [capListL, rlCaps] using this)
      bgsL hCL hSt0
  refine ⟨hU0, hU, h0.1, funext fun r => ?_, h5.1, funext fun r => ?_, hL⟩
  · fin_cases r; exacts [hHi0, hHi1, hHi2, hHi3]
  · fin_cases r; exacts [hLo0, hLo1, hLo2, hLo3, hLo4]

/-! ### Hypertree WOTS+C carry layer extraction -/

def wotsDigestNode (h : Hash) (l : Fin 4) (lf ctr : Nat) (tree : BitVec 64) (child : BitVec 256) :
    Node :=
  merkleWords (h (reqWotsDigest l.val lf ctr tree child))

def chainNode (h : Hash) (sk : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (c : Fin (htL l)) (step : Nat) : NodeC :=
  wotsChainF h l lf c.val tree 0 (loNodeC (h (reqPrfWots l.val lf c.val tree sk))) step

def wotsEnds (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (s : HtLayerSig l) (dig : Node) (c : Fin (htL l)) : NodeC :=
  let step := extractDigitC l dig.1 dig.2 c
  wotsChainF h l lf c.val tree step (s.wots c) (htW l - 1 - step)

def htLayerChecks (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (child : BitVec 256) : List (Query × Query) :=
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let dig := wotsDigestNode h l lf s.ctr.toNat tree child
  let comp := reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree
  let read := comp (wotsEnds h l lf tree s dig)
  let canon := comp (fun c => chainNode h sk l lf tree c (htW l - 1))
  (read, canon) ::
    (xmssChecks h sk l tree lf (loNodeM (h read)) (splicedAuth l s (payloadC l dig.1 dig.2)) ++
      (List.finRange (htL l)).flatMap fun c =>
        let step := extractDigitC l dig.1 dig.2 c
        chainChecks h (chainRequest (w0WotsStep l.val lf c.val) tree) (s.wots c)
          (chainNode h sk l lf tree c step) step (htW l - 1 - step))

theorem htLeafIdx_lt_pow (t : Nat) (l : Fin 4) : htLeafIdx t l < 2 ^ htH l := by
  unfold htLeafIdx
  exact Nat.mod_lt _ (by positivity)

theorem verifyHtLayerTopF_eq_map (h : Hash) (pos : Nat) (child : BitVec 256)
    (s : HtLayerSig ⟨3, by decide⟩) :
    verifyHtLayerTopF h pos child s = (verifyHtLayer256F h pos ⟨3, by decide⟩ child s).map loNodeM := by
  unfold verifyHtLayerTopF verifyHtLayer256F
  dsimp only
  split
  · rfl
  · split
    · rfl
    · simp only [Option.map_some]
      unfold xmssClimbMF
      dsimp only
      have hdiv : htLeafIdx pos ⟨3, by decide⟩ / 2 ^ 7 / 2 = 0 := by
        have hlt := htLeafIdx_lt_pow pos ⟨3, by decide⟩
        have hH : htH ⟨3, by decide⟩ = 8 := rfl
        rw [hH] at hlt
        omega
      rw [hdiv]; rfl

theorem wots_chain_fields (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (child : BitVec 256)
    (clear : Clear h (htLayerChecks h sk t l s child)) (r : BitVec 256)
    (ok : verifyHtLayer256F h t l child s = some r)
    (top : TopMatch l r (xmssRoot256F h sk l (htTreeAddr t l))) :
    let lf := htLeafIdx t l
    let tree := htTreeAddr t l
    let dig := wotsDigestNode h l lf s.ctr.toNat tree child
    carryTarget l (s.auth (authZero l)) = 0 ∧
      wotsValidC l dig.1 dig.2 = true ∧
      splicedAuth l s (payloadC l dig.1 dig.2) = xmssAuthF h sk l tree lf ∧
      ∀ c, s.wots c = chainNode h sk l lf tree c (extractDigitC l dig.1 dig.2 c) := by
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let dig := wotsDigestNode h l lf s.ctr.toNat tree child
  let comp := reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree
  let read := comp (wotsEnds h l lf tree s dig)
  let canonEnds := fun c => chainNode h sk l lf tree c (htW l - 1)
  unfold verifyHtLayer256F at ok
  dsimp only at ok
  split at ok
  · cases ok
  next hcleared =>
    have hcl : carryTarget l (s.auth (authZero l)) = 0 := Classical.not_not.mp hcleared
    split at ok
    · cases ok
    next hval =>
      have accept : wotsValidC l dig.1 dig.2 = true := by
        cases hv : wotsValidC l dig.1 dig.2
        · exfalso
          simp only [dig, wotsDigestNode, lf, tree] at hv
          exact hval (by simp [hv])
        · rfl
      have hR : xmssClimb256F h l lf tree (splicedAuth l s (payloadC l dig.1 dig.2)) (loNodeM (h read)) = r := by
        have hlt := htLeafIdx_lt_pow t l
        have hH := htH_pos l
        have hpow : 2 ^ htH l = 2 ^ (htH l - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hH]
        have hdiv : lf / 2 ^ (htH l - 1) / 2 = 0 :=
          Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hlt))
        have hok := Option.some.inj ok
        rw [← hok]
        unfold xmssClimb256F
        dsimp only
        rw [hdiv]
        by_cases hp : lf / 2 ^ (htH l - 1) % 2 = 0
        · simp only [ordered, hp, ↓reduceIte, mergeRequestM, reqXmssNode]; rfl
        · simp only [ordered, hp, ↓reduceIte, mergeRequestM, reqXmssNode]; rfl
      have ta : Clear h (xmssChecks h sk l tree lf (loNodeM (h read))
          (splicedAuth l s (payloadC l dig.1 dig.2))) :=
        (Clear.cons clear).2.append.1
      obtain ⟨hl, ha⟩ := xmss_extract h sk l tree lf _ _ (htLeafIdx_lt_pow t l) ta (hR.symm ▸ top)
      have leafEq : loNodeM (h read) = loNodeM (h (comp canonEnds)) := hl
      have ends := wotsCompress_payload_injective (htL l) (htL_le_23 l) l.val lf tree
        ((Clear.cons clear).1 (agree_merkle (form_compress l lf tree _) leafEq))
      refine ⟨hcl, accept, ha, fun c => ?_⟩
      let d := extractDigitC l dig.1 dig.2 c
      let req := chainRequest (w0WotsStep l.val lf c.val) tree
      let x := chainNode h sk l lf tree c d
      let n := htW l - 1 - d
      have hd : d ≤ htW l - 1 := extractDigitC_le_max l dig.1 dig.2 accept c
      have ep : chain h req x d n = canonEnds c := by
        unfold req
        rw [wots_chain]
        unfold x canonEnds chainNode
        simpa only [Nat.zero_add, n, Nat.add_sub_cancel' hd] using
          wotsChainF_add h l lf c.val tree 0 (loNodeC (h (reqPrfWots l.val lf c.val tree sk))) d n
      have eq : chain h req (s.wots c) d n = canonEnds c := by
        unfold req
        rw [wots_chain]
        exact congrFun ends c
      have cb : Clear h (chainChecks h req (s.wots c) x d n) :=
        (Clear.cons clear).2.append.2.mono
          (fun p hp => List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hp⟩)
      exact chain_extract h _ tree (s.wots c) x d n (step_form l.val lf c.val tree) cb (eq.trans ep.symm)

def WotsExposed (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim canonical : BitVec 256) : Prop :=
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let dig := wotsDigestNode h l lf s.ctr.toNat tree claim
  ∀ c, extractDigitC l dig.1 dig.2 c < htW l - 1 →
    ∃ ctr, findWotsCtrF h l lf tree canonical (htTargetF h sk t l) = some ctr ∧
      let g := wotsDigestNode h l lf ctr tree canonical
      extractDigitC l g.1 g.2 c ≤ extractDigitC l dig.1 dig.2 c

def WotsDigestBinding (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim canonical : BitVec 256) : Prop :=
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  ∀ ctr, findWotsCtrF h l lf tree canonical (htTargetF h sk t l) = some ctr →
    wotsDigestNode h l lf s.ctr.toNat tree claim = wotsDigestNode h l lf ctr tree canonical →
    reqWotsDigest l.val lf s.ctr.toNat tree claim = reqWotsDigest l.val lf ctr tree canonical

theorem ht_layer_extract (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim canonical : BitVec 256)
    (r : BitVec 256)
    (ok : verifyHtLayer256F h t l claim s = some r)
    (top : TopMatch l r (xmssRoot256F h sk l (htTreeAddr t l)))
    (clear : Clear h (htLayerChecks h sk t l s claim))
    (exposed : WotsExposed h sk t l s claim canonical)
    (binding : WotsDigestBinding h sk t l s claim canonical) :
    claim = canonical ∧
      signHtLayerF h sk t l canonical = some (s, xmssRoot256F h sk l (htTreeAddr t l)) := by
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let dig := wotsDigestNode h l lf s.ctr.toNat tree claim
  let A := xmssAuthF h sk l tree lf
  let target := htTargetF h sk t l
  obtain ⟨cleared, valid, auth, chains⟩ := wots_chain_fields h sk t l s claim clear r ok top
  have splice0 : carrySplice l (s.auth (authZero l)) (payloadC l dig.1 dig.2) = A (authZero l) := by
    have h0 := congrFun auth (authZero l)
    simpa only [splicedAuth, authZero, ↓reduceIte] using h0
  have hpay : payloadC l dig.1 dig.2 = target := by
    have h1 := congrArg (carryTarget l) splice0
    have hlt := validC_payload_lt l dig.1 dig.2 valid
    rw [carryTarget_carrySplice l _ _ cleared hlt] at h1
    exact h1
  have acceptDig : wotsAcceptC l dig.1 dig.2 target = true := by
    simp only [wotsAcceptC, hpay, decide_true, Bool.and_true]
    exact valid
  obtain ⟨c, hc⟩ := wots_pos_chainC l dig valid
  obtain ⟨ctr, found, _⟩ := exposed c hc
  let honest := wotsDigestNode h l lf ctr tree canonical
  have fo := findCtrAux_some _ _ _ _ found
  have accepted : wotsAcceptC l honest.1 honest.2 target = true := fo.2.2.1
  have hvalid : wotsValidC l honest.1 honest.2 = true := by
    simp only [wotsAcceptC, Bool.and_eq_true] at accepted; exact accepted.1
  have hle (j : Fin (htL l)) :
      extractDigitC l honest.1 honest.2 j ≤ extractDigitC l dig.1 dig.2 j := by
    by_cases hj : extractDigitC l dig.1 dig.2 j < htW l - 1
    · obtain ⟨ctr', found', h⟩ := exposed j hj
      rw [found, Option.some.injEq] at found'
      subst ctr'
      exact h
    · have := extractDigitC_lt l honest.1 honest.2 hvalid j
      omega
  have hw : honest = dig := wots_incomparableC l target accepted acceptDig hle
  have hctr : ctr < 2 ^ 24 :=
    Nat.lt_of_lt_of_le fo.2.1 (by fin_cases l <;> decide : 0 + (htGm l + 1) ≤ 2 ^ 24)
  have shr : 2 ^ htCtrBits l ≤ 2 ^ 24 := by fin_cases l <;> decide
  have hlf : lf < 4096 := (htLeafIdx_lt_pow t l).trans_le (by fin_cases l <;> decide : 2 ^ htH l ≤ 4096)
  have ⟨_, _, hc', _, hclaim⟩ := reqWotsDigest_input_injective
    (l.isLt.trans (by decide)) (l.isLt.trans (by decide)) hlf hlf
    (s.ctr.isLt.trans_le shr) hctr (binding ctr found hw.symm)
  refine ⟨hclaim, ?_⟩
  have hauth : (fun k : Fin (htH l) => if k.val = 0 then carryClear l (A k) else A k) = s.auth := by
    funext k
    by_cases hk : k.val = 0
    · have hkz : k = authZero l := Fin.ext hk
      subst hkz
      rw [if_pos (show (authZero l).val = 0 from rfl), ← splice0, carryClear_carrySplice]
      have hself : carryClear l (s.auth (authZero l)) = s.auth (authZero l) := by
        have hsp := carrySplice_carryClear l (s.auth (authZero l))
        rw [cleared] at hsp
        rw [← hsp]
        rcases s.auth (authZero l) with ⟨lo, hi, q⟩
        refine Prod.ext ?_ rfl
        apply BitVec.eq_of_getLsbD_eq; intro i hi64
        simp [carrySplice, carryClear, hi64]
      exact hself
    · rw [if_neg hk]
      have hk' := congrFun auth k
      simp only [splicedAuth, if_neg hk] at hk'
      exact hk'.symm
  have hctrEq : BitVec.ofNat (htCtrBits l) ctr = s.ctr := by
    rw [← hc']
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.ctr.isLt]
  have hwots : (fun j => chainNode h sk l lf tree j (extractDigitC l honest.1 honest.2 j)) = s.wots := by
    rw [hw]
    exact funext fun j => (chains j).symm
  unfold signHtLayerF
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  have found' : findWotsCtrF h l lf tree canonical target = some ctr := found
  rw [found']
  change some ((⟨fun j => chainNode h sk l lf tree j (extractDigitC l honest.1 honest.2 j),
    fun k => if k.val = 0 then carryClear l (A k) else A k,
    BitVec.ofNat (htCtrBits l) ctr⟩ : HtLayerSig l), xmssRoot256F h sk l tree) =
    some (s, xmssRoot256F h sk l tree)
  rw [hwots, hauth, hctrEq]

/-! ### Top-level verification audit and `signing_of_extracted_fields` -/

def decipher (h : Hash) (msg : Message) (sig : Sig) : HMsgDecoded :=
  decodeHMsg (h (reqHMsgFolded sig.salt msg))

def htRoot (h : Hash) (sk : Node) (d : HMsgDecoded) (l : Fin 4) : BitVec 256 :=
  xmssRoot256F h sk l (htTreeAddr d.pos.val l)

def htInput (h : Hash) (sk : Node) (d : HMsgDecoded) (l : Fin 4) : BitVec 256 :=
  if _hl : l.val = 0 then bgsRoot256F h sk (bgsTree d)
  else htRoot h sk d ⟨l.val - 1, by omega⟩

def VerifyPath (h : Hash) (sk : SecretKey) (d : HMsgDecoded) (s : Sig) (r0 r1 r2 : BitVec 256) :
    Prop :=
  let t := d.pos.val
  let rb := bgsVerifyF h d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
  verifyHtLayer256F h t 0 rb (s.ht 0) = some r0 ∧
  verifyHtLayer256F h t 1 r0 (s.ht 1) = some r1 ∧
  verifyHtLayer256F h t 2 r1 (s.ht 2) = some r2 ∧
  ∃ r3, verifyHtLayer256F h t 3 r2 (s.ht 3) = some r3 ∧
    loNodeM r3 = xmssNodeMF h (skSeedOf sk) ⟨3, by decide⟩ 0#64 8 0

/-- The gate-carried value of the forgery's `H_MSG` answer. -/
def gcCarry (h : Hash) (msg : Message) (sig : Sig) : Nat :=
  hmsgC16 (h (reqHMsgFolded sig.salt msg))

/-- The signature the verifier checks: `auth[3][7]` with the gate-carried bits spliced back. -/
def effSig (h : Hash) (msg : Message) (sig : Sig) : Sig :=
  gcSpliceSig sig (gcCarry h msg sig)

theorem verification_path (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accepted : verifyStructF h (keygenF h sk) msg s = true) :
    s.validTail = true ∧
      hmsgAcceptLo (h (reqHMsgFolded s.salt msg)) = true ∧
      ∃ r0 r1 r2, VerifyPath h sk (decipher h msg s) (effSig h msg s) r0 r1 r2 := by
  have hv : s.validTail = true := by
    by_contra hn
    have hnf : s.validTail = false := Bool.eq_false_of_not_eq_true hn
    unfold verifyStructF at accepted
    simp [hnf] at accepted
  let ans := h (reqHMsgFolded s.salt msg)
  have ha : hmsgAcceptLo ans = true := by
    by_contra hn
    have hnf : hmsgAcceptLo ans = false := Bool.eq_false_of_not_eq_true hn
    unfold verifyStructF at accepted
    simp [hv, ans, hnf] at accepted
  refine ⟨hv, ha, ?_⟩
  unfold verifyStructF at accepted
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at accepted
  change (if !hmsgAcceptLo ans then false else _) = true at accepted
  rw [ha] at accepted
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at accepted
  let d := decipher h msg s
  let rb := bgsVerifyF h d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
  change (match verifyHtLayer256F h d.pos.val ⟨0, by decide⟩ rb (s.ht ⟨0, by decide⟩) with
    | none => false
    | some a =>
      match verifyHtLayer256F h d.pos.val ⟨1, by decide⟩ a (s.ht ⟨1, by decide⟩) with
      | none => false
      | some b =>
        match verifyHtLayer256F h d.pos.val ⟨2, by decide⟩ b (s.ht ⟨2, by decide⟩) with
        | none => false
        | some c =>
          match verifyHtLayerTopF h d.pos.val c (gcSpliceTop (s.ht ⟨3, by decide⟩) (hmsgC16 ans)) with
          | none => false
          | some pkNode => decide (packNode16 (packNodeM pkNode) = keygenF h sk)) = true at accepted
  cases h0 : verifyHtLayer256F h d.pos.val ⟨0, by decide⟩ rb (s.ht ⟨0, by decide⟩) with
  | none => rw [h0] at accepted; cases accepted
  | some r0 =>
    rw [h0] at accepted; dsimp only at accepted
    cases h1 : verifyHtLayer256F h d.pos.val ⟨1, by decide⟩ r0 (s.ht ⟨1, by decide⟩) with
    | none => rw [h1] at accepted; cases accepted
    | some r1 =>
      rw [h1] at accepted; dsimp only at accepted
      cases h2 : verifyHtLayer256F h d.pos.val ⟨2, by decide⟩ r1 (s.ht ⟨2, by decide⟩) with
      | none => rw [h2] at accepted; cases accepted
      | some r2 =>
        rw [h2] at accepted; dsimp only at accepted
        rw [verifyHtLayerTopF_eq_map] at accepted
        cases h3 : verifyHtLayer256F h d.pos.val ⟨3, by decide⟩ r2
            (gcSpliceTop (s.ht ⟨3, by decide⟩) (hmsgC16 ans)) with
        | none => rw [h3] at accepted; cases accepted
        | some r3 =>
          rw [h3] at accepted
          simp only [Option.map_some, decide_eq_true_eq] at accepted
          have hpk : loNodeM r3 = xmssNodeMF h (skSeedOf sk) ⟨3, by decide⟩ 0#64 8 0 :=
            packNodeM_injective (packNode16_injective accepted)
          exact ⟨r0, r1, r2, h0, h1, h2, r3, h3, hpk⟩

structure LayerAudit (h : Hash) (sk : Node) (d : HMsgDecoded) (l : Fin 4)
    (s : HtLayerSig l) (claim : BitVec 256) : Prop where
  clear : Clear h (htLayerChecks h sk d.pos.val l s claim)
  exposed : WotsExposed h sk d.pos.val l s claim (htInput h sk d l)
  binding : WotsDigestBinding h sk d.pos.val l s claim (htInput h sk d l)

structure VerificationAudit (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig) : Prop where
  bgs : Clear h (bgsChecks h (skSeedOf sk) (decipher h msg s)
    s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL)
  layers : let d := decipher h msg s
    let e := effSig h msg s
    ∀ a b c, VerifyPath h sk d e a b c →
      LayerAudit h (skSeedOf sk) d 0 (e.ht 0)
        (bgsVerifyF h d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL) ∧
      LayerAudit h (skSeedOf sk) d 1 (e.ht 1) a ∧
      LayerAudit h (skSeedOf sk) d 2 (e.ht 2) b ∧
      LayerAudit h (skSeedOf sk) d 3 (e.ht 3) c

theorem ht_top_tree (d : HMsgDecoded) : htTreeAddr d.pos.val (3 : Fin 4) = 0#64 :=
  htTreeAddr_top_zero d.pos.val d.pos.isLt

theorem accepted_fields (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accept : verifyStructF h (keygenF h sk) msg s = true)
    (audit : VerificationAudit h sk msg s) :
    let d := decipher h msg s
    s.validTail = true ∧
    s.uPath0 = bgsSignUPath0F h (skSeedOf sk) (bgsTree d) d.uInit.val ∧
    s.uPath = bgsSignUPathF h (skSeedOf sk) (bgsTree d) d.uInit.val ∧
    s.bgs0 = honestBgs0 h (skSeedOf sk) d ∧
    s.bgsHi = honestBgsHi h (skSeedOf sk) d ∧
    s.bgs5 = honestBgs5 h (skSeedOf sk) d ∧
    s.bgsLo = honestBgsLo h (skSeedOf sk) d ∧
    s.bgsL = honestBgsL h (skSeedOf sk) d ∧
    ∀ l, signHtLayerF h (skSeedOf sk) d.pos.val l (htInput h (skSeedOf sk) d l) =
      some ((effSig h msg s).ht l, htRoot h (skSeedOf sk) d l) := by
  let d := decipher h msg s
  let ss := skSeedOf sk
  let e := effSig h msg s
  let b := bgsVerifyF h d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
  let root := htRoot h ss d
  let input := htInput h ss d
  obtain ⟨hvt, _, a, x, c, path⟩ := verification_path h sk msg s accept
  obtain ⟨a0, a1, a2, a3⟩ := audit.layers a x c path
  obtain ⟨ha, hx, hc, r3, top, pk⟩ := path
  have htop : TopMatch 3 r3 (root 3) := by
    show loNodeM r3 = loNodeM (root 3)
    rw [pk]
    unfold root htRoot
    rw [ht_top_tree]
    rfl
  have pull (l : Fin 4) (q : BitVec 256) (prec : LayerAudit h ss d l (e.ht l) q) (r : BitVec 256)
      (step : verifyHtLayer256F h d.pos.val l q (e.ht l) = some r) (m : TopMatch l r (root l)) :
      q = input l ∧ signHtLayerF h ss d.pos.val l (input l) = some (e.ht l, root l) :=
    ht_layer_extract h ss d.pos.val l (e.ht l) q (input l) r step m
      prec.clear prec.exposed prec.binding
  obtain ⟨ec, s3⟩ := pull 3 c a3 r3 top htop
  change c = root 2 at ec
  rw [ec] at hc
  obtain ⟨ex, s2⟩ := pull 2 x a2 (root 2) hc (TopMatch.of_eq _ rfl)
  change x = root 1 at ex
  rw [ex] at hx
  obtain ⟨ea, s1⟩ := pull 1 a a1 (root 1) hx (TopMatch.of_eq _ rfl)
  change a = root 0 at ea
  rw [ea] at ha
  obtain ⟨eb, s0⟩ := pull 0 b a0 (root 0) ha (TopMatch.of_eq _ rfl)
  obtain ⟨u0, u, r0, rHi, r5, rLo, rL⟩ := bgs_extract h ss d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5
    s.bgsLo s.bgsL audit.bgs eb
  refine ⟨hvt, u0, u, r0, rHi, r5, rLo, rL, fun l => ?_⟩
  fin_cases l
  · exact s0
  · exact s1
  · exact s2
  · exact s3

/-- **Gate-carry binding.** On an audited accepting signature whose `auth[3][7]` is cleared, the carried
bits equal the honest target, so the answer passes the signer's relabeled gate. -/
theorem gc_carry_eq_target (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accept : verifyStructF h (keygenF h sk) msg s = true)
    (audit : VerificationAudit h sk msg s) (gc : GcCleared s) :
    gcCarry h msg s = gcTgtF h (skSeedOf sk) (decipher h msg s).pos.val := by
  obtain ⟨_, _, _, _, _, _, _, _, layers⟩ := accepted_fields h sk msg s accept audit
  have l3 : signHtLayerF h (skSeedOf sk) (decipher h msg s).pos.val ⟨3, by decide⟩
      (htInput h (skSeedOf sk) (decipher h msg s) ⟨3, by decide⟩) =
      some ((effSig h msg s).ht ⟨3, by decide⟩, htRoot h (skSeedOf sk) (decipher h msg s) ⟨3, by decide⟩) :=
    layers ⟨3, by decide⟩
  have hauth := signHtLayerF_auth h (skSeedOf sk) (decipher h msg s).pos.val ⟨3, by decide⟩ _ _ _ l3
    gcIdx (by decide)
  change gcSplice ((s.ht ⟨3, by decide⟩).auth gcIdx) (gcCarry h msg s) = _ at hauth
  have hlt : gcCarry h msg s < 2 ^ GC_BITS := hmsgC16_lt _
  have ht := gcTarget_gcSplice _ _ gc hlt
  rw [hauth] at ht
  rw [gcTgtF_eq_auth _ _ _ (decipher h msg s).pos.isLt]
  exact ht.symm

theorem gc_accepted_of_audit (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accept : verifyStructF h (keygenF h sk) msg s = true)
    (audit : VerificationAudit h sk msg s) (gc : GcCleared s) :
    hmsgAcceptT (gcTgtF h (skSeedOf sk)) (h (reqHMsgFolded s.salt msg)) = true := by
  rw [hmsgAcceptT_iff]
  refine ⟨(verification_path h sk msg s accept).2.1, ?_⟩
  have he := gc_carry_eq_target h sk msg s accept audit gc
  unfold gcCarry at he
  rw [he, Nat.mod_eq_of_lt (gcTgtF_lt _ _ _)]
  rfl

theorem signing_of_extracted_fields (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accept : verifyStructF h (keygenF h sk) msg s = true)
    (audit : VerificationAudit h sk msg s) (gc : GcCleared s)
    (walkIdx : Nat)
    (saltEq : s.salt = foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx)
    (counter : findFtsCtrF h (gcTgtF h (skSeedOf sk)) (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) msg =
      some walkIdx) :
    signStructF h sk msg = some s := by
  let d := decipher h msg s
  let ss := skSeedOf sk
  let root := htRoot h ss d
  let input := htInput h ss d
  obtain ⟨hvt, u0, u, r0, rHi, r5, rLo, rL, layers⟩ := accepted_fields h sk msg s accept audit
  unfold signStructF
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [counter]
  dsimp only
  rw [← saltEq]
  have l0 := layers 0
  have l1 := layers 1
  have l2 := layers 2
  have l3 := layers 3
  change signHtLayerF h ss d.pos.val 0 (input 0) = some (s.ht 0, root 0) at l0
  change signHtLayerF h ss d.pos.val 1 (root 0) = some (s.ht 1, root 1) at l1
  change signHtLayerF h ss d.pos.val 2 (root 1) = some (s.ht 2, root 2) at l2
  change signHtLayerF h ss d.pos.val 3 (root 2) =
    some (gcSpliceTop (s.ht 3) (gcCarry h msg s), root 3) at l3
  change ((signHtLayerF h ss d.pos.val 0 (input 0)).bind fun p0 =>
    (signHtLayerF h ss d.pos.val 1 p0.2).bind fun p1 =>
      (signHtLayerF h ss d.pos.val 2 p1.2).bind fun p2 =>
        (signHtLayerF h ss d.pos.val 3 p2.2).bind fun p3 =>
          some ({
            salt := s.salt
            uPath0 := bgsSignUPath0F h ss (bgsTree d) d.uInit.val
            uPath := bgsSignUPathF h ss (bgsTree d) d.uInit.val
            bgs0 := honestBgs0 h ss d
            bgsHi := honestBgsHi h ss d
            bgs5 := honestBgs5 h ss d
            bgsLo := honestBgsLo h ss d
            bgsL := honestBgsL h ss d
            ht := fun l => match l with
              | ⟨0, _⟩ => p0.1
              | ⟨1, _⟩ => p1.1
              | ⟨2, _⟩ => p2.1
              | ⟨3, _⟩ => gcClearTop p3.1
            validTail := true } : Sig)) = some s
  rw [l0]; simp only [Option.bind]
  rw [l1]; simp only [Option.bind]
  rw [l2]; simp only [Option.bind]
  rw [l3]; simp only [Option.bind]
  have hct : gcClearTop (gcSpliceTop (s.ht 3) (gcCarry h msg s)) = s.ht 3 :=
    gcClearTop_gcSpliceTop _ _ gc
  rw [hct]
  have htEq : (fun l : Fin 4 => match l with
    | ⟨0, _⟩ => s.ht 0
    | ⟨1, _⟩ => s.ht 1
    | ⟨2, _⟩ => s.ht 2
    | ⟨3, _⟩ => s.ht 3) = s.ht := by
    funext l; fin_cases l <;> rfl
  cases s
  simp only [Sig.mk.injEq, Option.some.injEq] at hvt u0 u r0 rHi r5 rLo rL htEq ⊢
  exact ⟨trivial, u0.symm, u.symm, r0.symm, rHi.symm, r5.symm, rLo.symm, rL.symm, htEq, hvt.symm⟩

/-! ### Query-level exposure witnesses and bridge to `BgsCover.bgsCoveredList` -/

/-- The guard is used as the first chain input, or directly as the leaf input at its cap. -/
def GuardUse (tree : BitVec 64) (ri ow lf step : Nat) (x : NodeC) (q : Query) : Prop :=
  q = reqBgsGuard ri ow lf step tree x ∨
    (step = rowCap ri (rowDepth ri) ∧ ∃ child, q = reqBgsLeaf ri ow lf tree x child)

/-- The sibling edge is used as the first chain input, or directly in the merge at its cap. -/
def EdgeUse (tree : BitVec 64) (ri ow d idx step : Nat) (x : NodeC) (q : Query) : Prop :=
  q = reqBgsEdge ri ow d idx step tree x ∨
    (step = rowCap ri d ∧ ∃ other, q = mergeRequestC (w0BgsMerge ri ow d (idx / 2)) tree
      (ordered idx x other))

private theorem xor_one_div_two (i : Nat) : (i ^^^ 1) / 2 = i / 2 := by
  by_cases hp : i % 2 = 0
  · rw [sibling_even hp]; omega
  · rw [sibling_odd (by omega : i % 2 = 1)]; omega

private theorem ordered_swap (i : Nat) (a b : NodeC) :
    ordered i a b = ordered (i ^^^ 1) b a := by
  by_cases hp : i % 2 = 0
  · rw [sibling_even hp, ordered, ordered, if_pos hp, if_neg (by omega)]
  · rw [sibling_odd (by omega : i % 2 = 1), ordered, ordered, if_neg hp, if_pos (by omega)]

theorem bgs_levels4_edge_use (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (leafVal : NodeC)
    (d : Fin 4) :
    let k := 3 - d.val
    ∃ p ∈ bgsLevels4Checks h sk tree ri ow lf nextRoot digs edges leafVal,
      EdgeUse tree ri ow d.val ((lf / 2 ^ k) ^^^ 1) (rowCap ri d.val - digs d) (edges d) p.1 := by
  let kf : Fin 4 := ⟨3 - d.val, by omega⟩
  have hd : (⟨3 - kf.val, by omega⟩ : Fin 4) = d := Fin.ext (by dsimp [kf]; omega)
  have hdv : 3 - kf.val = d.val := by dsimp [kf]; omega
  let cap := rowCap ri d.val
  let e := digs d
  let i := lf / 2 ^ kf.val
  let sib := i ^^^ 1
  let raw := bgsSubtreeF h sk tree ri ow nextRoot kf.val
  let rs := chainRequest (w0BgsEdge ri ow d.val sib) tree
  let v := edges d
  let honest := chain h rs (raw sib) 0 (cap - e)
  let cur := bgsClimb4From h tree ri ow lf digs edges leafVal kf.val
  have add {p : Query × Query} (mem : p ∈ bgsLevelChecks4 h sk tree ri ow lf nextRoot digs edges cur kf) :
      p ∈ bgsLevels4Checks h sk tree ri ow lf nextRoot digs edges leafVal :=
    List.mem_flatMap.mpr ⟨kf, List.mem_finRange kf, mem⟩
  by_cases he : e = 0
  · let req := mergeRequestC (w0BgsMerge ri ow d.val (i / 2)) tree
    let pathEnd := chain h (chainRequest (w0BgsEdge ri ow d.val i) tree) cur 0 cap
    let honestPathEnd := chain h (chainRequest (w0BgsEdge ri ow d.val i) tree) (raw i) 0 cap
    let honestSibEnd := chain h rs (raw sib) 0 cap
    let p := (req (ordered i pathEnd (chain h rs v (cap - e) e)),
      req (ordered i honestPathEnd honestSibEnd))
    have hmem : p ∈ bgsLevelChecks4 h sk tree ri ow lf nextRoot digs edges cur kf := by
      unfold bgsLevelChecks4
      simp only [hdv, hd]
      exact List.mem_cons_self ..
    refine ⟨p, add hmem, Or.inr ⟨by omega, pathEnd, ?_⟩⟩
    dsimp only [p]
    rw [he, chain, ordered_swap, xor_one_div_two]
  · let p := (rs (cap - e) v, rs (cap - e) honest)
    have hmem : p ∈ bgsLevelChecks4 h sk tree ri ow lf nextRoot digs edges cur kf := by
      unfold bgsLevelChecks4
      simp only [hdv, hd]
      exact List.mem_cons_of_mem _ (List.mem_append_right _
        (chainChecks_first h rs v honest (cap - e) e (Nat.pos_of_ne_zero he)))
    exact ⟨p, add hmem, Or.inl rfl⟩

theorem bgs_round_guard_use5 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 5 → Nat) (sg : BgsRoundG4Sig) (child : NodeC) :
    ∃ p ∈ bgsRoundChecksG4 h sk tree ow lf nextRoot digs sg child,
      GuardUse tree 5 ow lf (capListG 4 - digs ⟨4, by decide⟩) sg.guard p.1 := by
  let e := digs ⟨4, by decide⟩
  let rg := chainRequest (w0BgsGuard 5 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 5 ow lf tree sk))
  let honest := chain h rg gSk 0 (capListG 4 - e)
  by_cases he : e = 0
  · let p := (reqBgsLeaf 5 ow lf tree (chain h rg sg.guard (capListG 4 - e) e) child,
      reqBgsLeaf 5 ow lf tree (chain h rg gSk 0 (capListG 4)) (nextRoot lf))
    refine ⟨p, List.mem_cons_self .., Or.inr ⟨?_, child, ?_⟩⟩
    · change capListG 4 - e = rowCap 5 (rowDepth 5)
      rw [he, Nat.sub_zero]; rfl
    · dsimp only [p]; rw [he]; rfl
  · let p := (rg (capListG 4 - e) sg.guard, rg (capListG 4 - e) honest)
    have mem := chainChecks_first h rg sg.guard honest (capListG 4 - e) e (Nat.pos_of_ne_zero he)
    exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ mem), Or.inl rfl⟩

theorem bgs_round_guard_use11 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sg : BgsRoundG3Sig) :
    ∃ p ∈ bgsRoundChecksG3 h sk tree ow lf digs sg,
      GuardUse tree 11 ow lf (capListL 3 - digs ⟨3, by decide⟩) sg.guard p.1 := by
  let e := digs ⟨3, by decide⟩
  let rg := chainRequest (w0BgsGuard 11 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 11 ow lf tree sk))
  let honest := chain h rg gSk 0 (capListL 3 - e)
  by_cases he : e = 0
  · let p := (reqBgsLeaf 11 ow lf tree (chain h rg sg.guard (capListL 3 - e) e) zeroNodeC,
      reqBgsLeaf 11 ow lf tree (chain h rg gSk 0 (capListL 3)) zeroNodeC)
    refine ⟨p, List.mem_cons_self .., Or.inr ⟨?_, zeroNodeC, ?_⟩⟩
    · change capListL 3 - e = rowCap 11 (rowDepth 11)
      rw [he, Nat.sub_zero]; rfl
    · dsimp only [p]; rw [he]; rfl
  · let p := (rg (capListL 3 - e) sg.guard, rg (capListL 3 - e) honest)
    have mem := chainChecks_first h rg sg.guard honest (capListL 3 - e) e (Nat.pos_of_ne_zero he)
    exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ mem), Or.inl rfl⟩

theorem bgs_round_edge_use11 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sg : BgsRoundG3Sig) (d : Fin 3) :
    let k := 2 - d.val
    ∃ p ∈ bgsRoundChecksG3 h sk tree ow lf digs sg,
      EdgeUse tree 11 ow d.val ((lf / 2 ^ k) ^^^ 1) (capListL d.val - digs ⟨d.val, by omega⟩)
        (sg.edges d) p.1 := by
  let kf : Fin 3 := ⟨2 - d.val, by omega⟩
  have hd : (⟨2 - kf.val, by omega⟩ : Fin 3) = d := Fin.ext (by dsimp [kf]; omega)
  have hdv : 2 - kf.val = d.val := by dsimp [kf]; omega
  let cap := capListL d.val
  let e := digs ⟨d.val, by omega⟩
  let i := lf / 2 ^ kf.val
  let sib := i ^^^ 1
  let raw := bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) kf.val
  let rs := chainRequest (w0BgsEdge 11 ow d.val sib) tree
  let v := sg.edges d
  let honest := chain h rs (raw sib) 0 (cap - e)
  let gDig := digs ⟨3, by decide⟩
  let leafVal := loNodeC (h (reqBgsLeaf 11 ow lf tree
    (chain h (chainRequest (w0BgsGuard 11 ow lf) tree) sg.guard (capListL 3 - gDig) gDig) zeroNodeC))
  let cur := bgsClimb3From h tree ow lf (fun j => digs ⟨j.val, by omega⟩) sg.edges leafVal kf.val
  have add {p : Query × Query}
      (mem : p ∈ bgsLevelChecks3 h sk tree ow lf (fun j => digs ⟨j.val, by omega⟩) sg.edges cur kf) :
      p ∈ bgsRoundChecksG3 h sk tree ow lf digs sg :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨kf, List.mem_finRange kf, mem⟩))
  by_cases he : e = 0
  · let req := mergeRequestC (w0BgsMerge 11 ow d.val (i / 2)) tree
    let pathEnd := chain h (chainRequest (w0BgsEdge 11 ow d.val i) tree) cur 0 cap
    let honestPathEnd := chain h (chainRequest (w0BgsEdge 11 ow d.val i) tree) (raw i) 0 cap
    let honestSibEnd := chain h rs (raw sib) 0 cap
    let p := (req (ordered i pathEnd (chain h rs v (cap - e) e)),
      req (ordered i honestPathEnd honestSibEnd))
    have hmem : p ∈ bgsLevelChecks3 h sk tree ow lf (fun j => digs ⟨j.val, by omega⟩) sg.edges cur kf := by
      unfold bgsLevelChecks3
      simp only [hdv, hd]
      exact List.mem_cons_self ..
    refine ⟨p, add hmem, Or.inr ⟨?_, pathEnd, ?_⟩⟩
    · change capListL d.val - e = rowCap 11 d.val
      rw [he, Nat.sub_zero]; rfl
    · dsimp only [p]
      rw [he, chain, ordered_swap, xor_one_div_two]
  · let p := (rs (cap - e) v, rs (cap - e) honest)
    have hmem : p ∈ bgsLevelChecks3 h sk tree ow lf (fun j => digs ⟨j.val, by omega⟩) sg.edges cur kf := by
      unfold bgsLevelChecks3
      simp only [hdv, hd]
      exact List.mem_cons_of_mem _ (List.mem_append_right _
        (chainChecks_first h rs v honest (cap - e) e (Nat.pos_of_ne_zero he)))
    exact ⟨p, add hmem, Or.inl rfl⟩

theorem wots_chain_use (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim : BitVec 256) (c : Fin (htL l))
    (short : let dig := wotsDigestNode h l (htLeafIdx t l) s.ctr.toNat (htTreeAddr t l) claim
      extractDigitC l dig.1 dig.2 c < htW l - 1) :
    let lf := htLeafIdx t l
    let tree := htTreeAddr t l
    let dig := wotsDigestNode h l lf s.ctr.toNat tree claim
    let step := extractDigitC l dig.1 dig.2 c
    ∃ p ∈ htLayerChecks h sk t l s claim,
      p.1 = reqWotsStep l.val lf c.val step tree (s.wots c) := by
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let dig := wotsDigestNode h l lf s.ctr.toNat tree claim
  let step := extractDigitC l dig.1 dig.2 c
  let req := chainRequest (w0WotsStep l.val lf c.val) tree
  let canon := chainNode h sk l lf tree c step
  have hs : 0 < htW l - 1 - step := Nat.sub_pos_of_lt short
  have mem := chainChecks_first h req (s.wots c) canon step (htW l - 1 - step) hs
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c, List.mem_finRange c, mem⟩)), rfl⟩

/-! ### BGS Exposure Audit -> `BgsCover.bgsCoveredList` -/

def SameOwner (cand src : HMsgDecoded) (ri : Fin BGS_ROUNDS) : Prop :=
  src.pos = cand.pos ∧ bgsOwner src ri = bgsOwner cand ri

def GuardExposure5 (hist : List HMsgDecoded) (cand : HMsgDecoded) (step : Nat) : Prop :=
  ∃ src ∈ hist, SameOwner cand src ⟨5, by decide⟩ ∧
    src.edges11 ⟨5, by decide⟩ = cand.edges11 ⟨5, by decide⟩ ∧
    capListG 4 - rgDigit src.rkG5 ⟨4, by decide⟩ ≤ step

def GuardExposure11 (hist : List HMsgDecoded) (cand : HMsgDecoded) (step : Nat) : Prop :=
  ∃ src ∈ hist, SameOwner cand src ⟨11, by decide⟩ ∧
    src.edge11 = cand.edge11 ∧
    capListL 3 - rlDigit src.rkL ⟨3, by decide⟩ ≤ step

def EdgeExposure5 (hist : List HMsgDecoded) (cand : HMsgDecoded) (d : Fin 4) (step : Nat) : Prop :=
  ∃ src ∈ hist, SameOwner cand src ⟨5, by decide⟩ ∧
    let shift := 2 ^ (3 - d.val)
    ((src.edges11 ⟨5, by decide⟩).val / shift = (cand.edges11 ⟨5, by decide⟩).val / shift ∧
      capListG d.val - rgDigit src.rkG5 ⟨d.val, by omega⟩ ≤ step) ∨
    (src.edges11 ⟨5, by decide⟩).val / shift = ((cand.edges11 ⟨5, by decide⟩).val / shift) ^^^ 1

def EdgeExposure11 (hist : List HMsgDecoded) (cand : HMsgDecoded) (d : Fin 3) (step : Nat) : Prop :=
  ∃ src ∈ hist, SameOwner cand src ⟨11, by decide⟩ ∧
    let shift := 2 ^ (2 - d.val)
    (src.edge11.val / shift = cand.edge11.val / shift ∧
      capListL d.val - rlDigit src.rkL ⟨d.val, by omega⟩ ≤ step) ∨
    src.edge11.val / shift = (cand.edge11.val / shift) ^^^ 1

def EdgeExposureGL (hist : List HMsgDecoded) (cand : HMsgDecoded)
    (r : Fin 11) (hr5 : r.val ≠ 5) (d : Fin 4) (step : Nat) : Prop :=
  let r12 : Fin BGS_ROUNDS := ⟨r.val, by unfold BGS_ROUNDS; omega⟩
  let rNext : Fin BGS_ROUNDS := ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩
  (∃ src ∈ hist, SameOwner cand src r12 ∧
    (inSibBlock d (cand.edges11 r) (src.edges11 r) ∨
      (inSameSubtree d (cand.edges11 r) (src.edges11 r) ∧
        rowCap r.val d.val - bgsWordGL src r hr5 d ≤ step))) ∨
  (∀ x : Fin 16, inSibBlock d (cand.edges11 r) x →
    KnownList hist cand.pos rNext ((bgsOwner cand r12).shift x))

/-- The sibling edge field in `s` for guardless round `r : Fin 11` (`r ≠ 5`), depth `d : Fin 4`. -/
def sigEdgeGL (s : Sig) (r : Fin 11) (_hr5 : r.val ≠ 5) (d : Fin 4) : NodeC :=
  if r.val = 0 then s.bgs0 d
  else if h : r.val < 5 then s.bgsHi ⟨r.val - 1, by omega⟩ d
  else s.bgsLo ⟨r.val - 6, by omega⟩ d

structure BgsExposureAudit (h : Hash) (sk : Node) (hist : List HMsgDecoded)
    (cand : HMsgDecoded) (s : Sig) : Prop where
  guard5 : ∀ p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL,
    let step := capListG 4 - rgDigit cand.rkG5 ⟨4, by decide⟩
    GuardUse (bgsTree cand) 5 (bgsOwner cand ⟨5, by decide⟩).addr
      (cand.edges11 ⟨5, by decide⟩).val step s.bgs5.guard p.1 →
      GuardExposure5 hist cand step
  edge5 : ∀ (d : Fin 4) (p : Query × Query),
    p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL →
    let step := capListG d.val - rgDigit cand.rkG5 ⟨d.val, by omega⟩
    EdgeUse (bgsTree cand) 5 (bgsOwner cand ⟨5, by decide⟩).addr d.val
      (((cand.edges11 ⟨5, by decide⟩).val / 2 ^ (3 - d.val)) ^^^ 1) step (s.bgs5.edges d) p.1 →
      EdgeExposure5 hist cand d step
  guard11 : ∀ p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL,
    let step := capListL 3 - rlDigit cand.rkL ⟨3, by decide⟩
    GuardUse (bgsTree cand) 11 (bgsOwner cand ⟨11, by decide⟩).addr
      cand.edge11.val step s.bgsL.guard p.1 →
      GuardExposure11 hist cand step
  edge11 : ∀ (d : Fin 3) (p : Query × Query),
    p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL →
    let step := capListL d.val - rlDigit cand.rkL ⟨d.val, by omega⟩
    EdgeUse (bgsTree cand) 11 (bgsOwner cand ⟨11, by decide⟩).addr d.val
      ((cand.edge11.val / 2 ^ (2 - d.val)) ^^^ 1) step (s.bgsL.edges d) p.1 →
      EdgeExposure11 hist cand d step
  edgeGL : ∀ (r : Fin 11) (hr5 : r.val ≠ 5) (d : Fin 4) (p : Query × Query),
    p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL →
    let ow := (bgsOwner cand ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr
    let step := rowCap r.val d.val - bgsWordGL cand r hr5 d
    EdgeUse (bgsTree cand) r.val ow d.val
      (((cand.edges11 r).val / 2 ^ (3 - d.val)) ^^^ 1) step (sigEdgeGL s r hr5 d) p.1 →
      EdgeExposureGL hist cand r hr5 d step

theorem bgs_covered_of_exposures (h : Hash) (sk : Node) (hist : List HMsgDecoded)
    (cand : HMsgDecoded) (s : Sig) (audit : BgsExposureAudit h sk hist cand s) :
    bgsCoveredList hist cand := by
  let tree := bgsTree cand
  let st := bgsVerifyState h cand s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
  refine ⟨?_, ?_, ?_⟩
  · -- Guarded round 5 (`shapeG`)
    intro j
    let ow5 := (bgsOwner cand ⟨5, by decide⟩).addr
    let next5 := fun x => bgsRoundRootC h sk tree 5 ((ow5 % 16) * 16 + x)
    have ext5 {p : Query × Query}
        (hp : p ∈ bgsRoundChecksG4 h sk tree ow5 (cand.edges11 ⟨5, by decide⟩).val next5
          (rgDigit cand.rkG5) s.bgs5 (st 5)) :
        p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL := by
      unfold bgsChecks
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))
    by_cases hj : j.val = 4
    · have hjEq : j = ⟨4, by decide⟩ := Fin.ext hj
      obtain ⟨p, hp, huse⟩ := bgs_round_guard_use5 h sk tree ow5 (cand.edges11 ⟨5, by decide⟩).val
        next5 (rgDigit cand.rkG5) s.bgs5 (st 5)
      obtain ⟨src, hsrc, hso, hlf, hle⟩ := audit.guard5 p (ext5 hp) huse
      refine ⟨src, hsrc, hso.1, hso.2, ?_⟩
      unfold priorMeets
      simp only [shapeG, hj, ↓reduceIte, hjEq]
      have hcap : rgDigit cand.rkG5 ⟨4, by decide⟩ ≤ capListG 4 := by
        simpa [capListG, rgCaps] using rgDigit_le cand.rkG5 ⟨4, by decide⟩
      have hle' : rgDigit cand.rkG5 ⟨4, by decide⟩ ≤ rgDigit src.rkG5 ⟨4, by decide⟩ := by omega
      rw [rgDigit_eq, rgDigit_eq] at hle'
      exact ⟨hlf, hle'⟩
    · have hjlt : j.val < 4 := by have h := j.isLt; change j.val < 5 at h; omega
      let d : Fin 4 := ⟨j.val, hjlt⟩
      have hjEq : (⟨d.val, by omega⟩ : Fin 5) = j := Fin.ext rfl
      have extLv {p : Query × Query}
          (hp : p ∈ bgsLevels4Checks h sk tree 5 ow5 (cand.edges11 ⟨5, by decide⟩).val next5
            (fun d => rgDigit cand.rkG5 ⟨d.val, by omega⟩) s.bgs5.edges
            (loNodeC (h (reqBgsLeaf 5 ow5 (cand.edges11 ⟨5, by decide⟩).val tree
              (chain h (chainRequest (w0BgsGuard 5 ow5 (cand.edges11 ⟨5, by decide⟩).val) tree)
                s.bgs5.guard (capListG 4 - rgDigit cand.rkG5 ⟨4, by decide⟩) (rgDigit cand.rkG5 ⟨4, by decide⟩))
              (st 5))))) :
          p ∈ bgsRoundChecksG4 h sk tree ow5 (cand.edges11 ⟨5, by decide⟩).val next5
            (rgDigit cand.rkG5) s.bgs5 (st 5) :=
        List.mem_cons_of_mem _ (List.mem_append_right _ hp)
      obtain ⟨p, hp, huse⟩ := bgs_levels4_edge_use h sk tree 5 ow5 (cand.edges11 ⟨5, by decide⟩).val
        next5 (fun d => rgDigit cand.rkG5 ⟨d.val, by omega⟩) s.bgs5.edges _ d
      obtain ⟨src, hsrc, hso, hedge⟩ := audit.edge5 d p (ext5 (extLv hp)) huse
      refine ⟨src, hsrc, hso.1, hso.2, ?_⟩
      unfold priorMeets pathChild
      simp only [shapeG, hj, ↓reduceIte]
      rcases hedge with ⟨hsame, hle⟩ | hsib
      · right
        have hcap : rgDigit cand.rkG5 ⟨d.val, by omega⟩ ≤ capListG d.val := by
          have hall : ∀ x : Fin 4, rgDigit cand.rkG5 ⟨x.val, by omega⟩ ≤ capListG x.val := fun x => by
            fin_cases x <;> simpa [capListG, rgCaps] using rgDigit_le cand.rkG5 _
          exact hall d
        have hle' : rgDigit cand.rkG5 j ≤ rgDigit src.rkG5 j := by rw [← hjEq]; omega
        rw [rgDigit_eq, rgDigit_eq] at hle'
        exact ⟨by simpa [shapeG, d] using hsame, hle'⟩
      · left; simpa [shapeG, d] using hsib
  · -- Guarded terminal round 11 (`shapeL`)
    intro j
    let ow11 := (bgsOwner cand ⟨11, by decide⟩).addr
    have ext11 {p : Query × Query}
        (hp : p ∈ bgsRoundChecksG3 h sk tree ow11 cand.edge11.val (rlDigit cand.rkL) s.bgsL) :
        p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL := by
      unfold bgsChecks
      exact List.mem_append_right _ hp
    by_cases hj : j.val = 3
    · have hjEq : j = ⟨3, by decide⟩ := Fin.ext hj
      obtain ⟨p, hp, huse⟩ := bgs_round_guard_use11 h sk tree ow11 cand.edge11.val (rlDigit cand.rkL) s.bgsL
      obtain ⟨src, hsrc, hso, hlf, hle⟩ := audit.guard11 p (ext11 hp) huse
      refine ⟨src, hsrc, hso.1, hso.2, ?_⟩
      unfold priorMeets
      simp only [shapeL, ↓reduceIte, hjEq]
      have hcap : rlDigit cand.rkL ⟨3, by decide⟩ ≤ capListL 3 := by
        simpa [capListL, rlCaps] using rlDigit_le cand.rkL ⟨3, by decide⟩
      have hle' : rlDigit cand.rkL ⟨3, by decide⟩ ≤ rlDigit src.rkL ⟨3, by decide⟩ := by omega
      rw [rlDigit_eq, rlDigit_eq] at hle'
      exact ⟨hlf, hle'⟩
    · have hjlt : j.val < 3 := by have h := j.isLt; change j.val < 4 at h; omega
      let d : Fin 3 := ⟨j.val, hjlt⟩
      have hjEq : (⟨d.val, by omega⟩ : Fin 4) = j := Fin.ext rfl
      obtain ⟨p, hp, huse⟩ := bgs_round_edge_use11 h sk tree ow11 cand.edge11.val (rlDigit cand.rkL) s.bgsL d
      obtain ⟨src, hsrc, hso, hedge⟩ := audit.edge11 d p (ext11 hp) huse
      refine ⟨src, hsrc, hso.1, hso.2, ?_⟩
      unfold priorMeets pathChild
      simp only [shapeL, hj, ↓reduceIte]
      rcases hedge with ⟨hsame, hle⟩ | hsib
      · right
        have hcap : rlDigit cand.rkL ⟨d.val, by omega⟩ ≤ capListL d.val := by
          have hall : ∀ x : Fin 3, rlDigit cand.rkL ⟨x.val, by omega⟩ ≤ capListL x.val := fun x => by
            fin_cases x <;> simpa [capListL, rlCaps] using rlDigit_le cand.rkL _
          exact hall d
        have hle' : rlDigit cand.rkL j ≤ rlDigit src.rkL j := by rw [← hjEq]; omega
        rw [rlDigit_eq, rlDigit_eq] at hle'
        exact ⟨by simpa [shapeL, d] using hsame, hle'⟩
      · left; simpa [shapeL, d] using hsib
  · -- Guardless rounds `r ∈ {0..4, 6..10}`
    intro r hr5 d
    have hGL_edge : EdgeExposureGL hist cand r hr5 d (rowCap r.val d.val - bgsWordGL cand r hr5 d) := by
      by_cases hr0 : r.val = 0
      · have hrEq : r = ⟨0, by decide⟩ := Fin.ext hr0
        subst hrEq
        have hw : bgsWordGL cand ⟨0, by decide⟩ hr5 = r0Digit cand.rk0 := by
          funext j; simp [bgsWordGL, r0Digit_eq]
        obtain ⟨p, hp, huse⟩ := bgs_levels4_edge_use h sk tree 0 cand.uInit.val
          (cand.edges11 ⟨0, by decide⟩).val
          (fun lf => bgsRoundRootC h sk tree 10 ((cand.uInit.val % 16) * 16 + lf))
          (r0Digit cand.rk0) s.bgs0 _ d
        have hpMem : p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL := by
          unfold bgsChecks
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))))
        have huse' : EdgeUse tree 0 (bgsOwner cand ⟨0, by decide⟩).addr d.val
            (((cand.edges11 ⟨0, by decide⟩).val / 2 ^ (3 - d.val)) ^^^ 1)
            (rowCap 0 d.val - bgsWordGL cand ⟨0, by decide⟩ hr5 d)
            (sigEdgeGL s ⟨0, by decide⟩ hr5 d) p.1 := by
          simpa only [bgsOwner_zero, initOwner_addr, hw, sigEdgeGL, ↓reduceIte] using huse
        exact audit.edgeGL ⟨0, by decide⟩ hr5 d p hpMem huse'
      · by_cases hrlt5 : r.val < 5
        · let rf : Fin 4 := ⟨r.val - 1, by omega⟩
          have hrEq : r.val = rf.val + 1 := by dsimp [rf]; omega
          have hw : bgsWordGL cand r hr5 = rglDigit (cand.rkGL ⟨rf.val, by omega⟩) := by
            funext j; simp [bgsWordGL, hr0, hrlt5, rglDigit_eq, rf]
          let ow := (bgsOwner cand ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr
          let lf := (cand.edges11 r).val
          let nextFn := fun x => bgsRoundRootC h sk tree (9 - rf.val) ((ow % 16) * 16 + x)
          obtain ⟨p, hp, huse⟩ := bgs_levels4_edge_use h sk tree r.val ow lf nextFn
            (rglDigit (cand.rkGL ⟨rf.val, by omega⟩)) (s.bgsHi rf) _ d
          have hpMem : p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL := by
            unfold bgsChecks
            apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
            apply List.mem_append_right
            refine List.mem_flatMap.mpr ⟨rf, List.mem_finRange rf, ?_⟩
            unfold bgsRoundChecksGL4
            have hrf1 : (⟨rf.val + 1, by omega⟩ : Fin 11) = r := Fin.ext hrEq.symm
            simpa only [← hrEq, hrf1, ow, lf, nextFn] using List.mem_cons_of_mem _ hp
          have huse' : EdgeUse tree r.val ow d.val
              (((cand.edges11 r).val / 2 ^ (3 - d.val)) ^^^ 1)
              (rowCap r.val d.val - bgsWordGL cand r hr5 d)
              (sigEdgeGL s r hr5 d) p.1 := by
            simpa only [hw, sigEdgeGL, hr0, hrlt5, ↓reduceIte, ↓reduceDIte, rf] using huse
          exact audit.edgeGL r hr5 d p hpMem huse'
        · let rf : Fin 5 := ⟨r.val - 6, by omega⟩
          have hrEq : r.val = rf.val + 6 := by dsimp [rf]; omega
          have h4rf : 4 + rf.val = r.val - 2 := by dsimp [rf]; omega
          have hw : bgsWordGL cand r hr5 = rglDigit (cand.rkGL ⟨4 + rf.val, by omega⟩) := by
            funext j; simp [bgsWordGL, hr0, hrlt5, rglDigit_eq, h4rf]
          let ow := (bgsOwner cand ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr
          let lf := (cand.edges11 r).val
          let nextFn := fun x => bgsRoundRootC h sk tree (4 - rf.val) ((ow % 16) * 16 + x)
          obtain ⟨p, hp, huse⟩ := bgs_levels4_edge_use h sk tree r.val ow lf nextFn
            (rglDigit (cand.rkGL ⟨4 + rf.val, by omega⟩)) (s.bgsLo rf) _ d
          have hpMem : p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL := by
            unfold bgsChecks
            apply List.mem_append_left; apply List.mem_append_right
            refine List.mem_flatMap.mpr ⟨rf, List.mem_finRange rf, ?_⟩
            unfold bgsRoundChecksGL4
            have hrf6 : (⟨rf.val + 6, by omega⟩ : Fin 11) = r := Fin.ext hrEq.symm
            simpa only [← hrEq, hrf6, ow, lf, nextFn] using List.mem_cons_of_mem _ hp
          have huse' : EdgeUse tree r.val ow d.val
              (((cand.edges11 r).val / 2 ^ (3 - d.val)) ^^^ 1)
              (rowCap r.val d.val - bgsWordGL cand r hr5 d)
              (sigEdgeGL s r hr5 d) p.1 := by
            simpa only [hw, sigEdgeGL, hr0, hrlt5, ↓reduceIte, ↓reduceDIte, rf] using huse
          exact audit.edgeGL r hr5 d p hpMem huse'
    rcases hGL_edge with ⟨src, hsrc, hso, hm⟩ | hbu
    · left
      refine ⟨src, hsrc, hso.1, hso.2, ?_⟩
      rcases hm with hsib | ⟨hsame, hle⟩
      · exact Or.inl hsib
      · right
        have hcap : bgsWordGL cand r hr5 d ≤ rowCap r.val d.val := by
          have hrc : rowCap r.val d.val = if r.val = 0 then capList0 d.val else capListGL d.val := by
            unfold rowCap
            simp [hr5, show r.val ≠ 11 by omega]
          rw [hrc]; unfold bgsWordGL
          split_ifs with h0 hlt5
          · have := r0Digit_le cand.rk0 d; rw [r0Digit_eq] at this
            fin_cases d <;> simpa [capList0, r0Caps] using this
          · have := rglDigit_le (cand.rkGL ⟨r.val - 1, by omega⟩) d; rw [rglDigit_eq] at this
            fin_cases d <;> simpa [capListGL, rglCaps] using this
          · have := rglDigit_le (cand.rkGL ⟨r.val - 2, by omega⟩) d; rw [rglDigit_eq] at this
            fin_cases d <;> simpa [capListGL, rglCaps] using this
        exact ⟨hsame, by omega⟩
    · exact Or.inr hbu

end ShrincsGolfCandidate.F5_2871.Extraction
