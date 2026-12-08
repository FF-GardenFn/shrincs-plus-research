import ShrincsGolfCandidate.M167_2832.SchemeCorrect
import ShrincsGolfCandidate.M167_2832.OccOwner

/-!
# `M167_2832` Circuit DAG, Site Reductions, and Planted Assignment (`SecCircuit.lean`)

Bit-exact circuit address space (`WotsLeaf`, `Seed`, `Site`, `Label`), DAG `parents`,
strict topological `labelDepth`, per-site label reduction `siteRed`, canonical `siteQuery`,
planted values (`CircuitVals`), `matchesSite`, and finiteness of `WotsLeaf`, `Seed`, `Site`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecCircuit

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccOwner

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. Basic Parameter Bounds & Bit-Layout Arithmetic -/

/-- WOTS+C search vector length (`2^22`, strictly above max `htMaxCtr 3 = 2,721,772`). -/
def M_WOTS : Nat := 2 ^ 22

def htSearchCap (mWots l : Nat) : Nat := min mWots (htMaxCtr l)

theorem htSearchCap_le (mWots l : Nat) : htSearchCap mWots l ≤ mWots := Nat.min_le_left _ _

theorem htSearchCap_M_WOTS {l : Nat} (hl : l < D_LAYERS) : htSearchCap M_WOTS l = htMaxCtr l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem M_WOTS_le_pow24 : M_WOTS ≤ 2 ^ 24 := by decide

/-- Number of owners in BGS round `ri` (`16` at round `0`, `256` at rounds `1..11`). -/
def bgsNumOwners (ri : Nat) : Nat := if ri = 0 then 16 else 256

theorem bgsNumOwners_le_256 (ri : Nat) : bgsNumOwners ri ≤ 256 := by
  unfold bgsNumOwners; split_ifs <;> decide

theorem bgsRoundL_pos (ri : Nat) : 0 < bgsRoundL ri := by
  unfold bgsRoundL; split_ifs <;> decide

theorem bgsRoundL_le_4 (ri : Nat) : bgsRoundL ri ≤ 4 := by
  unfold bgsRoundL; split_ifs <;> decide

theorem bgsRoundCap_pos {ri d : Nat} (hd : d < bgsRoundL ri) : 0 < bgsRoundCap ri d := by
  by_cases h0 : ri = 0
  · subst h0; simp only [bgsRoundL, bgsRoundCap] at hd ⊢
    rcases d with _ | _ | _ | _ | n <;> first | decide | (simp at hd; omega)
  · by_cases h11 : ri = 11
    · subst h11; simp only [bgsRoundL, bgsRoundCap] at hd ⊢
      rcases d with _ | _ | n <;> first | decide | (simp at hd)
    · simp only [bgsRoundL, bgsRoundCap, h0, h11, ↓reduceIte] at hd ⊢
      rcases d with _ | _ | _ | _ | n <;> first | decide | omega

theorem bgsRoundCap_le_16 {ri d : Nat} (hd : d < bgsRoundL ri) : bgsRoundCap ri d ≤ 16 := by
  by_cases h0 : ri = 0
  · subst h0; simp only [bgsRoundL, bgsRoundCap] at hd ⊢
    rcases d with _ | _ | _ | _ | n <;> first | decide | (simp at hd; omega)
  · by_cases h11 : ri = 11
    · subst h11; simp only [bgsRoundL, bgsRoundCap] at hd ⊢
      rcases d with _ | _ | n <;> first | decide | (simp at hd)
    · simp only [bgsRoundL, bgsRoundCap, h0, h11, ↓reduceIte] at hd ⊢
      rcases d with _ | _ | _ | _ | n <;> first | decide | omega

theorem htHeight_pos (l : Nat) : 0 < htHeight l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htHeight]

theorem htHeight_le_ten (l : Nat) : htHeight l ≤ 10 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htHeight]

theorem htL_pos (l : Nat) : 0 < htL l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

theorem one_lt_htL (l : Nat) : 1 < htL l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

theorem htL_le_22 (l : Nat) : htL l ≤ 22 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

theorem htW_sub_one_le_53 (l : Nat) : htW l - 1 ≤ 53 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htW]

theorem htTreeBits_le_28 (l : Nat) : htTreeBits l ≤ 28 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htTreeBits]

def htLeafArity (l leaf : Nat) : Nat := if leaf < htN l then htL l else 2

theorem htLeafArity_le_htL (l leaf : Nat) : htLeafArity l leaf ≤ htL l := by
  unfold htLeafArity; split_ifs
  · exact le_rfl
  · rcases l with _ | _ | _ | _ | n <;> simp [htL]

theorem htBitOffset_add_height_add_treeBits {l : Nat} (hl : l < D_LAYERS) :
    htBitOffset l + htHeight l + htTreeBits l = H_TOTAL := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem htBitOffset_succ {l : Nat} (hl : l < 3) :
    htBitOffset (l + 1) = htBitOffset l + htHeight l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

theorem htTreeBits_eq_add {l : Nat} (hl : l < 3) :
    htTreeBits l = htHeight (l + 1) + htTreeBits (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

theorem htTree_lt_pow {l : Nat} (hl : l < D_LAYERS) {pos : Nat} (hpos : pos < 2 ^ H_TOTAL) :
    htTree l pos < 2 ^ htTreeBits l := by
  unfold htTree
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, htBitOffset_add_height_add_treeBits hl]
  exact hpos

theorem htLeaf_lt_pow (l pos : Nat) : htLeaf l pos < 2 ^ htHeight l :=
  Nat.mod_lt _ (by positivity)

theorem htTree_zero_mul_add_leaf (pos : Nat) :
    htTree 0 pos * 2 ^ htHeight 0 + htLeaf 0 pos = pos := by
  simp only [htTree, htLeaf, htBitOffset, Nat.zero_add, pow_zero, Nat.div_one]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod pos (2 ^ htHeight 0)

theorem htTree_succ_mul_add_leaf {l : Nat} (hl : l < 3) (pos : Nat) :
    htTree (l + 1) pos * 2 ^ htHeight (l + 1) + htLeaf (l + 1) pos = htTree l pos := by
  simp only [htTree, htLeaf, htBitOffset_succ hl]
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm]
  exact Nat.div_add_mod _ _

/-- Bit-0 sibling index `i ^^^ 1`. -/
def siblingIdx (i : Nat) : Nat := i ^^^ 1

theorem siblingIdx_eq_ite (i : Nat) :
    siblingIdx i = if i % 2 = 0 then i + 1 else i - 1 := by
  unfold siblingIdx
  have h1bit : ∀ k : Nat, (1 : Nat).testBit (k + 1) = false := fun k =>
    Nat.testBit_lt_two_pow (by
      have : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_left 2 (by positivity)
      omega)
  have hm : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hm with h0 | h1
  · rw [if_pos h0]
    have hi : i = 2 * (i / 2) := by omega
    conv_lhs => rw [hi]
    have hx : (2 * (i / 2)) ^^^ 1 = 2 * (i / 2) + 1 := by
      apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
        rw [Nat.testBit_xor, h1bit k, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
        rw [show 2 * (i / 2) / 2 = i / 2 by omega, show (2 * (i / 2) + 1) / 2 = i / 2 by omega]
    rw [hx, ← hi]
  · rw [if_neg (by omega)]
    have hi : i = 2 * (i / 2) + 1 := by omega
    conv_lhs => rw [hi]
    have hx : (2 * (i / 2) + 1) ^^^ 1 = 2 * (i / 2) := by
      apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
        rw [Nat.testBit_xor, h1bit k, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
        rw [show 2 * (i / 2) / 2 = i / 2 by omega, show (2 * (i / 2) + 1) / 2 = i / 2 by omega]
    rw [hx]; omega

theorem siblingIdx_lt_pow {h i : Nat} (hh : 0 < h) (hi : i < 2 ^ h) :
    siblingIdx i < 2 ^ h := by
  rw [siblingIdx_eq_ite]
  have heven : 2 ∣ 2 ^ h := dvd_pow_self 2 (by omega)
  split_ifs <;> omega

theorem siblingIdx_div_two (i : Nat) : siblingIdx i / 2 = i / 2 := by
  rw [siblingIdx_eq_ite]; split_ifs <;> omega

theorem siblingIdx_invol (i : Nat) : siblingIdx (siblingIdx i) = i := by
  rw [siblingIdx_eq_ite, siblingIdx_eq_ite]; split_ifs <;> omega

theorem siblingIdx_ne (i : Nat) : siblingIdx i ≠ i := by
  rw [siblingIdx_eq_ite]; split_ifs <;> omega

/-! ### 2. Circuit Address Types (`WotsLeaf`, `Seed`, `Site`, `Label`) -/

structure WotsLeaf where
  l    : Fin D_LAYERS
  tree : Fin (2 ^ htTreeBits l.val)
  leaf : Fin (2 ^ htHeight l.val)
  deriving DecidableEq

def wotsLeafOfPos (l : Fin D_LAYERS) (pos : Fin (2 ^ H_TOTAL)) : WotsLeaf :=
  ⟨l, ⟨htTree l.val pos.val, htTree_lt_pow l.isLt pos.isLt⟩,
      ⟨htLeaf l.val pos.val, htLeaf_lt_pow l.val pos.val⟩⟩

def htPosToFin (p : HTPos) : Fin (2 ^ H_TOTAL) :=
  ⟨htPosToNat p, htPosToNat_lt p⟩

theorem htPosToFin_inj {p q : HTPos} (h : htPosToFin p = htPosToFin q) : p = q := by
  have hv := congrArg Fin.val h
  rcases p with ⟨a0, a1, a2, a3⟩; rcases q with ⟨b0, b1, b2, b3⟩
  have ha0 : a0.val < 992 := a0.isLt; have ha1 : a1.val < 992 := a1.isLt
  have ha2 : a2.val < 512 := a2.isLt; have ha3 : a3.val < 416 := a3.isLt
  have hb0 : b0.val < 992 := b0.isLt; have hb1 : b1.val < 992 := b1.isLt
  have hb2 : b2.val < 512 := b2.isLt; have hb3 : b3.val < 416 := b3.isLt
  simp only [htPosToFin, htPosToNat] at hv
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
    (dsimp only; omega)

inductive Seed where
  | bgs11 (pos : Fin (2 ^ H_TOTAL)) (owner : Fin 256) (leaf : Fin 4)
  | ht (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
       (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val))
  deriving DecidableEq

inductive Site where
  | bgsLeaf11 (pos : Fin (2 ^ H_TOTAL)) (owner : Fin 256) (leaf : Fin 4) (step : Fin (capL 2))
  | bgsLeafGL (pos : Fin (2 ^ H_TOTAL)) (layer : Fin 11)
      (owner : Fin (bgsNumOwners layer.val)) (leaf : Fin 16)
  | bgsEdge (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_ROUNDS)
      (owner : Fin (bgsNumOwners layer.val)) (depth : Fin (bgsRoundL layer.val))
      (nodeIdx : Fin (2 ^ (depth.val + 1))) (step : Fin (bgsRoundCap layer.val depth.val))
  | bgsNode (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_ROUNDS)
      (owner : Fin (bgsNumOwners layer.val)) (depth : Fin (bgsRoundL layer.val))
      (idx : Fin (2 ^ depth.val))
  | bgsMerkle (pos : Fin (2 ^ H_TOTAL)) (h : Fin (BGS_U_LOG - 1))
      (idx : Fin (2 ^ (BGS_U_LOG - 1 - h.val)))
  | htF (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
      (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) (step : Fin (htW l.val - 1))
  | htLeaf (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
      (leaf : Fin (2 ^ htHeight l.val))
  | htH (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
      (h : Fin (htHeight l.val)) (idx : Fin (2 ^ (htHeight l.val - 1 - h.val)))
  deriving DecidableEq

abbrev Label := Seed ⊕ Site

/-! ### 3. Canonical Site Constructors & DAG `parents` -/

def bgsOwnerRootSite (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_ROUNDS)
    (owner : Fin (bgsNumOwners layer.val)) : Site :=
  .bgsNode pos layer owner ⟨0, bgsRoundL_pos layer.val⟩ ⟨0, by simp⟩

def topRootSite : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨0, by decide⟩

def l3Top0Site : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨0, by decide⟩

def l3Top1Site : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨1, by decide⟩

def bgsLeafLabel11 (pos : Fin (2 ^ H_TOTAL)) (owner : Fin 256) (leaf : Fin 4)
    (st : Nat) (hst : st ≤ capL 2) : Label :=
  match st with
  | 0 => .inl (.bgs11 pos owner leaf)
  | k + 1 => .inr (.bgsLeaf11 pos owner leaf ⟨k, by omega⟩)

def bgsEdgeLabel (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_ROUNDS)
    (owner : Fin (bgsNumOwners layer.val)) (depth : Fin (bgsRoundL layer.val))
    (nodeIdx : Fin (2 ^ (depth.val + 1))) (st : Nat) (hst : st ≤ bgsRoundCap layer.val depth.val) : Label :=
  match st with
  | 0 =>
    if hbot : depth.val + 1 = bgsRoundL layer.val then
      if h11 : layer.val = 11 then
        .inr (.bgsLeaf11 pos
          ⟨owner.val, lt_of_lt_of_eq owner.isLt (by simp [bgsNumOwners, h11])⟩
          ⟨nodeIdx.val, lt_of_lt_of_eq nodeIdx.isLt (by
            have : depth.val + 1 = 2 := by rw [hbot]; simp [bgsRoundL, h11]
            rw [this]; decide)⟩
          ⟨capL 2 - 1, by decide⟩)
      else
        .inr (.bgsLeafGL pos ⟨layer.val, by have := layer.isLt; unfold BGS_ROUNDS at this; omega⟩
          owner
          ⟨nodeIdx.val, lt_of_lt_of_eq nodeIdx.isLt (by
            have : depth.val + 1 = 4 := by rw [hbot]; simp [bgsRoundL, h11]
            rw [this]; decide)⟩)
    else
      .inr (.bgsNode pos layer owner ⟨depth.val + 1, by omega⟩ nodeIdx)
  | k + 1 => .inr (.bgsEdge pos layer owner depth nodeIdx ⟨k, by omega⟩)

def htChainLabel (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val))
    (st : Nat) (hst : st ≤ htW l.val - 1) : Label :=
  match st with
  | 0 => .inl (.ht l tree leaf ci)
  | k + 1 => .inr (.htF l tree leaf ci ⟨k, by omega⟩)

def bgsMerkleSite (pos : Fin (2 ^ H_TOTAL)) (lvl idx : Nat) (hl : lvl ≤ BGS_U_LOG - 1)
    (hi : idx < 2 ^ (BGS_U_LOG - lvl)) : Site :=
  match lvl with
  | 0 => bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨idx, by simpa [bgsNumOwners, BGS_U_LOG] using hi⟩
  | h + 1 =>
    .bgsMerkle pos ⟨h, by omega⟩
      ⟨idx, by rwa [show BGS_U_LOG - 1 - h = BGS_U_LOG - (h + 1) by omega]⟩

def htTreeLabel (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (lvl idx : Nat)
    (hl : lvl ≤ htHeight l.val) (hi : idx < 2 ^ (htHeight l.val - lvl)) : Site :=
  match lvl with
  | 0 => .htLeaf l tree ⟨idx, by simpa using hi⟩
  | h + 1 =>
    .htH l tree ⟨h, by omega⟩
      ⟨idx, by rwa [show htHeight l.val - 1 - h = htHeight l.val - (h + 1) by omega]⟩

theorem htTreeLabel_topRootSite :
    htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ 9 0 (by decide) (by decide) = topRootSite := rfl

/-- Merged `H_wots` child `b ∈ Fin 2` signed by WOTS leaf `w`. -/
def honestMsgChild (w : WotsLeaf) (b : Fin 2) : Site :=
  if h0 : w.l.val = 0 then
    .bgsMerkle
      ⟨w.tree.val * 1024 + w.leaf.val, by
        have ht := w.tree.isLt; have hl := w.leaf.isLt
        simp only [h0, htTreeBits, htHeight] at ht hl; unfold H_TOTAL; omega⟩
      ⟨2, by decide⟩
      ⟨b.val, by simpa [BGS_U_LOG] using b.isLt⟩
  else
    let prevL : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; omega⟩
    let childIdx := w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
    have hprevTr : childIdx < 2 ^ htTreeBits prevL.val := by
      have htb := htTreeBits_eq_add (l := prevL.val) (by dsimp [prevL]; have := w.l.isLt; unfold D_LAYERS at this; omega)
      have hpe : prevL.val + 1 = w.l.val := by dsimp [prevL]; omega
      rw [htb, hpe, pow_add]
      have h1 := w.tree.isLt; have h2 := w.leaf.isLt
      calc w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
          < w.tree.val * 2 ^ htHeight w.l.val + 2 ^ htHeight w.l.val := Nat.add_lt_add_left h2 _
        _ = (w.tree.val + 1) * 2 ^ htHeight w.l.val := by ring
        _ ≤ 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val := Nat.mul_le_mul_right _ h1
        _ = 2 ^ htHeight w.l.val * 2 ^ htTreeBits w.l.val := Nat.mul_comm _ _
    htTreeLabel prevL ⟨childIdx, hprevTr⟩ (htHeight prevL.val - 1) b.val (Nat.sub_le _ _) (by
      have := htHeight_pos prevL.val
      rw [show htHeight prevL.val - (htHeight prevL.val - 1) = 1 by omega]
      simpa using b.isLt)

theorem honestMsgChild_ne (w : WotsLeaf) : honestMsgChild w 0 ≠ honestMsgChild w 1 := by
  unfold honestMsgChild
  split_ifs with h0
  · intro hc; cases hc
  · dsimp only
    rcases w with ⟨⟨l, hl⟩, tr, lf⟩
    dsimp only at h0
    have hcases : l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl <;> (intro hc; cases hc)

private theorem two_mul_add_one_lt_pow {a m n : Nat} (ha : a < 2 ^ m) (hmn : n = m + 1) :
    2 * a + 1 < 2 ^ n := by
  subst hmn; rw [pow_succ]; omega

/-- Ordered parent wire labels feeding into circuit site `s`. -/
def parents (s : Site) : List Label :=
  match s with
  | .bgsLeaf11 pos owner leaf step =>
    [bgsLeafLabel11 pos owner leaf step.val (Nat.le_of_lt step.isLt)]
  | .bgsLeafGL pos layer owner leaf =>
    let nextOw : Fin (bgsNumOwners (layer.val + 1)) :=
      ⟨(owner.val % 16) * 16 + leaf.val, by
        have h1 : owner.val % 16 < 16 := Nat.mod_lt _ (by decide)
        have h2 : leaf.val < 16 := leaf.isLt
        simp only [bgsNumOwners, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        omega⟩
    [.inr (bgsOwnerRootSite pos ⟨layer.val + 1, by have := layer.isLt; unfold BGS_ROUNDS; omega⟩ nextOw)]
  | .bgsEdge pos layer owner depth nodeIdx step =>
    [bgsEdgeLabel pos layer owner depth nodeIdx step.val (Nat.le_of_lt step.isLt)]
  | .bgsNode pos layer owner depth idx =>
    let cap1 : Fin (bgsRoundCap layer.val depth.val) :=
      ⟨bgsRoundCap layer.val depth.val - 1, by have := bgsRoundCap_pos depth.isLt; omega⟩
    [.inr (.bgsEdge pos layer owner depth ⟨2 * idx.val,
        Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt rfl)⟩ cap1),
     .inr (.bgsEdge pos layer owner depth ⟨2 * idx.val + 1,
        two_mul_add_one_lt_pow idx.isLt rfl⟩ cap1)]
  | .bgsMerkle pos h idx =>
    [.inr (bgsMerkleSite pos h.val (2 * idx.val) (Nat.le_of_lt h.isLt)
        (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))),
     .inr (bgsMerkleSite pos h.val (2 * idx.val + 1) (Nat.le_of_lt h.isLt)
        (two_mul_add_one_lt_pow idx.isLt (by omega)))]
  | .htF l tree leaf ci step =>
    [htChainLabel l tree leaf ci step.val (Nat.le_of_lt step.isLt)]
  | .htLeaf l tree leaf =>
    if leaf.val < htN l.val then
      (List.finRange (htL l.val)).map fun c => htChainLabel l tree leaf c (htW l.val - 1) le_rfl
    else [.inl (.ht l tree leaf ⟨0, htL_pos l.val⟩), .inl (.ht l tree leaf ⟨1, one_lt_htL l.val⟩)]
  | .htH l tree h idx =>
    [.inr (htTreeLabel l tree h.val (2 * idx.val) (Nat.le_of_lt h.isLt)
        (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))),
     .inr (htTreeLabel l tree h.val (2 * idx.val + 1) (Nat.le_of_lt h.isLt)
        (two_mul_add_one_lt_pow idx.isLt (by omega)))]

@[simp] theorem parents_length_bgsLeaf11 (pos ow lf st) : (parents (.bgsLeaf11 pos ow lf st)).length = 1 := rfl
@[simp] theorem parents_length_bgsLeafGL (pos lay ow lf) : (parents (.bgsLeafGL pos lay ow lf)).length = 1 := rfl
@[simp] theorem parents_length_bgsEdge (pos lay ow d ni st) : (parents (.bgsEdge pos lay ow d ni st)).length = 1 := rfl
@[simp] theorem parents_length_bgsNode (pos lay ow d idx) : (parents (.bgsNode pos lay ow d idx)).length = 2 := rfl
@[simp] theorem parents_length_bgsMerkle (pos h idx) : (parents (.bgsMerkle pos h idx)).length = 2 := rfl
@[simp] theorem parents_length_htF (l tr lf ci st) : (parents (.htF l tr lf ci st)).length = 1 := rfl
@[simp] theorem parents_length_htH (l tr h idx) : (parents (.htH l tr h idx)).length = 2 := rfl
@[simp] theorem parents_length_htLeaf (l tr lf) : (parents (.htLeaf l tr lf)).length = htLeafArity l.val lf.val := by
  unfold htLeafArity; simp only [parents]; split_ifs <;> simp

/-- Strict topological depth on `Label`. -/
def labelDepth : Label → Nat
  | .inl (.bgs11 _ _ _) => 0
  | .inl (.ht _ _ _ _) => 0
  | .inr (.bgsLeaf11 _ _ _ step) => 1 + step.val
  | .inr (.bgsLeafGL _ layer _ _) => (11 - layer.val) * 100
  | .inr (.bgsEdge _ layer _ depth _ step) => (11 - layer.val) * 100 + 22 + (3 - depth.val) * 18 + step.val
  | .inr (.bgsNode _ layer _ depth _) => (11 - layer.val) * 100 + 22 + (3 - depth.val) * 18 + 16
  | .inr (.bgsMerkle _ h _) => 1300 + h.val
  | .inr (.htF _ _ _ _ step) => 1 + step.val
  | .inr (.htLeaf _ _ _) => 60
  | .inr (.htH _ _ h _) => 61 + h.val

private theorem labelDepth_htChainLabel_le (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) (st : Nat) (hst : st ≤ htW l.val - 1) :
    labelDepth (htChainLabel l tr lf ci st hst) ≤ st := by
  cases st with
  | zero => simp [htChainLabel, labelDepth]
  | succ k => simp [htChainLabel, labelDepth]; omega

theorem labelDepth_parent_lt (s : Site) {u : Label} (hu : u ∈ parents s) :
    labelDepth u < labelDepth (.inr s) := by
  cases s with
  | bgsLeaf11 pos ow lf st =>
    simp only [parents, List.mem_singleton] at hu; subst hu
    rcases st with ⟨sv, hsv⟩
    cases sv with
    | zero => simp [bgsLeafLabel11, labelDepth]
    | succ k => simp [bgsLeafLabel11, labelDepth]
  | bgsLeafGL pos lay ow lf =>
    simp only [parents, List.mem_singleton] at hu; subst hu
    have hlt : lay.val < 11 := lay.isLt
    simp only [bgsOwnerRootSite, labelDepth]; omega
  | bgsEdge pos lay ow d ni st =>
    simp only [parents, List.mem_singleton] at hu; subst hu
    rcases st with ⟨sv, hsv⟩
    cases sv with
    | zero =>
      unfold bgsEdgeLabel; dsimp only
      split_ifs with hbot h11
      · simp only [labelDepth, capL, h11]; omega
      · simp only [labelDepth]; omega
      · have hdl := bgsRoundL_le_4 lay.val
        have hdlt := d.isLt
        simp only [labelDepth]; omega
    | succ k => simp only [bgsEdgeLabel, labelDepth]; omega
  | bgsNode pos lay ow d idx =>
    have hcap := bgsRoundCap_le_16 d.isLt
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> (simp only [labelDepth]; omega)
  | bgsMerkle pos h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases h with ⟨hv, hlt⟩
    rcases hu with rfl | rfl <;>
    · cases hv with
      | zero => simp [bgsMerkleSite, bgsOwnerRootSite, labelDepth]
      | succ k => simp only [bgsMerkleSite, labelDepth]; omega
  | htF l tr lf ci st =>
    simp only [parents, List.mem_singleton] at hu; subst hu
    have hle := labelDepth_htChainLabel_le l tr lf ci st.val (Nat.le_of_lt st.isLt)
    change labelDepth (htChainLabel l tr lf ci st.val _) < 1 + st.val
    omega
  | htLeaf l tr lf =>
    simp only [parents] at hu
    split_ifs at hu with hlt
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hu
      have hw := htW_sub_one_le_53 l.val
      have hle := labelDepth_htChainLabel_le l tr lf c (htW l.val - 1) le_rfl
      change labelDepth (htChainLabel l tr lf c (htW l.val - 1) le_rfl) < 60
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> simp [labelDepth]
  | htH l tr h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases h with ⟨hv, hlt⟩
    rcases hu with rfl | rfl <;>
    · cases hv with
      | zero => simp [htTreeLabel, labelDepth]
      | succ k => simp only [htTreeLabel, labelDepth]; omega

/-! ### 4. Per-Site Reductions, Canonical Queries, and Planted Values -/

def siteRed : Site → BitVec 256 → Node
  | .bgsLeaf11 _ _ _ step => if step.val = 0 then step1NodeOf else chainNodeOf
  | .bgsLeafGL .. => chainNodeOf
  | .bgsEdge .. => chainNodeOf
  | .bgsNode _ layer _ depth _ => if layer.val = 0 ∧ depth.val = 0 then merkleNodeOf else chainNodeOf
  | .bgsMerkle .. => merkleNodeOf
  | .htF _ _ _ _ step => if step.val = 0 then step1NodeOf else chainNodeOf
  | .htLeaf .. => merkleNodeOf
  | .htH .. => merkleNodeOf

theorem siteRed_bgsLeaf11 (pos ow lf step a) :
    siteRed (.bgsLeaf11 pos ow lf step) a = bgsGuardRed 11 2 step.val a := by
  unfold siteRed bgsGuardRed; by_cases h : step.val = 0 <;> simp [h]

theorem siteRed_bgsEdge (pos lay ow d ni step a) :
    siteRed (.bgsEdge pos lay ow d ni step) a = bgsGuardRed lay.val d.val step.val a := by
  unfold siteRed bgsGuardRed
  split_ifs with h
  · exfalso; have hd := d.isLt; have h11 : bgsRoundL lay.val = 2 := by simp [bgsRoundL, h.1]
    omega
  · rfl

theorem siteRed_htF (l tr lf ci step a) :
    siteRed (.htF l tr lf ci step) a = chainRed step.val a := by
  unfold siteRed chainRed; by_cases h : step.val = 0 <;> simp [h]

/-- Canonical wire query of site `s` with parent node list `xs`. -/
def siteQuery (s : Site) (xs : List Node) : Query :=
  match s with
  | .bgsLeaf11 pos owner leaf step => wireBgsGuard pos.val 11 owner.val 2 leaf.val step.val (xs.getD 0 0)
  | .bgsLeafGL pos layer owner leaf => wireBgsLeafGL pos.val layer.val owner.val leaf.val (xs.getD 0 0)
  | .bgsEdge pos layer owner depth nodeIdx step =>
      wireBgsGuard pos.val layer.val owner.val depth.val nodeIdx.val step.val (xs.getD 0 0)
  | .bgsNode pos layer owner depth idx =>
      wireBgsNode pos.val layer.val owner.val depth.val idx.val (xs.getD 0 0) (xs.getD 1 0)
  | .bgsMerkle pos h idx =>
      wireBgsMerkle pos.val h.val idx.val (xs.getD 0 0) (xs.getD 1 0)
  | .htF l tree leaf ci step => wireF l.val tree.val leaf.val ci.val step.val (xs.getD 0 0)
  | .htLeaf l tree leaf => wireWotsLeaf l.val tree.val leaf.val xs
  | .htH l tree h idx => wireH l.val tree.val idx.val h.val (xs.getD 0 0) (xs.getD 1 0)

theorem queryTag_siteQuery (s : Site) (xs : List Node) :
    queryTag (siteQuery s xs) = TAG_CIRCUIT := by
  cases s <;> simp only [siteQuery, wireBgsGuard, wireBgsLeafGL, wireBgsNode, wireBgsMerkle,
    wireF, wireWotsLeaf, wireH, queryTag_wireCircuit]

structure CircuitVals where
  sv : Seed → BitVec 128
  av : Site → BitVec 256

def labelNode (v : CircuitVals) : Label → Node
  | .inl s => seedNode (v.sv s)
  | .inr s => siteRed s (v.av s)

@[simp] theorem labelNode_inl (v : CircuitVals) (s : Seed) : labelNode v (.inl s) = seedNode (v.sv s) := rfl
@[simp] theorem labelNode_inr (v : CircuitVals) (s : Site) : labelNode v (.inr s) = siteRed s (v.av s) := rfl

def canonicalQuery (v : CircuitVals) (s : Site) : Query :=
  siteQuery s ((parents s).map (labelNode v))

/-! ### Physical pad records

The list is a trace, not a list of independent random words. The trial
counter is deliberately absent from the key used by the replay dictionary. -/

abbrev TreeKey := (l : Fin D_LAYERS) × Fin (2 ^ htTreeBits l.val)

structure TriedRow where
  trial : Nat
  childHeight : Nat
  parentIdx : Nat
  left : Node
  right : Node
  raw : BitVec 256
  deriving DecidableEq

structure PadRecord (k : TreeKey) where
  inputs : PadInputs k.1.val
  rows : List TriedRow
  outcome : PadResult (PadSpine k.1.val)

abbrev ForestZ := (k : TreeKey) → PadRecord k

def topKey : TreeKey := ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩

def searched (k : TreeKey) : Prop :=
  padEnabled k.1.val = true ∧ ∃ p : HTPos, htTree k.1.val (htPosToNat p) = k.2.val

private theorem htTree_top_of_htPos (p : HTPos) : htTree 3 (htPosToNat p) = 0 := by
  change htPosToNat p / 2 ^ 38 = 0
  exact Nat.div_eq_of_lt (htPosToNat_lt p)

theorem searched_topKey : searched topKey := by
  let p : HTPos := (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  change padEnabled 3 = true ∧ ∃ p : HTPos, htTree 3 (htPosToNat p) = 0
  exact ⟨by decide, p, htTree_top_of_htPos p⟩

/-- Reachable, enabled *lower* physical headers; the top is handled separately. -/
abbrev TreeKeyZ := {k : TreeKey // searched k ∧ k.1.val < 2}

theorem TreeKeyZ.shape (b : TreeKeyZ) : padJoins b.val.1.val = 4 ∧ padMod b.val.1.val = 256 := by
  obtain ⟨⟨⟨l,hl⟩,tr⟩,_,low⟩ := b
  change l < 2 at low
  change padJoins l = 4 ∧ padMod l = 256
  interval_cases l <;> decide

def opened (sd : List GoodDigest) (k : TreeKey) : Prop :=
  k.1.val = 3 ∨ ∃ gd ∈ sd, htTree k.1.val gd.posNat = k.2.val

theorem opened_mono {sd sd' : List GoodDigest} (hh : ∀ gd ∈ sd, gd ∈ sd') {k : TreeKey} :
    opened sd k → opened sd' k := by
  rintro (ht | ⟨gd,hm,he⟩)
  · exact Or.inl ht
  · exact Or.inr ⟨gd,hh gd hm,he⟩

def TriedRow.key (k : TreeKey) (a : TriedRow) : Query :=
  wireH k.1.val k.2.val a.parentIdx a.childHeight a.left a.right

def replayRows (k : TreeKey) : List TriedRow → Query → Option (BitVec 256)
  | [], _ => none
  | a :: as, q => if q = a.key k then some a.raw else replayRows k as q

def recordReplay {k : TreeKey} (r : PadRecord k) (q : Query) : Option (BitVec 256) :=
  replayRows k r.rows q

def PadRecord.spine? {k : TreeKey} (r : PadRecord k) : Option (PadSpine k.1.val) :=
  match r.outcome with
  | .exhausted => none
  | .found w => some w

def PadRecord.zeroSpine {k : TreeKey} (r : PadRecord k) : PadSpine k.1.val :=
  ⟨0, r.inputs.basePath⟩

def PadRecord.selectedOrZero {k : TreeKey} (r : PadRecord k) : PadSpine k.1.val :=
  r.spine?.getD r.zeroSpine

/-- Total operand on the detached lower-exhaustion branch. The real signer
never returns this opening on exhaustion. At the top there is no PK row. -/
def PadRecord.consume {k : TreeKey} (r : PadRecord k) (h idx : Nat) (ordinary : Node) : Node :=
  match r.outcome with
  | .found w => w.lookup h idx ordinary
  | .exhausted => if k.1.val = 3 then ordinary else r.zeroSpine.lookup h idx ordinary

theorem pad_height (l : Nat) : 0 < padBase l ∧ padBase l + padJoins l + 1 = htHeight l := by
  rcases l with _ | _ | _ | _ | n <;> simp [padBase, padJoins, htHeight]

theorem padIndex_lt (l h : Nat) : padIndex l h < 2 ^ (htHeight l - h) := by
  unfold padIndex; have := Nat.two_pow_pos (htHeight l - h); omega

theorem padIndex_step {l h : Nat} (hh : h < htHeight l) :
    padIndex l h = 2 * (padIndex l h / 2) + 1 ∧
    padIndex l h / 2 = padIndex l (h+1) := by
  have he : htHeight l - h = (htHeight l - (h+1)) + 1 := by omega
  have hp := Nat.two_pow_pos (htHeight l - (h+1))
  unfold padIndex
  rw [he, pow_succ]; omega

abbrev Col (k : TreeKey) := Fin (padJoins k.1.val)

def colSite (k : TreeKey) (j : Col k) : Site :=
  let h := padBase k.1.val + j.val
  have hh : h < htHeight k.1.val := by dsimp [h]; have := pad_height k.1.val; have := j.isLt; omega
  .htH k.1 k.2 ⟨h,hh⟩ ⟨padIndex k.1.val h / 2, by
    rw [(padIndex_step hh).2, show htHeight k.1.val - 1 - h = htHeight k.1.val - (h+1) by omega]
    exact padIndex_lt ..⟩

def joinZ (k : TreeKey) (j : Col k) (s z : Node) : Query :=
  wireH k.1.val k.2.val (padIndex k.1.val (padBase k.1.val+j.val) / 2)
    (padBase k.1.val+j.val) s z

def rootSite (k : TreeKey) : Site :=
  .htH k.1 k.2 ⟨htHeight k.1.val - 1, by have := htHeight_pos k.1.val; omega⟩ ⟨0, Nat.two_pow_pos _⟩

def pathSite (k : TreeKey) (j : Fin (padJoins k.1.val+1)) : Site :=
  htTreeLabel k.1 k.2 (padBase k.1.val + j.val) (padIndex k.1.val (padBase k.1.val+j.val))
    (by have := pad_height k.1.val; have := j.isLt; omega) (padIndex_lt ..)

def siblingSite (k : TreeKey) (j : Col k) : Site :=
  htTreeLabel k.1 k.2 (padBase k.1.val + j.val) (padIndex k.1.val (padBase k.1.val+j.val)-1)
    (by have := pad_height k.1.val; have := j.isLt; omega)
    (lt_of_le_of_lt (Nat.sub_le _ _) (padIndex_lt ..))

def leftHalfSite (k : TreeKey) : Site :=
  htTreeLabel k.1 k.2 (htHeight k.1.val-1) 0 (Nat.sub_le ..) (Nat.two_pow_pos _)

theorem colSite_pathSite (k : TreeKey) (j : Col k) : colSite k j = pathSite k j.succ := by
  have hh : padBase k.1.val + j.val < htHeight k.1.val := by
    have := pad_height k.1.val; have := j.isLt; omega
  unfold colSite pathSite
  simp only [Fin.val_succ, Nat.add_succ, htTreeLabel]
  apply congrArg (Site.htH k.1 k.2 ⟨padBase k.1.val + j.val, hh⟩)
  exact Fin.ext (padIndex_step hh).2

theorem parents_colSite (k : TreeKey) (j : Col k) :
    parents (colSite k j) = [.inr (siblingSite k j), .inr (pathSite k j.castSucc)] := by
  have hh : padBase k.1.val + j.val < htHeight k.1.val := by
    have := pad_height k.1.val; have := j.isLt; omega
  have he := (padIndex_step hh).1
  have hl : 2 * (padIndex k.1.val (padBase k.1.val+j.val) / 2) =
      padIndex k.1.val (padBase k.1.val+j.val)-1 := by omega
  let h := padBase k.1.val+j.val
  have rel (x y : Nat) (hx : x < 2^(htHeight k.1.val-h)) (hy : y < 2^(htHeight k.1.val-h))
      (eq : x = y) : htTreeLabel k.1 k.2 h x hh.le hx = htTreeLabel k.1 k.2 h y hh.le hy := by
    subst y; rfl
  exact congrArg₂ List.cons (congrArg (Sum.inr : Site → Label) (rel _ _ (by rw [hl]; exact lt_of_le_of_lt (Nat.sub_le ..) (padIndex_lt ..))
      (lt_of_le_of_lt (Nat.sub_le ..) (padIndex_lt ..)) hl))
    (congrArg (fun s : Site => ([.inr s] : List Label)) (rel _ _ (by rw [← he]; exact padIndex_lt ..) (padIndex_lt ..) he.symm))

def inputsOfVals (v : CircuitVals) (k : TreeKey) : PadInputs k.1.val where
  left := labelNode v (.inr (leftHalfSite k))
  basePath j := labelNode v (.inr (pathSite k j))
  sibling j := labelNode v (.inr (siblingSite k j))

abbrev padInputsOfVals (k : TreeKey) (v : CircuitVals) := inputsOfVals v k

theorem basePath_succ (v : CircuitVals) (k : TreeKey) (j : Col k) :
    (inputsOfVals v k).basePath j.succ = merkleNodeOf (v.av (colSite k j)) := by
  change labelNode v (.inr (pathSite k j.succ)) = _
  rw [← colSite_pathSite]; rfl

def siteTree? : Site → Option TreeKey
  | .htH l tr _ _ => some ⟨l,tr⟩
  | _ => none

def siteHeight : Site → Nat
  | .htH _ _ h _ => h.val
  | _ => 0

theorem colSite_tree (k : TreeKey) (j : Col k) : siteTree? (colSite k j) = some k := rfl
theorem rootSite_tree (k : TreeKey) : siteTree? (rootSite k) = some k := rfl

theorem colSite_injective (k : TreeKey) : Function.Injective (colSite k) := by
  intro i j eq
  have he := congrArg siteHeight eq
  change padBase k.1.val + i.val = padBase k.1.val + j.val at he
  exact Fin.ext (Nat.add_left_cancel he)

theorem colSite_ne_rootSite (k : TreeKey) (j : Col k) : colSite k j ≠ rootSite k := by
  intro eq
  have he := congrArg siteHeight eq
  change padBase k.1.val + j.val = htHeight k.1.val - 1 at he
  have := pad_height k.1.val; have := j.isLt; omega

def SearchSite (s : Site) (k : TreeKey) : Prop :=
  searched k ∧ ∃ j : Col k, s = colSite k j

def ReservedRoot (s : Site) (k : TreeKey) : Prop := searched k ∧ s = rootSite k

noncomputable def openingLabel (v : CircuitVals) (f : ForestZ) : Label → Node := by
  classical
  exact fun u => match u with
    | .inr (.htH l tr h idx) =>
      let k : TreeKey := ⟨l,tr⟩
      if searched k then (f k).consume (h.val+1) idx.val (labelNode v u) else labelNode v u
    | _ => labelNode v u

noncomputable abbrev openingLabelZ := openingLabel

noncomputable def openingQuery (v : CircuitVals) (f : ForestZ) (s : Site) : Query :=
  siteQuery s ((parents s).map (openingLabel v f))

/-- Raw target of a *producer*. In particular no tweak is applied at D.
The winning spine supplies the two operands of the complete recorded key. -/
noncomputable def authRawZ (v : CircuitVals) (f : ForestZ) (s : Site) : BitVec 256 := by
  classical
  exact match s with
    | .htH l tr h idx =>
      let k : TreeKey := ⟨l,tr⟩
      if SearchSite s k then
        match (f k).outcome with
        | .found w =>
          if hj : h.val - padBase l.val < padJoins l.val then
            let j : Col k := ⟨h.val - padBase l.val,hj⟩
            (recordReplay (f k) (joinZ k j ((f k).inputs.sibling j) (w.path j.castSucc))).getD (v.av s)
          else v.av s
        | .exhausted => v.av s
      else v.av s
    | _ => v.av s

def honestMsgPair (v : CircuitVals) (w : WotsLeaf) : Node × Node :=
  (labelNode v (.inr (honestMsgChild w 0)), labelNode v (.inr (honestMsgChild w 1)))

noncomputable def selMsgPairZ (v : CircuitVals) (f : ForestZ) (w : WotsLeaf) : Node × Node :=
  (openingLabelZ v f (.inr (honestMsgChild w 0)), openingLabelZ v f (.inr (honestMsgChild w 1)))

def auth0Site (w : WotsLeaf) : Site :=
  .htLeaf w.l w.tree ⟨siblingIdx w.leaf.val, siblingIdx_lt_pow (htHeight_pos w.l.val) w.leaf.isLt⟩

def auth0CarryOf (v : CircuitVals) (w : WotsLeaf) : Nat :=
  (auth0Strip w.l.val (labelNode v (.inr (auth0Site w)))).2

theorem auth0CarryOf_lt (v : CircuitVals) (w : WotsLeaf) : auth0CarryOf v w < htCarryT w.l.val :=
  auth0Strip_carry_lt w.l.val _

/-- Ordinary top carry, retained for the zero-path comparison. -/
def l3CarryOf (v : CircuitVals) (lf3 : Nat) : Nat :=
  (authTopStrip (if lf3 / 256 = 0 then labelNode v (.inr l3Top1Site) else labelNode v (.inr l3Top0Site))).2

theorem l3CarryOf_lt (v : CircuitVals) (lf3 : Nat) : l3CarryOf v lf3 < HMSG_T_MSG :=
  authTopStrip_carry_lt _

/-- The real message selector consumes the selected opposite top half. -/
def l3CarryWith (v : CircuitVals) (sp : Option (PadSpine 3)) (lf3 : Nat) : Nat :=
  (authTopStrip (if lf3 / 256 = 0 then
    match sp with
    | some w => w.lookup 8 1 (labelNode v (.inr l3Top1Site))
    | none => labelNode v (.inr l3Top1Site)
   else labelNode v (.inr l3Top0Site))).2

theorem l3CarryWith_lt (v : CircuitVals) (sp : Option (PadSpine 3)) (lf3 : Nat) :
    l3CarryWith v sp lf3 < HMSG_T_MSG := authTopStrip_carry_lt _

def l3CarryOfZ (v : CircuitVals) (f : ForestZ) : Nat → Nat := l3CarryWith v (f topKey).spine?

theorem l3CarryOfZ_lt (v : CircuitVals) (f : ForestZ) (lf3 : Nat) : l3CarryOfZ v f lf3 < HMSG_T_MSG :=
  l3CarryWith_lt .. 

/-- Raw answer `x` matches site `s`'s planted output reduction (`pkRootOf` at `topRootSite`). -/
def matchesSite (v : CircuitVals) (s : Site) (x : BitVec 256) : Prop :=
  if s = topRootSite then pkRootOf x = pkRootOf (v.av topRootSite)
  else siteRed s x = siteRed s (v.av s)

noncomputable def bindingVals (v : CircuitVals) (f : ForestZ) : CircuitVals :=
  {v with av := authRawZ v f}

def matchesOpeningSiteZ (v : CircuitVals) (f : ForestZ) : Site → BitVec 256 → Prop :=
  matchesSite (bindingVals v f)

theorem matchesSite_of_eq {v : CircuitVals} {s : Site} {x : BitVec 256} (heq : x = v.av s) :
    matchesSite v s x := by
  unfold matchesSite; split_ifs with hs
  · subst hs; rw [heq]
  · rw [heq]

theorem matchesSite_of_red {v : CircuitVals} {s : Site} {x : BitVec 256} (hne : s ≠ topRootSite)
    (heq : siteRed s x = labelNode v (.inr s)) : matchesSite v s x := by
  unfold matchesSite; rw [if_neg hne]; exact heq

private theorem toNat_mod_two_siteRed (s : Site) (x : BitVec 256) :
    (siteRed s x).toNat % 2 = x.toNat % 2 := by
  have hs : ∀ y : BitVec 256, (step1NodeOf y).toNat % 2 = y.toNat % 2 := by
    intro y; rw [step1NodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  have hc : ∀ y : BitVec 256, (chainNodeOf y).toNat % 2 = y.toNat % 2 := by
    intro y; rw [chainNodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  have hm : ∀ y : BitVec 256, (merkleNodeOf y).toNat % 2 = y.toNat % 2 := by
    intro y; rw [merkleNodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  cases s with
  | bgsLeaf11 _ _ _ st => simp only [siteRed]; split_ifs; exact hs x; exact hc x
  | bgsLeafGL => exact hc x
  | bgsEdge => exact hc x
  | bgsNode _ lay _ d _ => simp only [siteRed]; split_ifs; exact hm x; exact hc x
  | bgsMerkle => exact hm x
  | htF _ _ _ _ st => simp only [siteRed]; split_ifs; exact hs x; exact hc x
  | htLeaf => exact hm x
  | htH => exact hm x

private theorem toNat_xor_one_mod_two (x : BitVec 256) : (x ^^^ 1#256).toNat % 2 ≠ x.toNat % 2 := by
  have h0 : (x ^^^ 1#256).getLsbD 0 = !(x.getLsbD 0) := by simp
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat] at h0
  simp only [Nat.testBit_zero] at h0
  intro h; rw [h] at h0; cases (decide (x.toNat % 2 = 1)) <;> simp_all

theorem not_matchesSite_xor (v : CircuitVals) (s : Site) : ¬ matchesSite v s (v.av s ^^^ 1#256) := by
  unfold matchesSite
  have hp : ∀ y : BitVec 256, (pkRootOf y).toNat % 2 = y.toNat % 2 := by
    intro y; simp [pkRootOf, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  split_ifs with htop
  · subst htop
    intro h; apply toNat_xor_one_mod_two (v.av topRootSite)
    rw [← hp, ← hp (v.av topRootSite), h]
  · intro h; apply toNat_xor_one_mod_two (v.av s)
    rw [← toNat_mod_two_siteRed s, ← toNat_mod_two_siteRed s (v.av s), h]

/-! ### 5. Finiteness of `WotsLeaf`, `Seed`, `Site` -/

theorem finite_wotsLeaf : Finite WotsLeaf := by
  let enc : WotsLeaf → Fin D_LAYERS × Fin (2 ^ H_TOTAL) × Fin 1024 := fun w =>
    (w.l,
     ⟨w.tree.val, lt_of_lt_of_le w.tree.isLt (Nat.pow_le_pow_right (by decide) (le_trans (htTreeBits_le_28 w.l.val) (by decide)))⟩,
     ⟨w.leaf.val, lt_of_lt_of_le w.leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide) (htHeight_le_ten w.l.val)) (by decide))⟩)
  refine Finite.of_injective enc fun a b h => ?_
  rcases a with ⟨l1, t1, f1⟩; rcases b with ⟨l2, t2, f2⟩
  simp only [enc, Prod.mk.injEq] at h
  rcases h with ⟨rfl, ht, hf⟩
  exact congrArg₂ (WotsLeaf.mk l1) (Fin.ext (Fin.mk.inj ht)) (Fin.ext (Fin.mk.inj hf))

theorem finite_seed : Finite Seed := by
  let enc : Seed → Fin 2 × Fin D_LAYERS × Fin (2 ^ H_TOTAL) × Fin 1024 × Fin 32 := fun s =>
    match s with
    | .bgs11 pos ow lf => (0, ⟨0, by decide⟩, pos, ⟨ow.val, lt_trans ow.isLt (by decide)⟩, ⟨lf.val, lt_trans lf.isLt (by decide)⟩)
    | .ht l tr lf ci =>
        (1, l,
         ⟨tr.val, lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (le_trans (htTreeBits_le_28 l.val) (by decide)))⟩,
         ⟨lf.val, lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide) (htHeight_le_ten l.val)) (by decide))⟩,
         ⟨ci.val, lt_of_lt_of_le ci.isLt (le_trans (htL_le_22 l.val) (by decide))⟩)
  refine Finite.of_injective enc fun a b h => ?_
  cases a <;> cases b <;> simp only [enc, Prod.mk.injEq] at h
  · rcases h with ⟨_, _, rfl, how, hlf⟩
    exact congrArg₂ (Seed.bgs11 _) (Fin.ext (Fin.mk.inj how)) (Fin.ext (Fin.mk.inj hlf))
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · rcases h with ⟨_, rfl, htr, hlf, hci⟩
    congr 1
    · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hci)

private theorem lt_1024_of_lt_pow {a k : Nat} (ha : a < 2 ^ k) (hk : k ≤ 10) : a < 1024 :=
  lt_of_lt_of_le ha (le_trans (Nat.pow_le_pow_right (by decide) hk) (by decide))

theorem finite_site : Finite Site := by
  let enc : Site → Fin 8 × Fin BGS_ROUNDS × Fin (2 ^ H_TOTAL) × Fin 1024 × Fin 1024 × Fin 32 × Fin 64 := fun s =>
    match s with
    | .bgsLeaf11 pos ow lf st =>
        (0, ⟨0, by decide⟩, pos, ⟨ow.val, lt_trans ow.isLt (by decide)⟩,
         ⟨lf.val, lt_trans lf.isLt (by decide)⟩, 0, ⟨st.val, lt_trans st.isLt (by decide)⟩)
    | .bgsLeafGL pos lay ow lf =>
        (1, ⟨lay.val, lt_trans lay.isLt (by decide)⟩, pos,
         ⟨ow.val, lt_of_lt_of_le ow.isLt (le_trans (bgsNumOwners_le_256 lay.val) (by decide))⟩,
         ⟨lf.val, lt_trans lf.isLt (by decide)⟩, 0, 0)
    | .bgsEdge pos lay ow d ni st =>
        (2, lay, pos,
         ⟨ow.val, lt_of_lt_of_le ow.isLt (le_trans (bgsNumOwners_le_256 lay.val) (by decide))⟩,
         ⟨ni.val, lt_1024_of_lt_pow ni.isLt (by have := d.isLt; have := bgsRoundL_le_4 lay.val; omega)⟩,
         ⟨d.val, lt_of_lt_of_le d.isLt (le_trans (bgsRoundL_le_4 lay.val) (by decide))⟩,
         ⟨st.val, lt_of_lt_of_le st.isLt (le_trans (bgsRoundCap_le_16 d.isLt) (by decide))⟩)
    | .bgsNode pos lay ow d idx =>
        (3, lay, pos,
         ⟨ow.val, lt_of_lt_of_le ow.isLt (le_trans (bgsNumOwners_le_256 lay.val) (by decide))⟩,
         ⟨idx.val, lt_1024_of_lt_pow idx.isLt (by have := d.isLt; have := bgsRoundL_le_4 lay.val; omega)⟩,
         ⟨d.val, lt_of_lt_of_le d.isLt (le_trans (bgsRoundL_le_4 lay.val) (by decide))⟩, 0)
    | .bgsMerkle pos h idx =>
        (4, ⟨h.val, lt_trans h.isLt (by decide)⟩, pos,
         ⟨idx.val, lt_1024_of_lt_pow idx.isLt (by unfold BGS_U_LOG; omega)⟩, 0, 0, 0)
    | .htF l tr lf ci st =>
        (5, ⟨l.val, lt_trans l.isLt (by decide)⟩,
         ⟨tr.val, lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (le_trans (htTreeBits_le_28 l.val) (by decide)))⟩,
         ⟨lf.val, lt_1024_of_lt_pow lf.isLt (htHeight_le_ten l.val)⟩,
         ⟨ci.val, lt_of_lt_of_le ci.isLt (le_trans (htL_le_22 l.val) (by decide))⟩,
         0, ⟨st.val, lt_of_lt_of_le st.isLt (le_trans (htW_sub_one_le_53 l.val) (by decide))⟩)
    | .htLeaf l tr lf =>
        (6, ⟨l.val, lt_trans l.isLt (by decide)⟩,
         ⟨tr.val, lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (le_trans (htTreeBits_le_28 l.val) (by decide)))⟩,
         ⟨lf.val, lt_1024_of_lt_pow lf.isLt (htHeight_le_ten l.val)⟩, 0, 0, 0)
    | .htH l tr h idx =>
        (7, ⟨l.val, lt_trans l.isLt (by decide)⟩,
         ⟨tr.val, lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (le_trans (htTreeBits_le_28 l.val) (by decide)))⟩,
         ⟨idx.val, lt_1024_of_lt_pow idx.isLt (by have := htHeight_le_ten l.val; omega)⟩,
         0, ⟨h.val, lt_of_lt_of_le h.isLt (le_trans (htHeight_le_ten l.val) (by decide))⟩, 0)
  refine Finite.of_injective enc fun a b h => ?_
  cases a <;> cases b <;> simp only [enc, Prod.mk.injEq] at h
  all_goals try exact absurd h.1 (by decide)
  · rcases h with ⟨_, _, rfl, h1, h2, _, h3⟩
    congr 1 <;> exact Fin.ext (Fin.mk.inj ‹_›)
  · rcases h with ⟨_, h0, rfl, h1, h2, _, _⟩
    have hlay : _ = _ := Fin.ext (Fin.mk.inj h0); subst hlay
    congr 1 <;> exact Fin.ext (Fin.mk.inj ‹_›)
  · rcases h with ⟨_, rfl, rfl, h1, h2, h3, h4⟩
    have hd : _ = _ := Fin.ext (Fin.mk.inj h3); subst hd
    congr 1 <;> exact Fin.ext (Fin.mk.inj ‹_›)
  · rcases h with ⟨_, rfl, rfl, h1, h2, h3, _⟩
    have hd : _ = _ := Fin.ext (Fin.mk.inj h3); subst hd
    congr 1 <;> exact Fin.ext (Fin.mk.inj ‹_›)
  · rcases h with ⟨_, h0, rfl, h1, _, _, _⟩
    have hh : _ = _ := Fin.ext (Fin.mk.inj h0); subst hh
    congr 1; exact Fin.ext (Fin.mk.inj h1)
  · rcases h with ⟨_, h0, h1, h2, h3, _, h4⟩
    have hl : _ = _ := Fin.ext (Fin.mk.inj h0); subst hl
    congr 1 <;> exact Fin.ext (Fin.mk.inj ‹_›)
  · rcases h with ⟨_, h0, h1, h2, _, _, _⟩
    have hl : _ = _ := Fin.ext (Fin.mk.inj h0); subst hl
    congr 1 <;> exact Fin.ext (Fin.mk.inj ‹_›)
  · rcases h with ⟨_, h0, h1, h2, _, h3, _⟩
    have hl : _ = _ := Fin.ext (Fin.mk.inj h0); subst hl
    have hh : _ = _ := Fin.ext (Fin.mk.inj h3); subst hh
    congr 1 <;> exact Fin.ext (Fin.mk.inj ‹_›)

end ShrincsGolfCandidate.M167_2832.SecCircuit
