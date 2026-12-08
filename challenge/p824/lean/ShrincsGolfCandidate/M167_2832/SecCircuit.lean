-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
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

/-- WOTS+C search vector length (`2^22`, strictly above max `htMaxCtr 3 = 3,342,171`). -/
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

-- The height in an htH *address* is the height of its children.
def l3IntervalSite : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩

def l3Left6Site : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩

def l3ParentSite : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩

def l3Left7Site : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨2, by decide⟩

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

/-- Physical raw answers (in particular the answer producing D) are never tweaked.
Only a consumer of a frozen Merkle label sees the substitution. -/
def openingLabel (v : CircuitVals) : Option L3Spine → Label → Node
  | none => labelNode v
  | some w => fun u => match u with
      | .inr (.htH l tr h i) =>
          if l.val = 3 ∧ tr.val = 0 then w.lookup (h.val + 1) i.val (labelNode v u)
          else labelNode v u
      | _ => labelNode v u

@[simp] theorem openingLabel_none (v : CircuitVals) : openingLabel v none = labelNode v := rfl

/-- A cheap discriminator for the layer-three Merkle sites (no `DecidableEq Site` run). -/
def siteHtKey : Site → Nat
  | .htH _ _ h i => h.val * 1000 + i.val + 1
  | _ => 0

theorem topRootSite_ne_l3ParentSite : topRootSite ≠ l3ParentSite :=
  fun hc => absurd (congrArg siteHtKey hc) (by decide)

theorem topRootSite_ne_l3Top1Site : topRootSite ≠ l3Top1Site :=
  fun hc => absurd (congrArg siteHtKey hc) (by decide)

theorem topRootSite_ne_l3Top0Site : topRootSite ≠ l3Top0Site :=
  fun hc => absurd (congrArg siteHtKey hc) (by decide)

theorem l3IntervalSite_ne_topRootSite : l3IntervalSite ≠ topRootSite :=
  fun hc => absurd (congrArg siteHtKey hc) (by decide)

theorem l3Left6Site_ne_topRootSite : l3Left6Site ≠ topRootSite :=
  fun hc => absurd (congrArg siteHtKey hc) (by decide)

theorem l3Left7Site_ne_topRootSite : l3Left7Site ≠ topRootSite :=
  fun hc => absurd (congrArg siteHtKey hc) (by decide)

theorem l3ParentSite_ne_l3Top1Site : l3ParentSite ≠ l3Top1Site :=
  fun hc => absurd (congrArg siteHtKey hc) (by decide)

theorem l3Top0Site_ne_l3Top1Site : l3Top0Site ≠ l3Top1Site :=
  fun hc => absurd (congrArg siteHtKey hc) (by decide)

/-- One authenticated row per site, using the committed parents on a successful
build. This is *not* the table of all honest queries at the two search sites. -/
def canonicalQuery (v : CircuitVals) (s : Site) (w : Option L3Spine := none) : Query :=
  siteQuery s ((parents s).map (openingLabel v w))

/-- The four ordinary labels read by the top scan. No seed, WOTS counter, or
message is part of its input; keygen and every signer replay the same scan. -/
structure TopInputs where
  d : Node
  left6 : Node
  left7 : Node
  left : Node

def TopInputs.ofVals (v : CircuitVals) : TopInputs :=
  ⟨labelNode v (.inr l3IntervalSite), labelNode v (.inr l3Left6Site),
   labelNode v (.inr l3Left7Site), labelNode v (.inr l3Top0Site)⟩

def TopInputs.ofHeap (hp : L3Heap) : TopInputs :=
  ⟨(hp.level 6).getD 7 0, (hp.level 6).getD 6 0, (hp.level 7).getD 2 0, hp.topLeft⟩

def TopInputs.interval (i : TopInputs) (t : Nat) : Node := i.d ^^^ BitVec.ofNat 129 t
def TopInputs.first (i : TopInputs) (t : Nat) : Query := wireH 3 0 3 6 i.left6 (i.interval t)
def TopInputs.last (i : TopInputs) (p : Node) : Query := wireH 3 0 1 7 i.left7 p

structure TopTrial where
  tweak : Nat
  parentRaw : BitVec 256
  rightRaw : BitVec 256

def TopTrial.spine (i : TopInputs) (a : TopTrial) : L3Spine :=
  ⟨a.tweak, i.interval a.tweak, merkleNodeOf a.parentRaw, merkleNodeOf a.rightRaw⟩

def TopTrial.Hit (i : TopInputs) (a : TopTrial) : Prop :=
  (merkleNodeOf a.rightRaw).toNat % 256 = i.left.toNat % 256

instance (i : TopInputs) (a : TopTrial) : Decidable (a.Hit i) :=
  inferInstanceAs (Decidable ((merkleNodeOf a.rightRaw).toNat % 256 = i.left.toNat % 256))

def TopInputs.trial (i : TopInputs) (h : Hash) (t : Nat) : TopTrial :=
  let a := h (i.first t)
  ⟨t, a, h (i.last (merkleNodeOf a))⟩

/-- A stopped trace. On exhaustion all the misses still belong to the record.
Storing complete query keys, rather than indexing the upper row by t, is essential. -/
structure TopRecord where
  outcome : PadResult TopTrial
  rows : QueryCache HashSpec

def TopRecord.read (r : TopRecord) (base : Hash) : Hash :=
  fun q => (r.rows q).getD (base q)

theorem TopRecord.read_seen (r : TopRecord) (base : Hash) {q : Query} {a : BitVec 256}
    (hq : r.rows q = some a) : r.read base q = a := by simp [TopRecord.read, hq]

theorem TopRecord.read_unseen (r : TopRecord) (base : Hash) {q : Query}
    (hq : r.rows q = none) : r.read base q = base q := by simp [TopRecord.read, hq]

/-- Count zero as a trial. When resuming after the ordinary build its two rows
are already cached; this logical read does not add two calls to the scheme. -/
def topTrialsM (i : TopInputs) : Nat → Nat → OracleComp HashSpec (PadResult TopTrial)
  | 0, _ => pure .exhausted
  | n + 1, t => do
      let a ← hQuery (i.first t)
      let b ← hQuery (i.last (merkleNodeOf a))
      let row : TopTrial := ⟨t, a, b⟩
      if row.Hit i then pure (.found row) else topTrialsM i n (t + 1)

/-- Precisely the lazy hash oracle, including its stored answers on aliases.
The initial cache is the two ordinary rows, or empty when sampling trial zero here. -/
noncomputable def sampleTopRecord (i : TopInputs) (initial : QueryCache HashSpec) :
    ProbComp TopRecord :=
  (fun p => ⟨p.1, p.2⟩) <$>
    (simulateQ HashSpec.randomOracle (topTrialsM i TOP_TRIALS 0)).run initial

theorem topTrialsM_step (h : Hash) (i : TopInputs) (n t : Nat) :
    evalWithAnswerFn h (topTrialsM i (n + 1) t) =
      if (i.trial h t).Hit i then .found (i.trial h t)
      else evalWithAnswerFn h (topTrialsM i n (t + 1)) := by
  simp only [topTrialsM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, TopInputs.trial]
  split_ifs <;> rfl

theorem topTrialsM_found (h : Hash) (i : TopInputs) {n t : Nat} {a : TopTrial}
    (hw : evalWithAnswerFn h (topTrialsM i n t) = .found a) :
    t ≤ a.tweak ∧ a.tweak < t + n ∧ a = i.trial h a.tweak ∧ a.Hit i ∧
      ∀ j, t ≤ j → j < a.tweak → ¬ (i.trial h j).Hit i := by
  induction n generalizing t with
  | zero => cases hw
  | succ n ih =>
    rw [topTrialsM_step] at hw
    split_ifs at hw with hit
    · cases hw
      exact ⟨le_rfl, by change t < t + (n + 1); omega, rfl, hit,
        fun j hj hj' => absurd hj' (Nat.not_lt_of_ge hj)⟩
    · obtain ⟨lo, hi, eq, yes, prev⟩ := ih (t := t+1) hw
      refine ⟨by omega, by omega, eq, yes, ?_⟩
      intro j hj hj'
      by_cases he : j = t
      · simpa [he] using hit
      · exact prev j (by omega) hj'

theorem topTrialsM_exhausted (h : Hash) (i : TopInputs) (n t : Nat) :
    evalWithAnswerFn h (topTrialsM i n t) = .exhausted ↔
      ∀ j, t ≤ j → j < t + n → ¬ (i.trial h j).Hit i := by
  induction n generalizing t with
  | zero =>
    constructor
    · intro _ j lo hi; omega
    · intro _; rfl
  | succ n ih =>
    rw [topTrialsM_step]
    split_ifs with hit
    · constructor
      · intro he; cases he
      · intro ha; exact (ha t le_rfl (by omega) hit).elim
    · rw [ih]
      constructor
      · intro rest j hj hj'
        by_cases he : j = t
        · simpa [he] using hit
        · exact rest j (by omega) (by omega)
      · intro all j hj hj'; exact all j (by omega) (by omega)

/-- If two intermediate reductions coincide, even for distinct tweaks, the
entire upper raw answer is replayed. Consequently *neither* reduced output of
a prior miss can bind a verifier to the winner. Miss/miss aliases are allowed. -/
theorem topTrialsM_miss_ne_winner (h : Hash) (i : TopInputs) {n t j : Nat} {w : TopTrial}
    (hw : evalWithAnswerFn h (topTrialsM i n t) = .found w) (lo : t ≤ j) (hi : j < w.tweak) :
    merkleNodeOf (i.trial h j).parentRaw ≠ merkleNodeOf w.parentRaw ∧
      merkleNodeOf (i.trial h j).rightRaw ≠ merkleNodeOf w.rightRaw := by
  obtain ⟨_, _, eq, hit, prev⟩ := topTrialsM_found h i hw
  have hr : merkleNodeOf (i.trial h j).rightRaw ≠ merkleNodeOf w.rightRaw := by
    intro he
    apply prev j lo hi
    unfold TopTrial.Hit at hit ⊢
    rwa [he]
  refine ⟨fun he => hr ?_, hr⟩
  have upper := congrArg (fun p => merkleNodeOf (h (i.last p))) he
  conv_rhs => rw [eq]
  conv_rhs at upper => rw [eq]
  exact upper

/-- A successful trace has exactly two lookup positions per attempted tweak,
including the winning pair. They need not be distinct across attempts. -/
theorem topTrace_found {h : Hash} {i : TopInputs} (n : Nat) :
    ∀ (t : Nat) (w : TopTrial), evalWithAnswerFn h (topTrialsM i n t) = .found w →
    ∀ q ∈ queryTrace h (topTrialsM i n t), ∃ j, t ≤ j ∧ j ≤ w.tweak ∧
      (q = i.first j ∨ q = i.last (merkleNodeOf (i.trial h j).parentRaw)) := by
  induction n with
  | zero => intro t w hw; cases hw
  | succ n ih =>
    intro t w hw q mem
    have start := (topTrialsM_found h i hw).1
    rw [topTrialsM_step] at hw
    unfold topTrialsM at mem
    simp only [queryTrace_bind, queryTrace_hQuery, evalWithAnswerFn_hQuery,
      List.singleton_append] at mem
    rcases List.mem_cons.mp mem with first | rest
    · exact ⟨t, le_rfl, start, Or.inl first⟩
    rcases List.mem_cons.mp rest with last | tail
    · exact ⟨t, le_rfl, start, Or.inr last⟩
    change q ∈ queryTrace h (if (i.trial h t).Hit i then pure (.found (i.trial h t))
      else topTrialsM i n (t+1)) at tail
    by_cases hit : (i.trial h t).Hit i
    · rw [if_pos hit, queryTrace_pure] at tail; cases tail
    · rw [if_neg hit] at tail hw
      obtain ⟨j,lo,hi,key⟩ := ih (t+1) w hw q tail
      exact ⟨j, by omega, hi, key⟩

def TopRecord.result (r : TopRecord) (i : TopInputs) : PadResult L3Spine :=
  match r.outcome with
  | .exhausted => .exhausted
  | .found w => .found (w.spine i)

/-- Integrate over the record, *including exhaustion*. The continuation may
make arbitrary further hash queries; it resumes with the actual stopped cache.
In particular it can query a rejected upper row after seeing the opening. -/
theorem sampleTopRecord_bind {α : Type} (i : TopInputs) (c : QueryCache HashSpec)
    (k : PadResult TopTrial → OracleComp HashSpec α) :
    (sampleTopRecord i c >>= fun r => (simulateQ HashSpec.randomOracle (k r.outcome)).run r.rows) =
      (simulateQ HashSpec.randomOracle (topTrialsM i TOP_TRIALS 0 >>= k)).run c := by
  simp only [sampleTopRecord, simulateQ_bind, StateT.run_bind, bind_map_left]

theorem topTrialsM_congr (i : TopInputs) {h g : Hash}
    (ha : ∀ j, h (i.first j) = g (i.first j))
    (hb : ∀ p, h (i.last p) = g (i.last p)) (n t : Nat) :
    evalWithAnswerFn h (topTrialsM i n t) = evalWithAnswerFn g (topTrialsM i n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have he : i.trial h t = i.trial g t := by
      show (⟨t, h (i.first t), h (i.last (merkleNodeOf (h (i.first t))))⟩ : TopTrial) =
        ⟨t, g (i.first t), g (i.last (merkleNodeOf (g (i.first t))))⟩
      rw [ha t, hb]
    simp only [topTrialsM_step, he, ih (t + 1)]

def topOutcome (i : TopInputs) : PadResult TopTrial → PadResult L3Spine
  | .exhausted => .exhausted
  | .found a => .found (a.spine i)

theorem TopRecord.result_eq_topOutcome (r : TopRecord) (i : TopInputs) :
    r.result i = topOutcome i r.outcome := by
  unfold TopRecord.result topOutcome
  cases r.outcome <;> rfl

theorem eval_searchL3NonzeroM_record (h : Hash) (i : TopInputs) (n t : Nat) :
    evalWithAnswerFn h (searchL3NonzeroM i.d i.left6 i.left7 (i.left.toNat % 256) n t) =
      topOutcome i (evalWithAnswerFn h (topTrialsM i n t)) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [topTrialsM_step, searchL3NonzeroM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
      evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    change evalWithAnswerFn h (if (i.trial h t).Hit i then pure (.found ((i.trial h t).spine i))
          else searchL3NonzeroM i.d i.left6 i.left7 (i.left.toNat % 256) n (t + 1)) =
      topOutcome i (if (i.trial h t).Hit i then .found (i.trial h t)
                    else evalWithAnswerFn h (topTrialsM i n (t + 1)))
    split_ifs <;> first | rfl | exact ih (t + 1)

def TopTrial.authRaw (v : CircuitVals) (w : TopTrial) (s : Site) : BitVec 256 :=
  if s = l3ParentSite then w.parentRaw else if s = l3Top1Site then w.rightRaw else v.av s

def matchesOpeningSite (v : CircuitVals) (w : TopTrial) (s : Site) (a : BitVec 256) : Prop :=
  if s = topRootSite then pkRootOf a = pkRootOf (v.av topRootSite)
  else siteRed s a = siteRed s (w.authRaw v s)

/-- The label on the wire at D's parent is distinct from the output of D's
own physical hash. The latter still reduces to the ordinary label. -/
theorem openingLabel_interval (v : CircuitVals) (w : TopTrial) :
    openingLabel v (some (w.spine (.ofVals v))) (.inr l3IntervalSite) =
      (labelNode v (.inr l3IntervalSite) ^^^ BitVec.ofNat 129 w.tweak) := rfl

theorem canonicalQuery_interval (v : CircuitVals) (w : TopTrial) :
    canonicalQuery v l3IntervalSite (some (w.spine (.ofVals v))) =
      canonicalQuery v l3IntervalSite := rfl

theorem canonicalQuery_topParent (v : CircuitVals) (w : TopTrial) :
    canonicalQuery v l3ParentSite (some (w.spine (.ofVals v))) =
      (TopInputs.ofVals v).first w.tweak := rfl

theorem canonicalQuery_topRight (v : CircuitVals) (w : TopTrial) :
    canonicalQuery v l3Top1Site (some (w.spine (.ofVals v))) =
      (TopInputs.ofVals v).last (merkleNodeOf w.parentRaw) := rfl

/-- The root query of any trial's spine, whatever inputs produced it. -/
theorem canonicalQuery_topRoot' (v : CircuitVals) (i : TopInputs) (w : TopTrial) :
    canonicalQuery v topRootSite (some (w.spine i)) =
      wireH 3 0 0 8 (TopInputs.ofVals v).left (merkleNodeOf w.rightRaw) := rfl

theorem canonicalQuery_topRoot (v : CircuitVals) (w : TopTrial) :
    canonicalQuery v topRootSite (some (w.spine (.ofVals v))) =
      wireH 3 0 0 8 (TopInputs.ofVals v).left (merkleNodeOf w.rightRaw) := rfl

def honestMsgPair (v : CircuitVals) (w : WotsLeaf) : Node × Node :=
  (labelNode v (.inr (honestMsgChild w 0)), labelNode v (.inr (honestMsgChild w 1)))

def auth0Site (w : WotsLeaf) : Site :=
  .htLeaf w.l w.tree ⟨siblingIdx w.leaf.val, siblingIdx_lt_pow (htHeight_pos w.l.val) w.leaf.isLt⟩

def auth0CarryOf (v : CircuitVals) (w : WotsLeaf) : Nat :=
  (auth0Strip w.l.val (labelNode v (.inr (auth0Site w)))).2

theorem auth0CarryOf_lt (v : CircuitVals) (w : WotsLeaf) : auth0CarryOf v w < htCarryT w.l.val :=
  auth0Strip_carry_lt w.l.val _

/-- Target `H_msg` top-tree carry function determined by `L3_top[0..1]`. -/
def l3CarryOf (v : CircuitVals) (lf3 : Nat) : Nat :=
  (authTopStrip (if lf3 / 256 = 0 then labelNode v (.inr l3Top1Site) else labelNode v (.inr l3Top0Site))).2

theorem l3CarryOf_lt (v : CircuitVals) (lf3 : Nat) : l3CarryOf v lf3 < HMSG_T_MSG :=
  authTopStrip_carry_lt _

def topSibling (v : CircuitVals) (sp : Option L3Spine) (lf3 : Nat) : Node :=
  if lf3 / 256 = 0 then openingLabel v sp (.inr l3Top1Site)
  else openingLabel v sp (.inr l3Top0Site)

def l3CarryWith (v : CircuitVals) (sp : Option L3Spine) (lf3 : Nat) : Nat :=
  (authTopStrip (topSibling v sp lf3)).2

theorem l3CarryWith_lt (v : CircuitVals) (sp : Option L3Spine) (lf3 : Nat) :
    l3CarryWith v sp lf3 < HMSG_T_MSG := authTopStrip_carry_lt _

/-- Raw answer `x` matches site `s`'s planted output reduction (`pkRootOf` at `topRootSite`). -/
def matchesSite (v : CircuitVals) (s : Site) (x : BitVec 256) : Prop :=
  if s = topRootSite then pkRootOf x = pkRootOf (v.av topRootSite)
  else siteRed s x = siteRed s (v.av s)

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
