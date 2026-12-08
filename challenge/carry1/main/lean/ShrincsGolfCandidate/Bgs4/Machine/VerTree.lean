import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsTree
import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.VerCarry

/-!
# `S = 2,899 B` RV64IM verification of `ht_ver_tree` and `store_child` (`verifyImage`)

Carry1 (`S = 2,874 B`): a patched copy of the accepted 2,881-byte leader's `Bgs4/Machine/VerTree.lean` (the
organizer's repository, Apache License 2.0). Changes: `verifyTopCode` words `1` (`jal cinit`), `316` (`jal vdec`),
`317` (`beqz a0, ver_fail`); `htVerTreeCode` word `78` (`jal rsn179`, `VerCarry`); the auth iteration
(`vtAuth_iter`) takes its sibling read as a hypothesis (`rsn179` on an ordinary node: `2` more steps per level; on
node `171`: the top-node splice), so the per-level bounds are `67` steps / `199` cycles.

Proves `htVerTree_spec`: starting at `AutoLayout.VR_PC_ht_ver_tree = 0x1d74` in `verifyImage`, the
`131`-instruction `ht_ver_tree` subroutine lockstep-simulates `verTreeM` (= `Scheme.verifyLeafM` followed by
`Scheme.authClimbM` over the hashed auth levels) for every HT layer `layer < 4` (`L = htL layer ≤ 22`,
`maxStep = htW layer - 1 ≤ 64`).

Deltas against Wave D (`2,925 B`):
* `run_chain` (`a7 = 1`): step `0` → `step1NodeOf` (`w2 % 141`), later steps → `chainNodeOf` (`w2 % 134`);
  this is `Scheme.chainRed`, and the chain loop simulates `Scheme.verifyLeafM.goChains`;
* merged layers (`layer ≠ 3`, `Params.htMerged`): the auth loop hashes levels `0 .. height - 2` only; at
  level `height - 1` it calls `store_child`, which writes the ordered root children
  `Scheme.mergedChildren (leaf >> (height - 1)) top sib` to `CHILD = 0x2a40` (`ChildAt`) and the root is
  never hashed; the top layer (`layer = 3`) hashes all `height` levels and leaves the raw root in `HOUT`.

Exports: `htVerTreeCode`, `codeAt_htVerTree_verify`, `HoutAt`, `ChildAt`, `storeChild_spec`,
`htVerTreeClob`, `htVerTreeScratchMem`, `htVerTreeMem`, `vtHashed`, `verTreeM`, `verTreeM_eq`,
`htVerTreeMaxSteps`, `htVerTreeMaxCycles`, `htVerTree_spec`, and the `_start` slice `verifyTopCode` /
`codeAt_verifyTop` (shared by `BgsVerify`, `VerHtLoop`, `VerifyProof`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.VerCarry

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ============================================================================
    SECTION 1: Code slice, footprint, cost bounds, bit/wire helpers
    ============================================================================ -/

/-- The `131` RV64IM instructions of `ht_ver_tree` in `verifyImage` (`0x1d74..0x1f80`, words `861..991`). -/
def htVerTreeCode : List (BitVec 32) := [
  0xfe010113#32, 0x00113023#32, 0x01613423#32, 0x01713823#32, 0x00100893#32, 0x00000b13#32,
  0x00000b93#32, 0x000012b7#32, 0x3802b283#32, 0x00948513#32, 0x005b0863#32, 0x0162b333#32,
  0x406b0533#32, 0x01550533#32, 0xfadff0ef#32, 0x000012b7#32, 0x30028293#32, 0x016282b3#32,
  0x0002c683#32, 0x40dc8633#32, 0x00c49513#32, 0x010a1393#32, 0x00756533#32, 0x01cb1393#32,
  0x00756533#32, 0x00090593#32, 0xe85ff0ef#32, 0x000032b7#32, 0x80028293#32, 0x004b1313#32,
  0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32, 0x01681333#32, 0x006bebb3#32, 0x001b0b13#32,
  0xf98b46e3#32, 0x00001337#32, 0x10000293#32, 0x00c49393#32, 0x0072e2b3#32, 0x010a1393#32,
  0x0072e2b3#32, 0x028b9393#32, 0x0072e2b3#32, 0x00533023#32, 0x01233423#32, 0x000033b7#32,
  0x80038393#32, 0x01030e13#32, 0x004c1e93#32, 0x0003bf03#32, 0x01ee3023#32, 0x00838393#32,
  0x008e0e13#32, 0xff8e8e93#32, 0xfe0e96e3#32, 0x004c1593#32, 0x04f58593#32, 0xfc05f593#32,
  0x00b30eb3#32, 0x01de7863#32, 0x000e3023#32, 0x008e0e13#32, 0xffde6ce3#32, 0x00000293#32,
  0x00001537#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x03800513#32, 0xe71ff0ef#32,
  0x00000b13#32, 0x000a0b93#32, 0x00070e13#32, 0x00078e93#32, 0x00080f13#32, 0x01640533#32,
  0x580000ef#32, 0xfff98293#32, 0x005b1c63#32, 0x00300293#32, 0x00548863#32, 0x001bf293#32,
  0x0bc000ef#32, 0x0a40006f#32, 0x00001337#32, 0x001bf293#32, 0x02029063#32, 0x01c33823#32,
  0x01d33c23#32, 0x02e33023#32, 0x02f33423#32, 0x00181393#32, 0x007f6f33#32, 0x01c0006f#32,
  0x00e33823#32, 0x00f33c23#32, 0x03c33023#32, 0x03d33423#32, 0x001f1f13#32, 0x01e86f33#32,
  0x001bdb93#32, 0x20000293#32, 0x00c49393#32, 0x0072e2b3#32, 0x010b9393#32, 0x0072e2b3#32,
  0x01cb1393#32, 0x0072e2b3#32, 0x028f1f13#32, 0x01e2e2b3#32, 0x00533023#32, 0x01233423#32,
  0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32,
  0x20060613#32, 0x00000073#32, 0x03800513#32, 0xda1ff0ef#32, 0x001b0b13#32, 0xf33b4ae3#32,
  0x00013083#32, 0x00813b03#32, 0x01013b83#32, 0x02010113#32, 0x00008067#32
]

theorem htVerTreeCode_len : htVerTreeCode.length = 131 := rfl

set_option maxRecDepth 100000 in
theorem htVerTreeCode_eq : AutoLayout.VR_CODE_ht_ver_tree = htVerTreeCode := rfl

theorem codeAt_htVerTree_verify : CodeAt verifyImage AutoLayout.VR_PC_ht_ver_tree htVerTreeCode :=
  htVerTreeCode_eq ▸ AutoLayout.codeAt_VR_ht_ver_tree

private abbrev VT : Word := AutoLayout.VR_PC_ht_ver_tree

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

private theorem bv_ofNat_slt_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) :=
  bv_ofNat_slt (lt_trans ha (by decide)) (lt_trans hb (by decide))

private theorem bv_ofNat_ult_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb]

private theorem bv_ofNat_shr_small {a k : Nat} (ha : a < 0x10000000) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) :=
  bv_ofNat_shr (lt_trans ha (by decide))

private theorem bv_ofNat_sub_small {a b : Nat} (hba : b ≤ a) (ha : a < 0x10000000) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) :=
  bv_ofNat_sub hba (lt_trans ha (by decide))

private theorem bv_ofNat_add_neg8_small {n : Nat} (hn : 8 ≤ n) (hhi : n < 0x10000000) :
    BitVec.ofNat 64 n + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (n - 8) :=
  bv_ofNat_add_neg8 hn (lt_trans hhi (by decide))

/-- Registers clobbered by `ht_ver_tree` (caller-saved temps / args, including `a7 = 1`).
    Preserves `ra`, `sp`, `gp`, `tp`, `s0..s11` (in particular `s5 = OB_l` is not advanced). -/
def htVerTreeClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Scratch memory written by the body of `ht_ver_tree` (excluding its `32`-byte stack frame):
    `HBUF [0x1000, 0x11c0)` (up to `7` blocks), `HOUT [0x1200, 0x1220)`, `EBUF [0x2800, 0x2980)`. -/
def htVerTreeScratchMem : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980)]

/-- `CHILD [0x2a40, 0x2a78)`: the two ordered merged-root children written by `store_child`. -/
def childMem : List (Nat × Nat) := [(0x2a40, 0x2a78)]

/-- Full memory footprint of `ht_ver_tree` including `CHILD` and its `32`-byte stack frame `[sp - 32, sp)`. -/
def htVerTreeMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a40, 0x2a78), (sp.toNat - 32, sp.toNat)]

/-- Step bound (`L = htL layer`, `height`, `sumV = Σ vf`): prologue `7`, chain `ci` `≤ 51 + 26 vf ci`,
    leaf `37 + 6 L + 24 B ≤ 181 + 6 L` (`B = htWotsLeafBlocks layer = 6`), auth level `≤ 67` (a hashed
    level, the sibling read through `rsn179`; the merged `store_child` level costs `31`), epilogue `5`. -/
def htVerTreeMaxSteps (L height sumV : Nat) : Nat :=
  7 + 51 * L + 26 * sumV + (181 + 6 * L) + 67 * height + 5

/-- Cycle bound: chain `ci` `≤ 51 + 158 vf ci`, leaf `39 + 6 L + 154 B ≤ 963 + 6 L`, auth level `≤ 199`
    (the merged `store_child` level costs `31`). -/
def htVerTreeMaxCycles (L height sumV : Nat) : Nat :=
  7 + 51 * L + 158 * sumV + (963 + 6 * L) + 199 * height + 5

theorem htVerTreeMem_aligned {sp : Word} (hal : sp.toNat % 8 = 0) (hlo : 32 ≤ sp.toNat) :
    ∀ rng ∈ htVerTreeMem sp, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng
  simp only [htVerTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> omega

theorem htVerTreeScratchMem_aligned :
    ∀ rng ∈ htVerTreeScratchMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng
  simp only [htVerTreeScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl <;> decide

/-- The scratch and stack footprints never touch `NARR = [0x3000, 0x4680)`. -/
theorem htVerTreeMem_avoids_narr {sp : Word} (hsp : 0x6000 ≤ sp.toNat) :
    ∀ r ∈ htVerTreeMem sp, r.2 ≤ 0x3000 ∨ 0x4680 ≤ r.1 := by
  intro r hr
  simp only [htVerTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

private theorem RegsPreserved.trans_same {c : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c s t) (h₂ : RegsPreserved c t u) :
    RegsPreserved c s u := fun r hr => (h₂ r hr).trans (h₁ r hr)

private theorem MemEqOutside.mono {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t)
    (hsub : ∀ rng₁ ∈ r₁, ∃ rng₂ ∈ r₂, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2) :
    MemEqOutside r₂ s t := by
  intro a ha
  apply h a
  intro rng₁ hrng₁
  obtain ⟨rng₂, hrng₂, hlo, hhi⟩ := hsub rng₁ hrng₁
  have := ha rng₂ hrng₂
  omega

private theorem runChainMem_sub_scratch :
    ∀ rng₁ ∈ runChainMem, ∃ rng₂ ∈ htVerTreeScratchMem, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng₁ hrng₁
  simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng₁
  rcases hrng₁ with rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [htVerTreeScratchMem], by omega, by omega⟩
  · exact ⟨(0x1200, 0x1220), by simp [htVerTreeScratchMem], by omega, by omega⟩

private theorem scratchMem_sub_htVerTreeMem (sp : Word) :
    ∀ rng₁ ∈ htVerTreeScratchMem ++ childMem, ∃ rng₂ ∈ htVerTreeMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng₁ hrng₁
  simp only [htVerTreeScratchMem, childMem, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hrng₁
  rcases hrng₁ with rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [htVerTreeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [htVerTreeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2800, 0x2980), by simp [htVerTreeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2a40, 0x2a78), by simp [htVerTreeMem], le_rfl, le_rfl⟩

private theorem NarrAt.of_memEq {s t : MachineState} {j : Nat} {nd : Node}
    (hm : ∀ a, t.getMem a = s.getMem a) (h : NarrAt s j nd) : NarrAt t j nd :=
  ⟨by rw [hm]; exact h.1, by rw [hm]; exact h.2.1, by rw [hm]; exact h.2.2⟩

private theorem scratch_avoids_narr : ∀ r ∈ htVerTreeScratchMem, r.2 ≤ 0x3000 ∨ 0x4680 ≤ r.1 := by
  intro r hr
  simp only [htVerTreeScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> decide

private theorem narr_of_scratch {s t : MachineState} (hmem : MemEqOutside htVerTreeScratchMem s t)
    {j : Nat} {nd : Node} (hj : j < N_NARR) (h : NarrAt s j nd) : NarrAt t j nd :=
  NarrAt.of_memEqOutside hj hmem scratch_avoids_narr h

private theorem narr_of_stack {sp₀ : Word} {s t : MachineState}
    (hmem : MemEqOutside [(sp₀.toNat - 32, sp₀.toNat)] s t) (hsp_lo : 0x6000 ≤ sp₀.toNat)
    {j : Nat} {nd : Node} (hj : j < N_NARR) (h : NarrAt s j nd) : NarrAt t j nd :=
  NarrAt.of_memEqOutside hj hmem (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
    right; simp only; omega) h

private theorem ctr_of_scratch {s t : MachineState} (hmem : MemEqOutside htVerTreeScratchMem s t) :
    t.getMem (ADDR_CTRS + 48#64) = s.getMem (ADDR_CTRS + 48#64) := by
  apply hmem; intro rng hrng
  simp only [htVerTreeScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl <;> decide

private theorem ctr_of_stack {sp₀ : Word} {s t : MachineState}
    (hmem : MemEqOutside [(sp₀.toNat - 32, sp₀.toNat)] s t) (hsp_lo : 0x6000 ≤ sp₀.toNat) :
    t.getMem (ADDR_CTRS + 48#64) = s.getMem (ADDR_CTRS + 48#64) := by
  apply hmem; intro rng hrng
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
  have : (ADDR_CTRS + 48#64).toNat = 0x1380 := by decide
  rw [this]; omega

private theorem digits_of_scratch {s t : MachineState}
    (hmem : MemEqOutside htVerTreeScratchMem s t) {ci : Nat} (hci : ci < 24) :
    t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
  apply hmem.getByte htVerTreeScratchMem_aligned
  intro rng hrng
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (by omega)]
  simp only [htVerTreeScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl <;> omega

private theorem digits_of_stack {sp₀ : Word} {s t : MachineState}
    (hmem : MemEqOutside [(sp₀.toNat - 32, sp₀.toNat)] s t)
    (hsp_lo : 0x6000 ≤ sp₀.toNat) (hsp_al : sp₀.toNat % 8 = 0)
    {ci : Nat} (hci : ci < 24) :
    t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
  apply hmem.getByte (by intro rng hrng; simp at hrng; subst hrng; omega)
  intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (by omega)]
  omega

private theorem htL_bounds (layer : Nat) : 1 ≤ htL layer ∧ htL layer ≤ 24 := by
  unfold htL; split <;> omega

private theorem htW_sub1_le (layer : Nat) : htW layer - 1 ≤ 64 := by
  unfold htW; split <;> omega

theorem htWotsLeafBlocks_le (layer : Nat) : htWotsLeafBlocks layer ≤ 6 := by
  unfold htWotsLeafBlocks; split <;> omega

/-- `ht_ver_tree`'s leaf pad length `a1 = ((L << 4) + 79) & -64` is `64 * htWotsLeafBlocks layer`. -/
private theorem leafPadLen_eq (layer : Nat) :
    (BitVec.ofNat 64 (htL layer * 2 ^ 4) + 79#64) &&& 0xffffffffffffffc0#64 =
      BitVec.ofNat 64 (64 * htWotsLeafBlocks layer) := by
  match layer with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | _ + 3 => simp only [htL, htWotsLeafBlocks]; decide

/-- `NARR` index bound for the inline `chain_idx`. -/
theorem chainIdxNat_lt {l ob s1 ci L : Nat} (hl : l < 4) (hci : ci < L) (hob : ob + L ≤ N_NARR) :
    chainIdxNat l ob s1 ci < N_NARR := by
  unfold chainIdxNat; unfold N_NARR at hob ⊢
  split_ifs <;> omega

private theorem hiMaskOf_lt_pow (nodes : List Node) : hiMaskOf nodes < 2 ^ nodes.length := by
  have aux : ∀ (l : List Node) (base acc : Nat),
      acc < 2 ^ base →
      (l.zipIdx base).foldl (fun a (nd, i) => a + nodeHiBit nd * 2 ^ i) acc < 2 ^ (base + l.length) := by
    intro l
    induction l with
    | nil => intro base acc hacc; simpa using hacc
    | cons x xs ih =>
      intro base acc hacc
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      have hb : nodeHiBit x * 2 ^ base ≤ 2 ^ base := by unfold nodeHiBit; split <;> simp
      have hstep : acc + nodeHiBit x * 2 ^ base < 2 ^ (base + 1) := by rw [pow_succ]; omega
      have := ih (base + 1) (acc + nodeHiBit x * 2 ^ base) hstep
      rwa [show base + 1 + xs.length = base + (xs.length + 1) by omega] at this
  unfold hiMaskOf
  simpa using aux nodes 0 0 (by norm_num)

private theorem hiMaskOf_append_singleton (xs : List Node) (e : Node) :
    hiMaskOf (xs ++ [e]) = hiMaskOf xs + nodeHiBit e * 2 ^ xs.length := by
  unfold hiMaskOf
  have hzip : (xs ++ [e]).zipIdx 0 = xs.zipIdx 0 ++ [(e, xs.length)] := by
    rw [List.zipIdx_append]; simp
  rw [hzip, List.foldl_append]
  rfl

private theorem hiMaskOf_pair (l r : Node) :
    hiMaskOf [l, r] = nodeHiBit l + nodeHiBit r * 2 := by
  simp [hiMaskOf]

private theorem packHdr0_F_ht (layer leaf ci : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hci : ci < 32) :
    (((BitVec.ofNat 64 layer <<< 12) |||
      (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 ci <<< 28)) =
    packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
  have h0 : (BitVec.ofNat 64 layer <<< 12) = BitVec.ofNat 64 (layer * 2 ^ 12) :=
    bv_ofNat_shl layer 12
  rw [h0]
  have ha1 : layer * 2 ^ 12 < 2 ^ 16 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 16 := by norm_num
  have hb1 : leaf * 2 ^ 16 < 2 ^ 64 := by
    calc leaf * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 28 := by
    calc layer * 2 ^ 12 + leaf * 2 ^ 16 ≤ 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 28 := by norm_num
  have hb2 : ci * 2 ^ 28 < 2 ^ 64 := by
    calc ci * 2 ^ 28 ≤ 31 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, show KIND_F_HT % 16 = 0 from rfl,
      Nat.zero_mul, Nat.zero_add,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hci,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]

private theorem packHdr0_wotsLeaf (layer leaf : Nat) (es : List Node)
    (hl : layer < 16) (hlf : leaf < 4096) (hes : es.length ≤ 24) :
    (((256#64 ||| (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 (hiMaskOf es) <<< 40)) =
    packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF layer leaf 0 0 (hiMaskOf es) := by
  have hhm : hiMaskOf es < 2 ^ 24 :=
    (hiMaskOf_lt_pow es).trans_le (Nat.pow_le_pow_right (by decide) hes)
  have hhm24 : hiMaskOf es < 2 ^ 24 := hhm
  rw [show (256#64 : Word) = BitVec.ofNat 64 256 by rfl]
  have ha1 : 256 < 2 ^ 12 := by decide
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : 256 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 256 + layer * 2 ^ 12 ≤ 256 + 15 * 2 ^ 12 := by gcongr; omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : leaf * 2 ^ 16 < 2 ^ 64 := by
    calc leaf * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : 256 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 40 := by
    calc 256 + layer * 2 ^ 12 + leaf * 2 ^ 16
        ≤ 256 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 40 := by norm_num
  have hb3 : hiMaskOf es * 2 ^ 40 < 2 ^ 64 := by
    calc hiMaskOf es * 2 ^ 40 ≤ (2 ^ 24 - 1) * 2 ^ 40 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hhm)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, show KIND_WOTS_LEAF % 16 * 2 ^ 8 = 256 from rfl,
      Nat.zero_add, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hhm24,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]

private theorem packHdr0_H_ht (layer nidx h : Nat) (left right : Node)
    (hl : layer < 16) (hn : nidx < 4096) (hh : h < 32) :
    ((((512#64 ||| (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 nidx <<< 16)) |||
      (BitVec.ofNat 64 h <<< 28)) |||
      (BitVec.ofNat 64 (hiMaskOf [left, right]) <<< 40)) =
    packHdr0 TAG_CIRCUIT KIND_H_HT layer nidx h 0 (hiMaskOf [left, right]) := by
  have hbl : nodeHiBit left < 2 := by unfold nodeHiBit; split <;> decide
  have hbr : nodeHiBit right < 2 := by unfold nodeHiBit; split <;> decide
  have hhm : hiMaskOf [left, right] < 4 := by rw [hiMaskOf_pair]; omega
  have hhm24 : hiMaskOf [left, right] < 2 ^ 24 := lt_trans hhm (by decide)
  rw [show (512#64 : Word) = BitVec.ofNat 64 512 by rfl]
  have ha1 : 512 < 2 ^ 12 := by decide
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : 512 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 512 + layer * 2 ^ 12 ≤ 512 + 15 * 2 ^ 12 := by gcongr; omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : nidx * 2 ^ 16 < 2 ^ 64 := by
    calc nidx * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : 512 + layer * 2 ^ 12 + nidx * 2 ^ 16 < 2 ^ 28 := by
    calc 512 + layer * 2 ^ 12 + nidx * 2 ^ 16 ≤ 512 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 28 := by norm_num
  have hb3 : h * 2 ^ 28 < 2 ^ 64 := by
    calc h * 2 ^ 28 ≤ 31 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  have ha4 : 512 + layer * 2 ^ 12 + nidx * 2 ^ 16 + h * 2 ^ 28 < 2 ^ 40 := by
    calc 512 + layer * 2 ^ 12 + nidx * 2 ^ 16 + h * 2 ^ 28
        ≤ 512 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 := by gcongr <;> omega
      _ < 2 ^ 40 := by norm_num
  have hb4 : hiMaskOf [left, right] * 2 ^ 40 < 2 ^ 64 := by
    calc hiMaskOf [left, right] * 2 ^ 40 ≤ 3 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha4 (by decide) hb4]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, show KIND_H_HT % 16 * 2 ^ 8 = 512 from rfl,
      Nat.zero_add, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hh,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hhm24]

private theorem hiMask_or_shl1 (a b : Node) :
    (BitVec.ofNat 64 (nodeHiBit a) ||| (BitVec.ofNat 64 (nodeHiBit b) <<< 1)) =
    BitVec.ofNat 64 (hiMaskOf [a, b]) := by
  have ha : nodeHiBit a < 2 := by unfold nodeHiBit; split <;> decide
  have hb : nodeHiBit b < 2 := by unfold nodeHiBit; split <;> decide
  rw [hiMaskOf_pair]
  exact bv_or_shift_eq_add ha (by decide) (by omega)

/-! ============================================================================
    SECTION 2: Symbolic basic blocks of `ht_ver_tree`
    ============================================================================ -/

private def vtBlkPrologue   : List (BitVec 32) := (htVerTreeCode.drop 0).take 7
private def vtBlkChA        : List (BitVec 32) := (htVerTreeCode.drop 15).take 3
private def vtBlkChB        : List (BitVec 32) := (htVerTreeCode.drop 19).take 7
private def vtBlkCh3        : List (BitVec 32) := (htVerTreeCode.drop 27).take 10
private def vtBlkLeafHdr    : List (BitVec 32) := (htVerTreeCode.drop 37).take 14
private def vtBlkLeafCp     : List (BitVec 32) := (htVerTreeCode.drop 51).take 6
private def vtBlkLeafZpTest : List (BitVec 32) := (htVerTreeCode.drop 57).take 5
private def vtBlkLeafZp     : List (BitVec 32) := (htVerTreeCode.drop 62).take 3
private def vtBlkLeafPre    : List (BitVec 32) := (htVerTreeCode.drop 65).take 4
private def vtBlkLi56       : List (BitVec 32) := [0x03800513#32]
private def vtBlkLeafPost   : List (BitVec 32) := (htVerTreeCode.drop 72).take 2
private def vtBlkAuth0      : List (BitVec 32) := (htVerTreeCode.drop 74).take 4
private def vtBlkBrA        : List (BitVec 32) := (htVerTreeCode.drop 79).take 2
private def vtBlkBrB        : List (BitVec 32) := (htVerTreeCode.drop 81).take 2
private def vtBlkStA        : List (BitVec 32) := (htVerTreeCode.drop 83).take 1
private def vtBlkJDone      : List (BitVec 32) := (htVerTreeCode.drop 85).take 1
private def vtBlkAuth1      : List (BitVec 32) := (htVerTreeCode.drop 86).take 3
private def vtBlkAuthLeft   : List (BitVec 32) := (htVerTreeCode.drop 89).take 7
private def vtBlkAuthRight  : List (BitVec 32) := (htVerTreeCode.drop 96).take 6
private def vtBlkAuthPre    : List (BitVec 32) := (htVerTreeCode.drop 102).take 19
private def vtBlkAuthPost   : List (BitVec 32) := (htVerTreeCode.drop 124).take 2
private def vtBlkEpi        : List (BitVec 32) := (htVerTreeCode.drop 126).take 4

shrincs_block vtSymPrologue   := symRun {} vtBlkPrologue   0x1000#64 10
shrincs_block vtSymChA        := symRun {} vtBlkChA        0x1000#64 6
shrincs_block vtSymChB        := symRun {} vtBlkChB        0x1000#64 16
shrincs_block vtSymCh3        := symRun {} vtBlkCh3        0x1000#64 16
shrincs_block vtSymLeafHdr    := symRun {} vtBlkLeafHdr    0x1000#64 16
shrincs_block vtSymLeafCp     := symRun {} vtBlkLeafCp     0x1000#64 16
shrincs_block vtSymLeafZpTest := symRun {} vtBlkLeafZpTest 0x1000#64 8
shrincs_block vtSymLeafZp     := symRun {} vtBlkLeafZp     0x1000#64 8
shrincs_block vtSymLeafPre    := symRun {} vtBlkLeafPre    0x1000#64 8
shrincs_block vtSymLi56       := symRun {} vtBlkLi56       0x1000#64 4
shrincs_block vtSymLeafPost   := symRun {} vtBlkLeafPost   0x1000#64 4
shrincs_block vtSymAuth0      := symRun {} vtBlkAuth0      0x1000#64 8
shrincs_block vtSymBrA        := symRun {} vtBlkBrA        0x1000#64 4
shrincs_block vtSymBrB        := symRun {} vtBlkBrB        0x1000#64 4
shrincs_block vtSymStA        := symRun {} vtBlkStA        0x1000#64 4
shrincs_block vtSymJDone      := symRun {} vtBlkJDone      0x1000#64 4
shrincs_block vtSymAuth1      := symRun {} vtBlkAuth1      0x1000#64 8
shrincs_block vtSymAuthLeft   := symRun {} vtBlkAuthLeft   0x1000#64 16
shrincs_block vtSymAuthRight  := symRun {} vtBlkAuthRight  0x1000#64 16
shrincs_block vtSymAuthPre    := symRun {} vtBlkAuthPre    0x1000#64 24
shrincs_block vtSymAuthPost   := symRun {} vtBlkAuthPost   0x1000#64 4
shrincs_block vtSymEpi        := symRun {} vtBlkEpi        0x1000#64 8

private theorem vtIndepPrologue   : allPcIndep vtBlkPrologue   = true := rfl
private theorem vtIndepChA        : allPcIndep vtBlkChA        = true := rfl
private theorem vtIndepChB        : allPcIndep vtBlkChB        = true := rfl
private theorem vtIndepCh3        : allPcIndep vtBlkCh3        = true := rfl
private theorem vtIndepLeafHdr    : allPcIndep vtBlkLeafHdr    = true := rfl
private theorem vtIndepLeafCp     : allPcIndep vtBlkLeafCp     = true := rfl
private theorem vtIndepLeafZpTest : allPcIndep vtBlkLeafZpTest = true := rfl
private theorem vtIndepLeafZp     : allPcIndep vtBlkLeafZp     = true := rfl
private theorem vtIndepLeafPre    : allPcIndep vtBlkLeafPre    = true := rfl
private theorem vtIndepLi56       : allPcIndep vtBlkLi56       = true := rfl
private theorem vtIndepLeafPost   : allPcIndep vtBlkLeafPost   = true := rfl
private theorem vtIndepAuth0      : allPcIndep vtBlkAuth0      = true := rfl
private theorem vtIndepBrA        : allPcIndep vtBlkBrA        = true := rfl
private theorem vtIndepBrB        : allPcIndep vtBlkBrB        = true := rfl
private theorem vtIndepStA        : allPcIndep vtBlkStA        = true := rfl
private theorem vtIndepJDone      : allPcIndep vtBlkJDone      = true := rfl
private theorem vtIndepAuth1      : allPcIndep vtBlkAuth1      = true := rfl
private theorem vtIndepAuthLeft   : allPcIndep vtBlkAuthLeft   = true := rfl
private theorem vtIndepAuthRight  : allPcIndep vtBlkAuthRight  = true := rfl
private theorem vtIndepAuthPre    : allPcIndep vtBlkAuthPre    = true := rfl
private theorem vtIndepAuthPost   : allPcIndep vtBlkAuthPost   = true := rfl
private theorem vtIndepEpi        : allPcIndep vtBlkEpi        = true := rfl

private theorem vtPresPrologue   : regFilePreserved [.x2, .x17, .x22, .x23] vtSymPrologue.res.st.regs = true := rfl
private theorem vtPresChA        : regFilePreserved [.x5] vtSymChA.res.st.regs = true := rfl
private theorem vtPresChB        : regFilePreserved [.x7, .x10, .x11, .x12] vtSymChB.res.st.regs = true := rfl
private theorem vtPresCh3        : regFilePreserved [.x5, .x6, .x22, .x23] vtSymCh3.res.st.regs = true := rfl
private theorem vtPresLeafHdr    : regFilePreserved [.x5, .x6, .x7, .x28, .x29] vtSymLeafHdr.res.st.regs = true := rfl
private theorem vtPresLeafCp     : regFilePreserved [.x7, .x28, .x29, .x30] vtSymLeafCp.res.st.regs = true := rfl
private theorem vtPresLeafZpTest : regFilePreserved [.x11, .x29] vtSymLeafZpTest.res.st.regs = true := rfl
private theorem vtPresLeafZp     : regFilePreserved [.x28] vtSymLeafZp.res.st.regs = true := rfl
private theorem vtPresLeafPre    : regFilePreserved [.x5, .x10, .x12] vtSymLeafPre.res.st.regs = true := rfl
private theorem vtPresLi56       : regFilePreserved [.x10] vtSymLi56.res.st.regs = true := rfl
private theorem vtPresLeafPost   : regFilePreserved [.x22, .x23] vtSymLeafPost.res.st.regs = true := rfl
private theorem vtPresAuth0      : regFilePreserved [.x10, .x28, .x29, .x30] vtSymAuth0.res.st.regs = true := rfl
private theorem vtPresBrA        : regFilePreserved [.x5] vtSymBrA.res.st.regs = true := rfl
private theorem vtPresBrB        : regFilePreserved [.x5] vtSymBrB.res.st.regs = true := rfl
private theorem vtPresStA        : regFilePreserved [.x5] vtSymStA.res.st.regs = true := rfl
private theorem vtPresJDone      : regFilePreserved [] vtSymJDone.res.st.regs = true := rfl
private theorem vtPresAuth1      : regFilePreserved [.x5, .x6] vtSymAuth1.res.st.regs = true := rfl
private theorem vtPresAuthLeft   : regFilePreserved [.x7, .x30] vtSymAuthLeft.res.st.regs = true := rfl
private theorem vtPresAuthRight  : regFilePreserved [.x30] vtSymAuthRight.res.st.regs = true := rfl
private theorem vtPresAuthPre    : regFilePreserved [.x5, .x7, .x10, .x11, .x12, .x23, .x30] vtSymAuthPre.res.st.regs = true := rfl
private theorem vtPresAuthPost   : regFilePreserved [.x22] vtSymAuthPost.res.st.regs = true := rfl
private theorem vtPresEpi        : regFilePreserved [.x1, .x2, .x22, .x23] vtSymEpi.res.st.regs = true := rfl

private theorem vtMemNilChA        : vtSymChA.res.st.mem = [] := rfl
private theorem vtMemNilChB        : vtSymChB.res.st.mem = [] := rfl
private theorem vtMemNilLeafZpTest : vtSymLeafZpTest.res.st.mem = [] := rfl
private theorem vtMemNilLeafPre    : vtSymLeafPre.res.st.mem = [] := rfl
private theorem vtMemNilLi56       : vtSymLi56.res.st.mem = [] := rfl
private theorem vtMemNilLeafPost   : vtSymLeafPost.res.st.mem = [] := rfl
private theorem vtMemNilAuth0      : vtSymAuth0.res.st.mem = [] := rfl
private theorem vtMemNilBrA        : vtSymBrA.res.st.mem = [] := rfl
private theorem vtMemNilBrB        : vtSymBrB.res.st.mem = [] := rfl
private theorem vtMemNilStA        : vtSymStA.res.st.mem = [] := rfl
private theorem vtMemNilJDone      : vtSymJDone.res.st.mem = [] := rfl
private theorem vtMemNilAuth1      : vtSymAuth1.res.st.mem = [] := rfl
private theorem vtMemNilAuthPost   : vtSymAuthPost.res.st.mem = [] := rfl
private theorem vtMemNilEpi        : vtSymEpi.res.st.mem = [] := rfl

private theorem decode_lbu_x13_x5_0 :
    decodeInstruction 0x0002c683#32 = some (.base (.LBU .x13 .x5 0#12)) := rfl

/-! `call` sites of `ht_ver_tree` (`jal ra, …`). -/

private theorem vtCallRsnCh : ∀ s : MachineState, s.pc = VT + BitVec.ofNat 64 (4 * 14) →
    Steps verifyImage s 1 1
      ((s.setReg .x1 (VT + BitVec.ofNat 64 (4 * 15))).setPC AutoLayout.VR_PC_read_sig_node) :=
  Steps.of_jal_ra_code codeAt_htVerTree_verify 14 0xfadff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vtCallRc : ∀ s : MachineState, s.pc = VT + BitVec.ofNat 64 (4 * 26) →
    Steps verifyImage s 1 1
      ((s.setReg .x1 (VT + BitVec.ofNat 64 (4 * 27))).setPC AutoLayout.VR_PC_run_chain) :=
  Steps.of_jal_ra_code codeAt_htVerTree_verify 26 0xe85ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vtCallHrLeaf : ∀ s : MachineState, s.pc = VT + BitVec.ofNat 64 (4 * 71) →
    Steps verifyImage s 1 1
      ((s.setReg .x1 (VT + BitVec.ofNat 64 (4 * 72))).setPC AutoLayout.VR_PC_hout_red) :=
  Steps.of_jal_ra_code codeAt_htVerTree_verify 71 0xe71ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vtCallRsnAuth : ∀ s : MachineState, s.pc = VT + BitVec.ofNat 64 (4 * 78) →
    Steps verifyImage s 1 1
      ((s.setReg .x1 (VT + BitVec.ofNat 64 (4 * 79))).setPC AutoLayout.VR_PC_rsn179) :=
  Steps.of_jal_ra_code codeAt_htVerTree_verify 78 0x580000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vtCallHrAuth : ∀ s : MachineState, s.pc = VT + BitVec.ofNat 64 (4 * 123) →
    Steps verifyImage s 1 1
      ((s.setReg .x1 (VT + BitVec.ofNat 64 (4 * 124))).setPC AutoLayout.VR_PC_hout_red) :=
  Steps.of_jal_ra_code codeAt_htVerTree_verify 123 0xda1ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vtCallSc : ∀ s : MachineState, s.pc = VT + BitVec.ofNat 64 (4 * 84) →
    Steps verifyImage s 1 1
      ((s.setReg .x1 (VT + BitVec.ofNat 64 (4 * 85))).setPC AutoLayout.VR_PC_store_child) :=
  Steps.of_jal_ra_code codeAt_htVerTree_verify 84 0x0bc000ef#32 _ rfl rfl _ _ rfl (by decide)

/-! ============================================================================
    SECTION 3: Prologue, epilogue, and the `li a0, 56; call hout_red` reduction
    ============================================================================ -/

private theorem stackSlot32_toNat_aux {spn c m k : Nat} (hlo : 32 ≤ spn) (hlt : spn < m)
    (hc : c + 32 = m) (hk : k ≤ 24) :
    ((spn + c) % m + k) % m = spn - 32 + k := by
  have h1 : spn + c = (spn - 32) + m := by omega
  have hlt1 : spn - 32 < m := by omega
  have hlt2 : spn - 32 + k < m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]

private theorem stackSlot32_toNat {sp : Word} (hlo : 32 ≤ sp.toNat) (k : Nat) (hk : k ≤ 24) :
    (sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 32 + k := by
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_small (by omega : k < 0x10000000)]
  exact stackSlot32_toNat_aux hlo sp.isLt (c := (0xffffffffffffffe0#64 : Word).toNat) (by decide) hk

private theorem add_const_ne (x c₁ c₂ : Word) (h : c₁ ≠ c₂) : x + c₁ ≠ x + c₂ := by
  intro heq; apply h
  have := congrArg (fun w => w - x) heq
  simpa [BitVec.add_comm] using this

private theorem sp32_off8  (sp : Word) : sp + 0xffffffffffffffe0#64 + 8#64  = sp + 0xffffffffffffffe8#64 := by rw [BitVec.add_assoc]; rfl
private theorem sp32_off16 (sp : Word) : sp + 0xffffffffffffffe0#64 + 16#64 = sp + 0xfffffffffffffff0#64 := by rw [BitVec.add_assoc]; rfl

private theorem vtPrologue_spec (s : MachineState)
    (hpc : s.pc = VT)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 32 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ t : MachineState,
      Steps verifyImage s 7 7 t ∧
      t.pc = VT + BitVec.ofNat 64 (4 * 7) ∧
      t.getReg .x2 = s.getReg .x2 + 0xffffffffffffffe0#64 ∧
      t.getReg .x17 = 1#64 ∧
      t.getReg .x22 = 0#64 ∧
      t.getReg .x23 = 0#64 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffe0#64) = s.getReg .x1 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffe0#64 + 8#64) = s.getReg .x22 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffe0#64 + 16#64) = s.getReg .x23 ∧
      RegsPreserved [.x2, .x17, .x22, .x23] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat)] s t := by
  have hsub0 : CodeAt verifyImage VT vtBlkPrologue := by
    simpa [vtBlkPrologue] using CodeAt.sub codeAt_htVerTree_verify 0 7 (by rw [htVerTreeCode_len]; decide)
  have hsp_valid : ∀ k ∈ ([0, 8, 16] : List Nat),
      accessValid (s.getReg .x2 + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k) 8 = true := by
    intro k hk
    have hkle : k ≤ 24 ∧ k % 8 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> omega
    exact accessValid_of_nat _ 8
      (by rw [stackSlot32_toNat hsp_lo k hkle.1]; omega)
      (by rw [stackSlot32_toNat hsp_lo k hkle.1]; omega)
  have hobl : vtSymPrologue.res.obligs s := by
    simp only [Result.obligs, vtSymPrologue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    refine ⟨?_, ?_, ?_⟩
    · rw [← sp32_off16]; exact hsp_valid 16 (by simp)
    · rw [← sp32_off8];  exact hsp_valid 8 (by simp)
    · simpa using hsp_valid 0 (by simp)
  have hst : Steps verifyImage s 7 7 _ := symRun_reloc vtSymPrologue vtIndepPrologue hsub0 s hpc hobl
  set t := vtSymPrologue.res.st.toState s (vtSymPrologue.res.pc.eval s + (VT - 0x1000#64))
  have ht_mem : ∀ a, t.getMem a = memEval s vtSymPrologue.res.st.mem a :=
    fun a => SymState.toState_getMem _ _ _ a
  refine ⟨t, hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved vtPresPrologue s _, ?_⟩
  · simp only [t, SymState.toState_pc, vtSymPrologue.res, E.eval]
    exact bv_reloc_pc0 VT 0x1c#64
  · simp [t, vtSymPrologue.res, RegFile.get, E.eval, BinOp.eval]
  · simp [t, vtSymPrologue.res, RegFile.get, E.eval]
  · simp [t, vtSymPrologue.res, RegFile.get, E.eval]
  · simp [t, vtSymPrologue.res, RegFile.get, E.eval]
  · have h16 := add_const_ne (s.getReg .x2) 0xffffffffffffffe0#64 0xfffffffffffffff0#64 (by decide)
    have h8  := add_const_ne (s.getReg .x2) 0xffffffffffffffe0#64 0xffffffffffffffe8#64 (by decide)
    rw [ht_mem]
    simp only [vtSymPrologue.res, memEval, Addr.eval, E.eval, h16, h8, ↓reduceIte]
  · have h16 := add_const_ne (s.getReg .x2) 0xffffffffffffffe8#64 0xfffffffffffffff0#64 (by decide)
    rw [sp32_off8, ht_mem]
    simp only [vtSymPrologue.res, memEval, Addr.eval, E.eval, h16, ↓reduceIte]
  · rw [sp32_off16, ht_mem]
    simp only [vtSymPrologue.res, memEval, Addr.eval, E.eval, ↓reduceIte]
  · intro a ha
    have hout := ha ((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat) (by simp)
    have hne : ∀ k ∈ ([0, 8, 16] : List Nat),
        a ≠ s.getReg .x2 + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k := by
      intro k hk heq
      have hkle : k ≤ 24 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl <;> omega
      rw [heq, stackSlot32_toNat hsp_lo k hkle] at hout; omega
    have h0  : a ≠ s.getReg .x2 + 0xffffffffffffffe0#64 := by simpa using hne 0 (by simp)
    have h8  : a ≠ s.getReg .x2 + 0xffffffffffffffe8#64 := by rw [← sp32_off8];  exact hne 8 (by simp)
    have h16 : a ≠ s.getReg .x2 + 0xfffffffffffffff0#64 := by rw [← sp32_off16]; exact hne 16 (by simp)
    rw [ht_mem]
    simp only [vtSymPrologue.res, memEval, Addr.eval, E.eval, h0, h8, h16, ↓reduceIte]

private def vtEpiOut (s : MachineState) : MachineState :=
  let s1 := vtSymEpi.res.st.toState s
    (vtSymEpi.res.pc.eval s + (VT + BitVec.ofNat 64 (4 * 126) - 0x1000#64))
  s1.setPC (s1.getReg .x1 &&& ~~~1#64)

private theorem vtEpi_spec (sp₀ : Word) (hsp_al : sp₀.toNat % 8 = 0)
    (hsp_lo : 32 ≤ sp₀.toNat) (hsp_hi : sp₀.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = VT + BitVec.ofNat 64 (4 * 126))
    (hsp : s.getReg .x2 = sp₀ + 0xffffffffffffffe0#64) :
    Steps verifyImage s 5 5 (vtEpiOut s) ∧
    (vtEpiOut s).pc = s.getMem (sp₀ + 0xffffffffffffffe0#64) &&& ~~~1#64 ∧
    (vtEpiOut s).getReg .x1 = s.getMem (sp₀ + 0xffffffffffffffe0#64) ∧
    (vtEpiOut s).getReg .x2 = sp₀ ∧
    (vtEpiOut s).getReg .x22 = s.getMem (sp₀ + 0xffffffffffffffe0#64 + 8#64) ∧
    (vtEpiOut s).getReg .x23 = s.getMem (sp₀ + 0xffffffffffffffe0#64 + 16#64) ∧
    RegsPreserved [.x1, .x2, .x22, .x23] s (vtEpiOut s) ∧
    (∀ a, (vtEpiOut s).getMem a = s.getMem a) := by
  have hsubEpi : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 126)) vtBlkEpi :=
    CodeAt.sub codeAt_htVerTree_verify 126 4 (by rw [htVerTreeCode_len]; decide)
  have hret_code : htVerTreeCode[130]? = some 0x00008067#32 := rfl
  have hsp_valid : ∀ k ∈ ([0, 8, 16] : List Nat),
      accessValid (sp₀ + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k) 8 = true := by
    intro k hk
    have hkle : k ≤ 24 ∧ k % 8 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> omega
    exact accessValid_of_nat _ 8
      (by rw [stackSlot32_toNat hsp_lo k hkle.1]; omega)
      (by rw [stackSlot32_toNat hsp_lo k hkle.1]; omega)
  have hobl : vtSymEpi.res.obligs s := by
    simp only [Result.obligs, vtSymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    refine ⟨hsp_valid 16 (by simp), hsp_valid 8 (by simp), by simpa using hsp_valid 0 (by simp)⟩
  have hst0 : Steps verifyImage s 4 4 _ := symRun_reloc vtSymEpi vtIndepEpi hsubEpi s hpc hobl
  set s1 := vtSymEpi.res.st.toState s
    (vtSymEpi.res.pc.eval s + (VT + BitVec.ofNat 64 (4 * 126) - 0x1000#64))
  have hpc1 : s1.pc = VT + BitVec.ofNat 64 (4 * 130) := by
    simp only [s1, SymState.toState_pc, vtSymEpi.res, E.eval]
    exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 126)) 0x10#64
  have hstRet := Steps.of_ret codeAt_htVerTree_verify 130 hret_code s1 hpc1
  have hregs0 : RegsPreserved [.x1, .x2, .x22, .x23] s s1 := SymState.regsPreserved vtPresEpi s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vtMemNilEpi s _
  have hs1_x1 : s1.getReg .x1 = s.getMem (sp₀ + 0xffffffffffffffe0#64) := by
    simp [s1, vtSymEpi.res, RegFile.get, E.eval, hsp]
  have hs1_x2 : s1.getReg .x2 = sp₀ := by
    simp only [s1, SymState.toState_getReg, vtSymEpi.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.add_assoc]
    simp
  change Steps verifyImage s 5 5 (s1.setPC (s1.getReg .x1 &&& ~~~1#64)) ∧ _
  refine ⟨Steps.of_eq (hst0.trans hstRet) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hs1_x1],
    by change (s1.setPC _).getReg .x1 = _; rw [MachineState.getReg_setPC, hs1_x1],
    by change (s1.setPC _).getReg .x2 = _; rw [MachineState.getReg_setPC, hs1_x2],
    by change (s1.setPC _).getReg .x22 = _; simp [s1, vtSymEpi.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by change (s1.setPC _).getReg .x23 = _; simp [s1, vtSymEpi.res, RegFile.get, E.eval, BinOp.eval, hsp],
    hregs0.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp),
    fun a => by change (s1.setPC _).getMem a = _; rw [MachineState.getMem_setPC, hmem0 a]⟩

/-- `li a0, 56` (at word `i ∈ {70, 115}`) + `call hout_red` (word `i + 1`): `a4..a6 ← merkleNodeOf ans`
    for the raw answer `ans` at `HOUT`; memory unchanged. -/
private theorem vtRed_spec (i : Nat) (hi : i + 1 < 131)
    (hli : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * i)) vtBlkLi56)
    (hjal : ∀ s : MachineState, s.pc = VT + BitVec.ofNat 64 (4 * (i + 1)) →
      Steps verifyImage s 1 1
        ((s.setReg .x1 (VT + BitVec.ofNat 64 (4 * (i + 2)))).setPC AutoLayout.VR_PC_hout_red))
    (u : MachineState) (hpc : u.pc = VT + BitVec.ofNat 64 (4 * i)) (ans : BitVec 256)
    (hm0 : u.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hret : (VT + BitVec.ofNat 64 (4 * (i + 2))) &&& ~~~1#64 = VT + BitVec.ofNat 64 (4 * (i + 2))) :
    ∃ v : MachineState,
      Steps verifyImage u 17 20 v ∧
      v.pc = VT + BitVec.ofNat 64 (4 * (i + 2)) ∧
      v.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
      v.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
      v.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved (.x1 :: .x10 :: houtRedClob) u v ∧
      (∀ a, v.getMem a = u.getMem a) := by
  have hst0 : Steps verifyImage u 1 1 _ := symRun_reloc vtSymLi56 vtIndepLi56 hli u hpc trivial
  set u1 := vtSymLi56.res.st.toState u (vtSymLi56.res.pc.eval u + (VT + BitVec.ofNat 64 (4 * i) - 0x1000#64))
    with hu1
  have hpc1 : u1.pc = VT + BitVec.ofNat 64 (4 * (i + 1)) := by
    simp only [hu1, SymState.toState_pc, vtSymLi56.res, E.eval]
    rw [show (4100#64 : Word) = 0x1000#64 + 4#64 from rfl, bv_reloc_pc VT (BitVec.ofNat 64 (4 * i)) 4#64,
      show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, bv_ofNat_add, show 4 * i + 4 = 4 * (i + 1) by ring]
  have hregs1 : RegsPreserved [.x10] u u1 := SymState.regsPreserved vtPresLi56 u _
  have hmem1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil vtMemNilLi56 u _
  have hu1_10 : u1.getReg .x10 = 56#64 := by simp [hu1, vtSymLi56.res, RegFile.get, E.eval]
  have hstJ := hjal u1 hpc1
  set u2 := (u1.setReg .x1 (VT + BitVec.ofNat 64 (4 * (i + 2)))).setPC AutoLayout.VR_PC_hout_red with hu2
  have hm2 : ∀ a, u2.getMem a = u.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  obtain ⟨v, hstH, hpcH, h14, h15, h16, hregsH, hmemH⟩ :=
    houtRed_merkle_spec codeAt_houtRed_verify u2 rfl ans
      (by rw [hm2]; exact hm0) (by rw [hm2]; exact hm8) (by rw [hm2]; exact hm16)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne u1 .x1 .x10 _ (by decide), hu1_10])
  refine ⟨v, Steps.of_eq ((hst0.trans hstJ).trans hstH) rfl rfl, ?_, h14, h15, h16, ?_, ?_⟩
  · rw [hpcH, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hret]
  · refine RegsPreserved.trans_same ?_ (hregsH.mono (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by simp) u1 _)
    exact hregs1.mono (by decide)
  · intro a; rw [hmemH a, hm2]

/-! ============================================================================
    SECTION 4: Phase B — WOTS chain loop (`verifyLeafM.goChains`)
    ============================================================================ -/

private theorem rc_cost_bounds {thr start n : Nat} {c : ExecCost}
    (h : c = if n = 0 then ⟨2, 2, 0, 0⟩ else
      ((ExecCost.mk 13 13 0 0).add (rcLoopCost thr start n)).add ⟨1, 1, 0, 0⟩) :
    c.steps ≤ 14 + 26 * n ∧ c.cycles ≤ 14 + 158 * n ∧ c.blocks = n ∧ c.calls = n := by
  subst h; exact runChain_cost_le thr start n

private def vtChainClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x22, .x23, .x28, .x29, .x30, .x31]

private theorem vtChain_iter (layer tree leaf ob si ci hiMask : Nat) (nd : Node) (v : Nat)
    (hl : layer < 4) (hlf : leaf < 4096)
    (hci : ci < htL layer) (hob : ob + htL layer ≤ N_NARR) (hsi : si < htL layer)
    (hv : v ≤ htW layer - 1)
    (hhiMask : hiMask < 2 ^ ci)
    (s : MachineState)
    (hpc : s.pc = VT + BitVec.ofNat 64 (4 * 7))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 ci)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 hiMask)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (htL layer))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (htW layer - 1))
    (ha7 : s.getReg .x17 = 1#64)
    (hctr : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 si)
    (hnd : NarrAt s (chainIdxNat layer ob si ci) nd)
    (hdig : (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = v) :
    SimRun verifyImage s (chainM layer tree leaf ci (htW layer - 1 - v) v nd) (51 + 26 * v)
      (fun t e cost =>
        t.pc = (if ci + 1 < htL layer then VT + BitVec.ofNat 64 (4 * 7)
                else VT + BitVec.ofNat 64 (4 * 37)) ∧
        t.getReg .x22 = BitVec.ofNat 64 (ci + 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (hiMask + nodeHiBit e * 2 ^ ci) ∧
        t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)) = nodeLo0 e ∧
        t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)) = nodeLo1 e ∧
        (∀ j < ci,
          t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) ∧
          t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8))) ∧
        RegsPreserved vtChainClob s t ∧
        MemEqOutside htVerTreeScratchMem s t ∧
        cost.steps ≤ 51 + 26 * v ∧
        cost.cycles ≤ 51 + 158 * v ∧
        cost.blocks = v ∧
        cost.calls = v) := by
  have hL_le : htL layer ≤ 24 := (htL_bounds layer).2
  have hci24 : ci < 24 := lt_of_lt_of_le hci hL_le
  have hms_le : htW layer - 1 ≤ 64 := htW_sub1_le layer
  have hN : N_NARR = 180 := rfl
  have hidx : chainIdxNat layer ob si ci < N_NARR := chainIdxNat_lt hl hci hob
  have hsubChA : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 15)) vtBlkChA :=
    CodeAt.sub codeAt_htVerTree_verify 15 3 (by rw [htVerTreeCode_len]; decide)
  have hsubChB : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 19)) vtBlkChB :=
    CodeAt.sub codeAt_htVerTree_verify 19 7 (by rw [htVerTreeCode_len]; decide)
  have hsubCh3 : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 27)) vtBlkCh3 :=
    CodeAt.sub codeAt_htVerTree_verify 27 10 (by rw [htVerTreeCode_len]; decide)
  have hlbu_dig : htVerTreeCode[18]? = some 0x0002c683#32 := rfl
  -- Step 1: [7..13] chain_idx
  have hpcC : s.pc = 0x1d90#64 := by rw [hpc]; decide
  obtain ⟨s1, k, hstC, hk, hpc1', hs1_10, hregs1, hmem1⟩ :=
    chainIdxVer_spec codeAt_chainIdxVer_verify s hpcC layer ob si ci (by omega) (by omega) (by omega)
      (by omega) hs1 hs5 hs6 hctr
  have hpc1 : s1.pc = VT + BitVec.ofNat 64 (4 * 14) := by rw [hpc1']; decide
  -- Step 2: [14] call read_sig_node
  have hstJ1 := vtCallRsnCh s1 hpc1
  set s2 := (s1.setReg .x1 (VT + BitVec.ofNat 64 (4 * 15))).setPC AutoLayout.VR_PC_read_sig_node with hs2def
  have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2def, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 (chainIdxNat layer ob si ci) := by
    rw [hs2def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x10 _ (by decide), hs1_10]
  obtain ⟨s3, hstRsn, hpc3', hs3_14, hs3_15, hs3_16, hmem3, hregs3⟩ :=
    readSigNode_narr codeAt_readSigNode_verify s2 rfl _ hidx hs2_a0 nd (NarrAt.of_memEq hm2 hnd)
  have hpc3 : s3.pc = VT + BitVec.ofNat 64 (4 * 15) := by
    rw [hpc3', hs2def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  have hregs_s3 : RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16] s s3 := by
    refine RegsPreserved.trans_same ?_ (hregs3.mono (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s1 _)
    exact hregs1.mono (by decide)
  have hmem_s3 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hmem3 a, hm2]
  -- Step 3: [15..17] t0 = DIGITS + ci
  have hstChA : Steps verifyImage s3 3 3 _ := symRun_reloc vtSymChA vtIndepChA hsubChA s3 hpc3 trivial
  set s4 := vtSymChA.res.st.toState s3
    (vtSymChA.res.pc.eval s3 + (VT + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
  have hpc4 : s4.pc = VT + BitVec.ofNat 64 (4 * 18) := by
    simp only [s4, SymState.toState_pc, vtSymChA.res, E.eval]
    exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 15)) 0xc#64
  have hregs4 : RegsPreserved [.x5] s3 s4 := SymState.regsPreserved vtPresChA s3 _
  have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vtMemNilChA s3 _ a).trans (hmem_s3 a)
  have hs4_x5 : s4.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
    simp only [s4, SymState.toState_getReg, vtSymChA.res, RegFile.get, E.eval, BinOp.eval,
      hregs_s3 .x22 (by decide), hs6, ADDR_DIGITS]
    exact BitVec.add_comm _ _
  -- Step 4: [18] lbu a3, 0(t0)
  have hflbu : fetch verifyImage s4 = some (.base (.LBU .x13 .x5 0#12)) := by
    rw [CodeAt.fetch_at codeAt_htVerTree_verify 18 _ hlbu_dig s4 hpc4, decode_lbu_x13_x5_0]
  have haddr_dig : s4.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
    rw [hs4_x5]; simp [signExtend12]
  have hval_dig : accessValid (s4.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [haddr_dig, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
    exact accessValid_of_nat _ 1
      (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega) (by omega)
  have hstLbu := Steps.of_lbu hflbu hval_dig
  set s5 := (s4.setReg .x13 ((s4.getByte (s4.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s4.pc + 4#64)
  have hpc5 : s5.pc = VT + BitVec.ofNat 64 (4 * 19) := by
    change s4.pc + 4#64 = _; rw [hpc4, BitVec.add_assoc]; rfl
  have hregs5 : RegsPreserved [.x13] s4 s5 :=
    (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => by
    dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4]
  have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 v := by
    dsimp only [s5]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_dig]
    have hgb : s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
      unfold MachineState.getByte; rw [hmem4]
    rw [hgb]
    apply BitVec.eq_of_toNat_eq
    rw [bv_zeroExtend8_toNat, hdig, bv_ofNat_toNat_small (by omega)]
  -- Step 5: [19..25] a2 = maxStep - v, a0 = hdr0_base, a1 = tree
  have hstChB : Steps verifyImage s5 7 7 _ := symRun_reloc vtSymChB vtIndepChB hsubChB s5 hpc5 trivial
  set s6 := vtSymChB.res.st.toState s5
    (vtSymChB.res.pc.eval s5 + (VT + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
  have hpc6 : s6.pc = VT + BitVec.ofNat 64 (4 * 26) := by
    simp only [s6, SymState.toState_pc, vtSymChB.res, E.eval]
    exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 19)) 0x1c#64
  have hregs6 : RegsPreserved [.x7, .x10, .x11, .x12] s5 s6 := SymState.regsPreserved vtPresChB s5 _
  have hmem6 : ∀ a, s6.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vtMemNilChB s5 _ a).trans (hmem5 a)
  have hregs_s5 : RegsPreserved [.x1, .x5, .x6, .x10, .x13, .x14, .x15, .x16] s s5 := by
    refine RegsPreserved.trans_same ?_ (hregs5.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs4.mono (by decide))
    exact hregs_s3.mono (by decide)
  have hs6_10 : s6.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
    have h12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have h16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have h28 : (28#64 : Word).toNat % 64 = 28 := rfl
    simp only [s6, SymState.toState_getReg, vtSymChB.res, RegFile.get, E.eval, BinOp.eval,
      hregs_s5 .x9 (by decide), hs1, hregs_s5 .x20 (by decide), hs4,
      hregs_s5 .x22 (by decide), hs6, h12, h16, h28]
    exact packHdr0_F_ht layer leaf ci (by omega) hlf (by omega)
  have hs6_11 : s6.getReg .x11 = BitVec.ofNat 64 tree := by
    simp only [s6, SymState.toState_getReg, vtSymChB.res, RegFile.get, E.eval,
      hregs_s5 .x18 (by decide), hs2]
  have hs6_12 : s6.getReg .x12 = BitVec.ofNat 64 (htW layer - 1 - v) := by
    have hs5_25 : s5.getReg .x25 = BitVec.ofNat 64 (htW layer - 1) := by
      rw [hregs_s5 .x25 (by decide), hs9]
    simp only [s6, SymState.toState_getReg, vtSymChB.res, RegFile.get, E.eval, BinOp.eval, hs5_25, hs5_13]
    exact bv_ofNat_sub_small hv (by omega)
  -- Step 6: [26] call run_chain
  have hstJ2 := vtCallRc s6 hpc6
  set s7 := (s6.setReg .x1 (VT + BitVec.ofNat 64 (4 * 27))).setPC AutoLayout.VR_PC_run_chain with hs7def
  have hregs7 : RegsPreserved [.x1] s6 s7 :=
    (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hregs_s7 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s s7 := by
    refine RegsPreserved.trans_same ?_ (hregs7.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs6.mono (by decide))
    exact hregs_s5.mono (by decide)
  have hmem_s7 : ∀ a, s7.getMem a = s.getMem a := fun a => by
    rw [hs7def, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6]
  have hs7_ra : s7.getReg .x1 = VT + BitVec.ofNat 64 (4 * 27) := by
    rw [hs7def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hstPre : Steps verifyImage s (k + 20) (k + 20) s7 :=
    Steps.of_eq ((((((hstC.trans hstJ1).trans hstRsn).trans hstChA).trans hstLbu).trans hstChB).trans hstJ2)
      (by omega) (by omega)
  -- Step 7: run_chain (`thr = 1`)
  have hrc := runChain_spec codeAt_runChain_verify KIND_F_HT layer tree leaf ci 1 (htW layer - 1 - v) v nd
    (by decide) (by omega) hlf (by omega) (by decide) (by omega) s7 rfl
    (by rw [hregs7 .x10 (by decide), hs6_10])
    (by rw [hregs7 .x11 (by decide), hs6_11])
    (by rw [hregs7 .x12 (by decide), hs6_12])
    (by rw [hregs7 .x13 (by decide), hregs6 .x13 (by decide), hs5_13])
    (by rw [hregs7 .x14 (by decide), hregs6 .x14 (by decide), hregs5 .x14 (by decide),
            hregs4 .x14 (by decide), hs3_14])
    (by rw [hregs7 .x15 (by decide), hregs6 .x15 (by decide), hregs5 .x15 (by decide),
            hregs4 .x15 (by decide), hs3_15])
    (by rw [hregs7 .x16 (by decide), hregs6 .x16 (by decide), hregs5 .x16 (by decide),
            hregs4 .x16 (by decide), hs3_16])
    (by rw [hregs_s7 .x17 (by decide), ha7])
  rw [chainWireM_eq_chainM] at hrc
  have hPreRc := SimRun.steps_then hstPre hrc
  -- Step 8: [27..36] store endpoint to EBUF + 16*ci, update s7, s6++, branch
  have hAll := SimRun.then_steps (k := 10) (cyc := 10) hPreRc
    (f := fun u => vtSymCh3.res.st.toState u (vtSymCh3.res.pc.eval u + (VT + BitVec.ofNat 64 (4 * 27) - 0x1000#64)))
    (fun u e c₁ hP _ => by
      obtain ⟨c', ⟨hupc, _, _, _, hregU, _, _⟩, _, _⟩ := hP
      have hupc' : u.pc = VT + BitVec.ofNat 64 (4 * 27) := by rw [hupc, hs7_ra]; decide
      have hu6 : u.getReg .x22 = BitVec.ofNat 64 ci := by
        rw [hregU .x22 (by decide), hregs_s7 .x22 (by decide), hs6]
      have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
      have hebuf0 : (BitVec.ofNat 64 ci <<< 4) + 0x2800#64 = BitVec.ofNat 64 (0x2800 + 16 * ci) := by
        rw [bv_ofNat_shl, show (0x2800#64 : Word) = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add]
        apply congrArg (BitVec.ofNat 64); omega
      have hebuf8 : (BitVec.ofNat 64 ci <<< 4) + 0x2808#64 = BitVec.ofNat 64 (0x2800 + 16 * ci + 8) := by
        rw [bv_ofNat_shl, show (0x2808#64 : Word) = BitVec.ofNat 64 0x2808 by rfl, bv_ofNat_add]
        apply congrArg (BitVec.ofNat 64); omega
      have hobl3 : vtSymCh3.res.obligs u := by
        simp only [Result.obligs, vtSymCh3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu6, hsh4, hebuf0, hebuf8]
        refine ⟨accessValid_of_nat _ 8
                  (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
                  (by rw [bv_ofNat_toNat_small (by omega)]; omega),
                accessValid_of_nat _ 8
                  (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
                  (by rw [bv_ofNat_toNat_small (by omega)]; omega)⟩
      exact symRun_reloc vtSymCh3 vtIndepCh3 hsubCh3 u hupc' hobl3)
  refine hAll.conseq (m₂ := 51 + 26 * v) (by omega) ?_
  rintro t e cost ⟨u, c₁, ⟨c', ⟨_, hu14, hu15, hu16, hregU, hmemU, hc'⟩, _, rfl⟩, _, rfl, rfl⟩ _
  obtain ⟨hcs, hcc, hcb, hcl⟩ := rc_cost_bounds hc'
  have hu22 : u.getReg .x22 = BitVec.ofNat 64 ci := by
    rw [hregU .x22 (by decide), hregs_s7 .x22 (by decide), hs6]
  have hu23 : u.getReg .x23 = BitVec.ofNat 64 hiMask := by
    rw [hregU .x23 (by decide), hregs_s7 .x23 (by decide), hs7]
  have hu24 : u.getReg .x24 = BitVec.ofNat 64 (htL layer) := by
    rw [hregU .x24 (by decide), hregs_s7 .x24 (by decide), hs8]
  have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have hebuf0 : (BitVec.ofNat 64 ci <<< 4) + 0x2800#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
    rw [bv_ofNat_shl, BitVec.add_comm]
    apply congrArg (ADDR_EBUF + ·); apply congrArg (BitVec.ofNat 64); omega
  have hebuf8 : (BitVec.ofNat 64 ci <<< 4) + 0x2808#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
    rw [bv_ofNat_shl, show (0x2808#64 : Word) = BitVec.ofNat 64 0x2808 by rfl,
        show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add, bv_ofNat_add]
    apply congrArg (BitVec.ofNat 64); omega
  let pcT := vtSymCh3.res.pc.eval u + (VT + BitVec.ofNat 64 (4 * 27) - 0x1000#64)
  have hregsT : RegsPreserved [.x5, .x6, .x22, .x23] u (vtSymCh3.res.st.toState u pcT) :=
    SymState.regsPreserved vtPresCh3 u pcT
  have hregs_all : RegsPreserved vtChainClob s (vtSymCh3.res.st.toState u pcT) := by
    refine RegsPreserved.trans_same ?_ (hregsT.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregU.mono (by decide))
    exact hregs_s7.mono (by decide)
  have hmemU_scratch : MemEqOutside htVerTreeScratchMem s u := by
    intro a ha
    have h1 := MemEqOutside.mono hmemU runChainMem_sub_scratch a ha
    rw [h1, hmem_s7 a]
  have hmem_t_ne : ∀ a : Word,
      a ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci) →
      a ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) →
      (vtSymCh3.res.st.toState u pcT).getMem a = u.getMem a := by
    intro a hne0 hne8
    simp only [SymState.toState_getMem, vtSymCh3.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu22, hsh4, hebuf0, hebuf8]
    simp [hne0, hne8]
  have hlt_slt : BitVec.slt (BitVec.ofNat 64 ci + 1#64) (BitVec.ofNat 64 (htL layer)) =
      decide (ci + 1 < htL layer) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
        bv_ofNat_slt_small (by omega) (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hregs_all, ?_, ?_, ?_, ?_, ?_⟩
  · -- t.pc
    simp only [SymState.toState_pc, vtSymCh3.res, E.eval, CmpOp.eval, BinOp.eval, hu22, hu24, hlt_slt]
    by_cases hlt : ci + 1 < htL layer
    · simp only [hlt, decide_true, ↓reduceIte]
      simpa using bv_reloc_pc VT (BitVec.ofNat 64 (4 * 27)) 0xffffffffffffffb0#64
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 27)) 0x28#64
  · -- s6 = ci + 1
    simp only [SymState.toState_getReg, vtSymCh3.res, RegFile.get, E.eval, BinOp.eval, hu22, bv_ofNat_add]
  · -- s7 = hiMask + nodeHiBit e * 2^ci
    simp only [SymState.toState_getReg, vtSymCh3.res, RegFile.get, E.eval, BinOp.eval, hu23, hu16, hu22]
    have hci64 : (BitVec.ofNat 64 ci).toNat % 64 = ci := by
      rw [bv_ofNat_toNat_small (by omega)]; omega
    rw [hci64]
    have hhb : nodeHiBit e < 2 := by unfold nodeHiBit; split <;> decide
    have h2ci : 2 ^ ci ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul_lt : nodeHiBit e * 2 ^ ci < 2 ^ 64 := by
      calc nodeHiBit e * 2 ^ ci ≤ 1 * 2 ^ 23 := Nat.mul_le_mul (by omega) h2ci
        _ < 2 ^ 64 := by norm_num
    exact bv_or_shift_eq_add hhiMask (by omega) hmul_lt
  · -- EBUF + 16*ci = nodeLo0 e
    have hne : ADDR_EBUF + BitVec.ofNat 64 (16 * ci) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
      intro h; have := congrArg BitVec.toNat h
      rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this
      omega
    simp only [SymState.toState_getMem, vtSymCh3.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu22, hsh4, hebuf0, hebuf8, hne, ↓reduceIte, hu14]
  · -- EBUF + 16*ci + 8 = nodeLo1 e
    simp only [SymState.toState_getMem, vtSymCh3.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu22, hsh4, hebuf8, ↓reduceIte, hu15]
  · -- previous EBUF entries preserved
    intro j hj
    have hne_fn : ∀ (off₁ off₂ : Nat), off₁ ≤ 8 → off₂ ≤ 8 →
        ADDR_EBUF + BitVec.ofNat 64 (16 * j + off₁) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + off₂) := by
      intro off₁ off₂ ho₁ ho₂ h
      have := congrArg BitVec.toNat h
      rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this
      omega
    have hne_rc : ∀ (off : Nat), off ≤ 8 →
        ∀ rng ∈ runChainMem,
          (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat < rng.1 ∨
          rng.2 ≤ (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat := by
      intro off ho rng hrng
      rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)]
      simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> omega
    constructor
    · rw [hmem_t_ne _ (by simpa using hne_fn 0 0 (by omega) (by omega))
            (by simpa using hne_fn 0 8 (by omega) (by omega)),
          hmemU _ (by simpa using hne_rc 0 (by omega)), hmem_s7]
    · rw [hmem_t_ne _ (by simpa using hne_fn 8 0 (by omega) (by omega))
            (hne_fn 8 8 (by omega) (by omega)),
          hmemU _ (hne_rc 8 (by omega)), hmem_s7]
  · -- MemEqOutside htVerTreeScratchMem
    intro a ha
    have hout := ha (0x2800, 0x2980) (by simp [htVerTreeScratchMem])
    rw [hmem_t_ne a
      (by intro h; rw [h, show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_small (by omega)] at hout; omega)
      (by intro h; rw [h, show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_small (by omega)] at hout; omega)]
    exact hmemU_scratch a ha
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; omega

private theorem vtChain_loop (layer tree leaf ob si : Nat) (vf : Nat → Nat)
    (hl : layer < 4) (hlf : leaf < 4096) (hob : ob + htL layer ≤ N_NARR) (hsi : si < htL layer)
    (hvf : ∀ ci < htL layer, vf ci ≤ htW layer - 1) :
    ∀ (cs : List Node) (ci : Nat) (acc : List Node) (s : MachineState),
      1 ≤ cs.length → ci + cs.length = htL layer → (hacc : acc.length = ci) →
      s.pc = VT + BitVec.ofNat 64 (4 * 7) →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x20 = BitVec.ofNat 64 leaf →
      s.getReg .x21 = BitVec.ofNat 64 ob →
      s.getReg .x22 = BitVec.ofNat 64 ci →
      s.getReg .x23 = BitVec.ofNat 64 (hiMaskOf acc.reverse) →
      s.getReg .x24 = BitVec.ofNat 64 (htL layer) →
      s.getReg .x25 = BitVec.ofNat 64 (htW layer - 1) →
      s.getReg .x17 = 1#64 →
      s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 si →
      (∀ j (hj : j < ci),
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = nodeLo0 (acc.reverse[j]'(by simp [hacc, hj])) ∧
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = nodeLo1 (acc.reverse[j]'(by simp [hacc, hj]))) →
      (∀ j (hj : j < cs.length), NarrAt s (chainIdxNat layer ob si (ci + j)) cs[j]) →
      (∀ k < htL layer, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 k)).toNat = vf k) →
      SimRun verifyImage s (verifyLeafM.goChains layer tree leaf vf (htW layer - 1) ci cs acc)
        (51 * cs.length + 26 * ∑ i ∈ Finset.range cs.length, vf (ci + i))
        (fun t endpoints cost =>
          t.pc = VT + BitVec.ofNat 64 (4 * 37) ∧
          endpoints.length = htL layer ∧
          t.getReg .x23 = BitVec.ofNat 64 (hiMaskOf endpoints) ∧
          (∀ j (hj : j < endpoints.length),
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = nodeLo0 endpoints[j] ∧
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = nodeLo1 endpoints[j]) ∧
          RegsPreserved vtChainClob s t ∧
          MemEqOutside htVerTreeScratchMem s t ∧
          cost.steps ≤ 51 * cs.length + 26 * ∑ i ∈ Finset.range cs.length, vf (ci + i) ∧
          cost.cycles ≤ 51 * cs.length + 158 * ∑ i ∈ Finset.range cs.length, vf (ci + i) ∧
          cost.blocks = ∑ i ∈ Finset.range cs.length, vf (ci + i) ∧
          cost.calls = ∑ i ∈ Finset.range cs.length, vf (ci + i)) := by
  intro cs
  induction cs with
  | nil => intro _ _ _ h1; simp at h1
  | cons nd rest ih =>
    intro ci acc s _ hlen hacc hpc hs1 hs2 hs4 hs5 hs6 hs7 hs8 hs9 ha7 hctr hebuf hsig hdig
    have hci : ci < htL layer := by simp at hlen; omega
    have hL_le : htL layer ≤ 24 := (htL_bounds layer).2
    have hhiLt : hiMaskOf acc.reverse < 2 ^ ci := by
      have := hiMaskOf_lt_pow acc.reverse
      simpa [hacc] using this
    have hnd : NarrAt s (chainIdxNat layer ob si ci) nd := by
      have h := hsig 0 (by simp)
      rwa [Nat.add_zero] at h
    have hiter := vtChain_iter layer tree leaf ob si ci (hiMaskOf acc.reverse) nd (vf ci)
      hl hlf hci hob hsi (hvf ci hci) hhiLt s hpc hs1 hs2 hs4 hs5 hs6 hs7 hs8 hs9 ha7 hctr hnd (hdig ci hci)
    have hsum_split : (∑ i ∈ Finset.range (nd :: rest).length, vf (ci + i)) =
        vf ci + ∑ i ∈ Finset.range rest.length, vf (ci + 1 + i) := by
      simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero]
      rw [Nat.add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro k _
      congr 1; omega
    cases rest with
    | nil =>
      have hci1 : ci + 1 = htL layer := by simp at hlen; omega
      have hnotlt : ¬ (ci + 1 < htL layer) := by omega
      simp only [verifyLeafM.goChains]
      have heq_bind : (chainM layer tree leaf ci (htW layer - 1 - vf ci) (vf ci) nd >>=
          fun e => pure (e :: acc).reverse) =
          (fun e => (e :: acc).reverse) <$> chainM layer tree leaf ci (htW layer - 1 - vf ci) (vf ci) nd := by
        rw [map_eq_bind_pure_comp]; rfl
      rw [heq_bind]
      refine (SimRun.map (fun e => (e :: acc).reverse) hiter).conseq
        (m₂ := 51 * (nd :: []).length + 26 * ∑ i ∈ Finset.range (nd :: []).length, vf (ci + i))
        (by rw [hsum_split]; simp) ?_
      rintro t endpoints cost ⟨e, ⟨htpc, _, ht23, hte0, hte1, hteprev, hregs, hmem, hst, hcy, hbl, hca⟩, rfl⟩ _
      have hrev : (e :: acc).reverse = acc.reverse ++ [e] := List.reverse_cons
      have hlen_rev : acc.reverse.length = ci := by simp [hacc]
      have hrev_len : (e :: acc).reverse.length = htL layer := by simp [hacc, hci1]
      have hhm : hiMaskOf (e :: acc).reverse = hiMaskOf acc.reverse + nodeHiBit e * 2 ^ ci := by
        rw [hrev, hiMaskOf_append_singleton]; simp [hacc]
      refine ⟨by simpa [hnotlt] using htpc, hrev_len,
        by rw [hhm]; exact ht23, ?_, hregs, hmem,
        by rw [hsum_split]; simp; omega,
        by rw [hsum_split]; simp; omega,
        by rw [hsum_split]; simp [hbl],
        by rw [hsum_split]; simp [hca]⟩
      intro j hj
      have hjL : j < htL layer := by rw [← hrev_len]; exact hj
      by_cases hjlt : j < ci
      · obtain ⟨hp0, hp1⟩ := hteprev j hjlt
        obtain ⟨he0, he1⟩ := hebuf j hjlt
        have hget : (e :: acc).reverse[j]'hj = acc.reverse[j]'(by rw [hlen_rev]; exact hjlt) := by
          simp only [hrev, List.getElem_append_left (by rw [hlen_rev]; exact hjlt)]
        rw [hget]; exact ⟨hp0.trans he0, hp1.trans he1⟩
      · have hjeq : j = ci := by omega
        subst j
        have hget : (e :: acc).reverse[ci]'hj = e := by
          simp only [hrev, List.getElem_append_right (by rw [hlen_rev])]
          simp [hlen_rev]
        rw [hget]; exact ⟨hte0, hte1⟩
    | cons nd' rest' =>
      have hci_lt : ci + 1 < htL layer := by simp at hlen; omega
      simp only [verifyLeafM.goChains]
      refine (SimRun.bind hiter (fun s1 e c₁ ⟨hs1_pc, hs1_22, hs1_23, hs1_e0, hs1_e1,
          hs1_prev, hregs1, hmem1, hst1, hcy1, hbl1, hca1⟩ _ => by
        have hrev : (e :: acc).reverse = acc.reverse ++ [e] := List.reverse_cons
        have hlen_rev : acc.reverse.length = ci := by simp [hacc]
        have hhm : hiMaskOf (e :: acc).reverse = hiMaskOf acc.reverse + nodeHiBit e * 2 ^ ci := by
          rw [hrev, hiMaskOf_append_singleton]; simp [hacc]
        have hacc' : (e :: acc).length = ci + 1 := by simp [hacc]
        have hs1_ebuf : ∀ j (hj : j < ci + 1),
            s1.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) =
              nodeLo0 ((e :: acc).reverse[j]'(by rw [List.length_reverse, hacc']; exact hj)) ∧
            s1.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) =
              nodeLo1 ((e :: acc).reverse[j]'(by rw [List.length_reverse, hacc']; exact hj)) := by
          intro j hj
          by_cases hjlt : j < ci
          · obtain ⟨hp0, hp1⟩ := hs1_prev j hjlt
            obtain ⟨he0, he1⟩ := hebuf j hjlt
            have hget : (e :: acc).reverse[j]'(by rw [List.length_reverse, hacc']; exact hj) =
                acc.reverse[j]'(by rw [hlen_rev]; exact hjlt) := by
              simp only [hrev, List.getElem_append_left (by rw [hlen_rev]; exact hjlt)]
            rw [hget]; exact ⟨hp0.trans he0, hp1.trans he1⟩
          · have hjeq : j = ci := by omega
            subst j
            have hget : (e :: acc).reverse[ci]'(by rw [List.length_reverse, hacc']; exact hj) = e := by
              simp only [hrev, List.getElem_append_right (by rw [hlen_rev])]
              simp [hlen_rev]
            rw [hget]; exact ⟨hs1_e0, hs1_e1⟩
        exact ih (ci + 1) (e :: acc) s1 (by simp) (by simp at hlen ⊢; omega) hacc'
          (by simpa [hci_lt] using hs1_pc)
          (by rw [hregs1 .x9 (by decide), hs1])
          (by rw [hregs1 .x18 (by decide), hs2])
          (by rw [hregs1 .x20 (by decide), hs4])
          (by rw [hregs1 .x21 (by decide), hs5])
          hs1_22 (by rw [hhm]; exact hs1_23)
          (by rw [hregs1 .x24 (by decide), hs8])
          (by rw [hregs1 .x25 (by decide), hs9])
          (by rw [hregs1 .x17 (by decide), ha7])
          (by rw [ctr_of_scratch hmem1, hctr])
          hs1_ebuf
          (fun j hj => by
            have hidx_eq : ci + 1 + j = ci + (j + 1) := by omega
            have hprev : NarrAt s (chainIdxNat layer ob si (ci + (j + 1))) (nd' :: rest')[j] :=
              hsig (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
            rw [hidx_eq]
            exact narr_of_scratch hmem1
              (chainIdxNat_lt hl (by simp only [List.length_cons] at hlen hj; omega) hob) hprev)
          (fun k hk => by rw [digits_of_scratch hmem1 (lt_of_lt_of_le hk hL_le), hdig k hk])
      )).conseq (m₂ := 51 * (nd :: nd' :: rest').length + 26 * ∑ i ∈ Finset.range (nd :: nd' :: rest').length, vf (ci + i))
        (by rw [hsum_split]; simp only [List.length_cons]; omega) ?_
      rintro t endpoints cost ⟨s1, e, c₁, c₂,
        ⟨_, _, _, _, _, _, hregs1, hmem1, hst1, hcy1, hbl1, hca1⟩, _,
        ⟨htpc, hlen', ht23, htebuf, hregs2, hmem2, hst2, hcy2, hbl2, hca2⟩, _, rfl⟩ _
      refine ⟨htpc, hlen', ht23, htebuf,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h),
        hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add]; rw [hsum_split]; simp only [List.length_cons] at hst2 ⊢; omega
      · simp only [ExecCost.add]; rw [hsum_split]; simp only [List.length_cons] at hcy2 ⊢; omega
      · simp only [ExecCost.add]; rw [hsum_split, hbl1, hbl2]
      · simp only [ExecCost.add]; rw [hsum_split, hca1, hca2]

/-! ============================================================================
    SECTION 5: Phase C — `htWotsLeafBlocks layer`-block leaf hash (`wireWotsLeaf`) + `hout_red(56)`
    ============================================================================ -/

private theorem vtCp_loop (L : Nat) (hL : L ≤ 24) :
    ∀ (rem done : Nat) (s : MachineState),
      1 ≤ rem → done + rem = 2 * L →
      s.pc = VT + BitVec.ofNat 64 (4 * 51) →
      s.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * done) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) →
      s.getReg .x29 = BitVec.ofNat 64 (8 * rem) →
      ∃ t : MachineState,
        Steps verifyImage s (6 * rem) (6 * rem) t ∧
        t.pc = VT + BitVec.ofNat 64 (4 * 57) ∧
        t.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 16 * L) ∧
        (∀ j < rem,
          t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + j))) =
          s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (done + j)))) ∧
        RegsPreserved [.x7, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1000 + 16 + 8 * done, 0x1000 + 16 + 16 * L)] s t := by
  have hsubCp : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 51)) vtBlkLeafCp :=
    CodeAt.sub codeAt_htVerTree_verify 51 6 (by rw [htVerTreeCode_len]; decide)
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro done s _ hdr hpc hx7 hx28 hx29
    have hsrc : s.getReg .x7 = BitVec.ofNat 64 (0x2800 + 8 * done) := by
      rw [hx7, show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add]
    have hdst : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 16 + 8 * done) := by
      rw [hx28, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add]
      congr 1; omega
    have hobl : vtSymLeafCp.res.obligs s := by
      simp only [Result.obligs, vtSymLeafCp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsrc, hdst,
        BitVec.add_zero]
      refine ⟨accessValid_of_nat _ 8
                (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
                (by rw [bv_ofNat_toNat_small (by omega)]; omega),
              accessValid_of_nat _ 8
                (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
                (by rw [bv_ofNat_toNat_small (by omega)]; omega)⟩
    have hst1 : Steps verifyImage s 6 6 _ := symRun_reloc vtSymLeafCp vtIndepLeafCp hsubCp s hpc hobl
    set s1 := vtSymLeafCp.res.st.toState s
      (vtSymLeafCp.res.pc.eval s + (VT + BitVec.ofNat 64 (4 * 51) - 0x1000#64))
    have hregs1 : RegsPreserved [.x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved vtPresLeafCp s _
    have hs1_x7 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, vtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval,
        hx7, BitVec.add_assoc, bv_ofNat_add]
      apply congrArg (ADDR_EBUF + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, vtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval,
        hx28, BitVec.add_assoc, bv_ofNat_add]
      apply congrArg (ADDR_HBUF + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (8 * rem') := by
      simp only [s1, SymState.toState_getReg, vtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx29]
      rw [bv_ofNat_add_neg8_small (by omega) (by omega)]
      rfl
    have hs1_eq : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) =
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * done)) := by
      simp only [s1, SymState.toState_getMem, vtSymLeafCp.res, memEval, Addr.eval, E.eval, hx7, hx28,
        BitVec.add_zero, ↓reduceIte]
    have hs1_ne : ∀ a : Word, a ≠ ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) →
        s1.getMem a = s.getMem a := by
      intro a hne
      simp only [s1, SymState.toState_getMem, vtSymLeafCp.res, memEval, Addr.eval, E.eval, hx28]
      simp [hne]
    have hrem_sub : BitVec.ofNat 64 (8 * (rem' + 1)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * rem') := by
      rw [bv_ofNat_add_neg8_small (by omega) (by omega)]; rfl
    cases rem' with
    | zero =>
      have hpc1 : s1.pc = VT + BitVec.ofNat 64 (4 * 57) := by
        simp only [s1, SymState.toState_pc, vtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval,
          hx29, hrem_sub, Nat.mul_zero]
        exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 51)) 0x18#64
      refine ⟨s1, hst1, hpc1, by rw [hs1_x28]; congr 2; omega, ?_, hregs1, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_eq
      · intro a ha
        have hout := ha (0x1000 + 16 + 8 * done, 0x1000 + 16 + 16 * L) (by simp)
        apply hs1_ne a
        intro heq; rw [heq, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)] at hout
        omega
    | succ rem'' =>
      have hne0 : BitVec.ofNat 64 (8 * (rem'' + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_small (by omega)] at this; simp at this
      have hpc1 : s1.pc = VT + BitVec.ofNat 64 (4 * 51) := by
        simp only [s1, SymState.toState_pc, vtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval,
          hx29, hrem_sub, bne_iff_ne, ne_eq, hne0, not_false_eq_true, ↓reduceIte]
        have h := bv_reloc_pc VT (BitVec.ofNat 64 (4 * 51)) 0#64
        simp only [BitVec.add_zero] at h; exact h
      obtain ⟨t, hst2, hpc2, ht28, htcopy, hregs2, hmem2⟩ :=
        ih (done + 1) s1 (by omega) (by omega) hpc1 hs1_x7 hs1_x28 hs1_x29
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), hpc2, ht28, ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), ?_⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          have hkeep := hmem2 (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_small (by omega)]
            omega)
          rw [hkeep, hs1_eq]
        | succ j' =>
          have h := htcopy j' (by omega)
          rw [show done + 1 + j' = done + (j' + 1) by omega] at h
          rw [h]
          apply hs1_ne
          intro heq; have := congrArg BitVec.toNat heq
          rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl,
              show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl,
              bv_ofNat_add, bv_ofNat_add,
              bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this
          omega
      · intro a ha
        have hout := ha (0x1000 + 16 + 8 * done, 0x1000 + 16 + 16 * L) (by simp)
        rw [hmem2 a (by
          intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; omega)]
        apply hs1_ne a
        intro heq; rw [heq, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)] at hout
        omega

private theorem vtZp_loop (NW : Nat) (hNW : NW ≤ 56) :
    ∀ (rem curWord : Nat) (s : MachineState),
      1 ≤ rem → curWord + rem = NW →
      s.pc = VT + BitVec.ofNat 64 (4 * 62) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (8 * curWord) →
      s.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 (8 * NW) →
      ∃ t : MachineState,
        Steps verifyImage s (3 * rem) (3 * rem) t ∧
        t.pc = VT + BitVec.ofNat 64 (4 * 65) ∧
        (∀ w, curWord ≤ w → w < NW → t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * w)) = 0#64) ∧
        RegsPreserved [.x28] s t ∧
        MemEqOutside [(0x1000 + 8 * curWord, 0x1000 + 8 * NW)] s t := by
  have hsubZp : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 62)) vtBlkLeafZp :=
    CodeAt.sub codeAt_htVerTree_verify 62 3 (by rw [htVerTreeCode_len]; decide)
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro curWord s _ hce hpc hx28 hx29
    have hdst : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 8 * curWord) := by
      rw [hx28, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add]
    have hobl : vtSymLeafZp.res.obligs s := by
      simp only [Result.obligs, vtSymLeafZp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hdst,
        BitVec.add_zero]
      exact accessValid_of_nat _ 8
        (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_small (by omega)]; omega)
    have hst1 : Steps verifyImage s 3 3 _ := symRun_reloc vtSymLeafZp vtIndepLeafZp hsubZp s hpc hobl
    set s1 := vtSymLeafZp.res.st.toState s
      (vtSymLeafZp.res.pc.eval s + (VT + BitVec.ofNat 64 (4 * 62) - 0x1000#64))
    have hregs1 : RegsPreserved [.x28] s s1 := SymState.regsPreserved vtPresLeafZp s _
    have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (8 * (curWord + 1)) := by
      simp only [s1, SymState.toState_getReg, vtSymLeafZp.res, RegFile.get, E.eval, BinOp.eval,
        hx28, BitVec.add_assoc, bv_ofNat_add]
      apply congrArg (ADDR_HBUF + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_eq : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * curWord)) = 0#64 := by
      simp only [s1, SymState.toState_getMem, vtSymLeafZp.res, memEval, Addr.eval, E.eval, hx28,
        BitVec.add_zero, ↓reduceIte]
    have hs1_ne : ∀ a : Word, a ≠ ADDR_HBUF + BitVec.ofNat 64 (8 * curWord) → s1.getMem a = s.getMem a := by
      intro a hne
      simp only [s1, SymState.toState_getMem, vtSymLeafZp.res, memEval, Addr.eval, E.eval, hx28]
      simp [hne]
    have hult : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (8 * curWord) + 8#64)
        (ADDR_HBUF + BitVec.ofNat 64 (8 * NW)) = decide (curWord + 1 < NW) := by
      rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, BitVec.add_assoc,
          show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add, bv_ofNat_add, bv_ofNat_add,
          bv_ofNat_ult_small (by omega) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    cases rem' with
    | zero =>
      have hnotlt : ¬ (curWord + 1 < NW) := by omega
      have hpc1 : s1.pc = VT + BitVec.ofNat 64 (4 * 65) := by
        simp only [s1, SymState.toState_pc, vtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval,
          hx28, hx29, hult, hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 62)) 0xc#64
      refine ⟨s1, hst1, hpc1, ?_, hregs1, ?_⟩
      · intro w hlo hhi
        have hweq : w = curWord := by omega
        subst hweq; exact hs1_eq
      · intro a ha
        have hout := ha (0x1000 + 8 * curWord, 0x1000 + 8 * NW) (by simp)
        apply hs1_ne a
        intro heq; rw [heq, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)] at hout
        omega
    | succ rem'' =>
      have hlt : curWord + 1 < NW := by omega
      have hpc1 : s1.pc = VT + BitVec.ofNat 64 (4 * 62) := by
        simp only [s1, SymState.toState_pc, vtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval,
          hx28, hx29, hult, hlt, decide_true, ↓reduceIte]
        have h := bv_reloc_pc VT (BitVec.ofNat 64 (4 * 62)) 0#64
        simp only [BitVec.add_zero] at h; exact h
      obtain ⟨t, hst2, hpc2, htzero, hregs2, hmem2⟩ :=
        ih (curWord + 1) s1 (by omega) (by omega) hpc1 hs1_x28 (by rw [hregs1 .x29 (by decide), hx29])
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), hpc2, ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), ?_⟩
      · intro w hlo hhi
        by_cases hweq : w = curWord
        · subst w
          have hkeep := hmem2 (ADDR_HBUF + BitVec.ofNat 64 (8 * curWord)) (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_small (by omega)]
            omega)
          rw [hkeep, hs1_eq]
        · exact htzero w (by omega) hhi
      · intro a ha
        have hout := ha (0x1000 + 8 * curWord, 0x1000 + 8 * NW) (by simp)
        rw [hmem2 a (by
          intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; omega)]
        apply hs1_ne a
        intro heq; rw [heq, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)] at hout
        omega

private def vtLeafClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x22, .x23, .x28, .x29, .x30]

/-- `HOUT` holds the raw answer `ans` (all four doublewords). -/
def HoutAt (s : MachineState) (ans : BitVec 256) : Prop :=
  s.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
  s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
  s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
  s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64

theorem HoutAt.of_memEq {s t : MachineState} {ans : BitVec 256}
    (hm : ∀ a, t.getMem a = s.getMem a) (h : HoutAt s ans) : HoutAt t ans :=
  ⟨by rw [hm]; exact h.1, by rw [hm]; exact h.2.1, by rw [hm]; exact h.2.2.1, by rw [hm]; exact h.2.2.2⟩

theorem HoutAt.writeHash {s : MachineState} (ans : BitVec 256) (h12 : s.getReg .x12 = ADDR_HOUT) :
    HoutAt (writeHash s ans) ans := by
  have hw := writeHash_getMem_words s ans
  rw [h12] at hw
  unfold HoutAt
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩

/-- Memory-only effect of the two `hout_red` stages and the post blocks: none. -/
private theorem vtLeafHash_spec (layer tree leaf : Nat) (endpoints : List Node)
    (hl : layer < 4) (hlf : leaf < 4096)
    (hlen : endpoints.length = htL layer)
    (s : MachineState)
    (hpc : s.pc = VT + BitVec.ofNat 64 (4 * 37))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (hiMaskOf endpoints))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (htL layer))
    (hebuf : ∀ j (hj : j < endpoints.length),
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = nodeLo0 endpoints[j] ∧
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = nodeLo1 endpoints[j]) :
    SimRun verifyImage s (hQuery (wireWotsLeaf layer tree leaf endpoints))
      (37 + 6 * htL layer + 24 * htWotsLeafBlocks layer)
      (fun t ans cost =>
        t.pc = VT + BitVec.ofNat 64 (4 * 74) ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
        HoutAt t ans ∧
        t.getReg .x22 = 0#64 ∧
        t.getReg .x23 = BitVec.ofNat 64 leaf ∧
        RegsPreserved vtLeafClob s t ∧
        MemEqOutside htVerTreeScratchMem s t ∧
        cost = ⟨37 + 6 * htL layer + 24 * htWotsLeafBlocks layer,
          39 + 6 * htL layer + 154 * htWotsLeafBlocks layer, htWotsLeafBlocks layer, 1⟩) := by
  have hLB : 2 + 2 * htL layer ≤ 8 * htWotsLeafBlocks layer := htWotsLeafBlocks_words layer
  have hB_ge : 1 ≤ htWotsLeafBlocks layer := one_le_htWotsLeafBlocks layer
  have hB_le : htWotsLeafBlocks layer ≤ 6 := htWotsLeafBlocks_le layer
  have hpad : (BitVec.ofNat 64 (htL layer * 2 ^ 4) + 79#64) &&& 0xffffffffffffffc0#64 =
      BitVec.ofNat 64 (64 * htWotsLeafBlocks layer) := leafPadLen_eq layer
  set L := htL layer
  set B := htWotsLeafBlocks layer with hBdef
  have hL_ge : 1 ≤ L := (htL_bounds layer).1
  have hL_le : L ≤ 24 := (htL_bounds layer).2
  have hsubHdr : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 37)) vtBlkLeafHdr :=
    CodeAt.sub codeAt_htVerTree_verify 37 14 (by rw [htVerTreeCode_len]; decide)
  have hsubZpTest : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 57)) vtBlkLeafZpTest :=
    CodeAt.sub codeAt_htVerTree_verify 57 5 (by rw [htVerTreeCode_len]; decide)
  have hsubPre : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 65)) vtBlkLeafPre :=
    CodeAt.sub codeAt_htVerTree_verify 65 4 (by rw [htVerTreeCode_len]; decide)
  have hsubLi : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 70)) vtBlkLi56 :=
    CodeAt.sub codeAt_htVerTree_verify 70 1 (by rw [htVerTreeCode_len]; decide)
  have hsubPost : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 72)) vtBlkLeafPost :=
    CodeAt.sub codeAt_htVerTree_verify 72 2 (by rw [htVerTreeCode_len]; decide)
  have hecall_code : htVerTreeCode[69]? = some 0x00000073#32 := rfl
  -- 1. [37..50] header + copy setup
  have hoblHdr : vtSymLeafHdr.res.obligs s := by
    simp only [Result.obligs, vtSymLeafHdr.res, Oblig.all]
    try decide
  have hstHdr : Steps verifyImage s 14 14 _ := symRun_reloc vtSymLeafHdr vtIndepLeafHdr hsubHdr s hpc hoblHdr
  set s1 := vtSymLeafHdr.res.st.toState s
    (vtSymLeafHdr.res.pc.eval s + (VT + BitVec.ofNat 64 (4 * 37) - 0x1000#64))
  have hpc1 : s1.pc = VT + BitVec.ofNat 64 (4 * 51) := by
    simp only [s1, SymState.toState_pc, vtSymLeafHdr.res, E.eval]
    exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 37)) 0x38#64
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s1 := SymState.regsPreserved vtPresLeafHdr s _
  have hs1_x6 : s1.getReg .x6 = ADDR_HBUF := by simp [s1, vtSymLeafHdr.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_m0 : s1.getMem ADDR_HBUF =
      packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF layer leaf 0 0 (hiMaskOf endpoints) := by
    have h12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have h16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have h40 : (40#64 : Word).toNat % 64 = 40 := rfl
    simp only [s1, SymState.toState_getMem, vtSymLeafHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs1, hs4, hs7, h12, h16, h40, ADDR_HBUF, ↓reduceIte]
    exact packHdr0_wotsLeaf layer leaf endpoints (by omega) hlf (by omega)
  have hs1_m8 : s1.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree := by
    simp only [s1, SymState.toState_getMem, vtSymLeafHdr.res, memEval, Addr.eval, E.eval,
      hs2, ADDR_HBUF]
    rfl
  have hs1_mne : ∀ a : Word, a ≠ ADDR_HBUF → a ≠ ADDR_HBUF + 8#64 → s1.getMem a = s.getMem a := by
    intro a h0 h8
    simp only [s1, SymState.toState_getMem, vtSymLeafHdr.res, memEval, Addr.eval, E.eval]
    simp [ADDR_HBUF] at h0 h8
    simp [h0, h8]
  have hs1_x7 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * 0) := by
    simp [s1, vtSymLeafHdr.res, RegFile.get, E.eval, ADDR_EBUF]
  have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * 0) := by
    simp [s1, vtSymLeafHdr.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (8 * (2 * L)) := by
    have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
    simp only [s1, SymState.toState_getReg, vtSymLeafHdr.res, RegFile.get, E.eval, BinOp.eval,
      hs8, hsh4, bv_ofNat_shl]
    congr 1; omega
  -- 2. [51..56] copy 2*L doublewords from EBUF to HBUF+16
  obtain ⟨s2, hstCp, hpc2, hs2_x28, hs2_copy, hregs2, hmem2⟩ :=
    vtCp_loop L hL_le (2 * L) 0 s1 (by omega) (by omega) hpc1 hs1_x7 hs1_x28 hs1_x29
  -- 3. [57..61] pad length + zero-pad check, [62..64] zero-pad loop
  have hstZpT : Steps verifyImage s2 5 5 _ := symRun_reloc vtSymLeafZpTest vtIndepLeafZpTest hsubZpTest s2 hpc2 trivial
  set s3 := vtSymLeafZpTest.res.st.toState s2
    (vtSymLeafZpTest.res.pc.eval s2 + (VT + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have hregs3 : RegsPreserved [.x11, .x29] s2 s3 := SymState.regsPreserved vtPresLeafZpTest s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil vtMemNilLeafZpTest s2 _
  have hs2_x6 : s2.getReg .x6 = ADDR_HBUF := by rw [hregs2 .x6 (by decide), hs1_x6]
  have hs2_x24 : s2.getReg .x24 = BitVec.ofNat 64 L := by
    rw [hregs2 .x24 (by decide), hregs1 .x24 (by decide), hs8]
  have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 (64 * B) := by
    simp only [s3, SymState.toState_getReg, vtSymLeafZpTest.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x24, hsh4, bv_ofNat_shl]
    exact hpad
  have hs3_x28 : s3.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (8 * (2 + 2 * L)) := by
    rw [hregs3 .x28 (by decide), hs2_x28]; congr 2; omega
  have hs3_x29 : s3.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 (8 * (8 * B)) := by
    rw [show 8 * (8 * B) = 64 * B by omega]
    simp only [s3, SymState.toState_getReg, vtSymLeafZpTest.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x6, hs2_x24, hsh4, bv_ofNat_shl, hpad]
  have hult_zpt : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (16 + 16 * L)) (ADDR_HBUF + BitVec.ofNat 64 (64 * B)) =
      decide (2 + 2 * L < 8 * B) := by
    rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl,
        bv_ofNat_add, bv_ofNat_add, bv_ofNat_ult_small (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have hzp_done : ∃ s4 : MachineState,
      Steps verifyImage s3 (3 * (8 * B - 2 - 2 * L)) (3 * (8 * B - 2 - 2 * L)) s4 ∧
      s4.pc = VT + BitVec.ofNat 64 (4 * 65) ∧
      (∀ w, 2 + 2 * L ≤ w → w < 8 * B → s4.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * w)) = 0#64) ∧
      RegsPreserved [.x28] s3 s4 ∧
      MemEqOutside [(0x1000 + 8 * (2 + 2 * L), 0x1000 + 8 * (8 * B))] s3 s4 := by
    by_cases hlt : 2 + 2 * L < 8 * B
    · have hpc3 : s3.pc = VT + BitVec.ofNat 64 (4 * 62) := by
        simp only [s3, SymState.toState_pc, vtSymLeafZpTest.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2_x28, hs2_x6, hs2_x24, hsh4, bv_ofNat_shl, hpad, hult_zpt, hlt, decide_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 57)) 0x14#64
      exact vtZp_loop (8 * B) (by omega) (8 * B - 2 - 2 * L) (2 + 2 * L) s3 (by omega) (by omega)
        hpc3 hs3_x28 hs3_x29
    · have h0 : 8 * B - 2 - 2 * L = 0 := by omega
      have hpc3 : s3.pc = VT + BitVec.ofNat 64 (4 * 65) := by
        simp only [s3, SymState.toState_pc, vtSymLeafZpTest.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2_x28, hs2_x6, hs2_x24, hsh4, bv_ofNat_shl, hpad, hult_zpt, hlt, decide_false, Bool.not_false,
          ↓reduceIte]
        exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 57)) 0x20#64
      rw [h0, Nat.mul_zero]
      exact ⟨s3, Steps.refl _, hpc3, fun w hlo hhi => by omega, RegsPreserved.refl _ _, MemEqOutside.refl _ _⟩
  obtain ⟨s4, hstZp, hpc4, hs4_zero, hregs4, hmem4⟩ := hzp_done
  -- 4. [65..68] pre-ecall setup
  have hstPre : Steps verifyImage s4 4 4 _ := symRun_reloc vtSymLeafPre vtIndepLeafPre hsubPre s4 hpc4 trivial
  set s5 := vtSymLeafPre.res.st.toState s4
    (vtSymLeafPre.res.pc.eval s4 + (VT + BitVec.ofNat 64 (4 * 65) - 0x1000#64))
  have hpc5 : s5.pc = VT + BitVec.ofNat 64 (4 * 69) := by
    simp only [s5, SymState.toState_pc, vtSymLeafPre.res, E.eval]
    exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 65)) 0x10#64
  have hregs5 : RegsPreserved [.x5, .x10, .x12] s4 s5 := SymState.regsPreserved vtPresLeafPre s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil vtMemNilLeafPre s4 _
  have hs5_x5 : s5.getReg .x5 = 0#64 := by simp [s5, vtSymLeafPre.res, RegFile.get, E.eval]
  have hs5_x10 : s5.getReg .x10 = ADDR_HBUF := by simp [s5, vtSymLeafPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs5_x11 : s5.getReg .x11 = BitVec.ofNat 64 (64 * B) := by
    rw [hregs5 .x11 (by decide), hregs4 .x11 (by decide), hs3_x11]
  have hs5_x12 : s5.getReg .x12 = ADDR_HOUT := by simp [s5, vtSymLeafPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hregs_s5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30] s s5 := by
    refine RegsPreserved.trans_same ?_ (hregs5.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs4.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs3.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs2.mono (by decide))
    exact hregs1.mono (by decide)
  have hmem_s5_scratch : MemEqOutside htVerTreeScratchMem s s5 := by
    intro a ha
    have hout := ha (0x1000, 0x11c0) (by simp [htVerTreeScratchMem])
    rw [hmem5 a, hmem4 a (by
      intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; omega),
      hmem3 a, hmem2 a (by
      intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; omega)]
    exact hs1_mne a
      (by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout)
      (by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout)
  -- 5. [69] ecall hash (`B` blocks)
  have hfEcall : fetch verifyImage s5 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_htVerTree_verify 69 _ hecall_code s5 hpc5, decode_ecall]
  have hvalid : hashArgumentsValid s5 = true :=
    hashArgumentsValid_of s5 ADDR_HBUF ADDR_HOUT B hs5_x10 hs5_x11 hs5_x12 hB_ge
      (by decide) (by rw [show ADDR_HBUF.toNat = 0x1000 by rfl]; unfold MEMORY_BYTES; omega)
      (by decide) (by decide)
  have hquery : hashInput s5 = wireWotsLeaf layer tree leaf endpoints := by
    rw [hashInput_eq_mkQuery s5 ADDR_HBUF B hB_ge hs5_x10 hs5_x11 (by decide)
      (by rw [show ADDR_HBUF.toNat = 0x1000 by rfl]; omega)]
    unfold wireWotsLeaf wireCircuit
    apply mkQuery_congr; intro w hw
    rw [hmem5]
    by_cases hw0 : w = 0
    · subst hw0
      simp only [Nat.mul_zero, BitVec.add_zero, ↓reduceIte]
      rw [hmem4 ADDR_HBUF (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            simp [ADDR_HBUF]),
          hmem3 ADDR_HBUF, hmem2 ADDR_HBUF (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            simp [ADDR_HBUF]),
          hs1_m0]
    · by_cases hw1 : w = 1
      · subst hw1
        simp only [Nat.mul_one, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
        rw [hmem4 (ADDR_HBUF + 8#64) (by
              intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
              simp [ADDR_HBUF]; omega),
            hmem3 (ADDR_HBUF + 8#64), hmem2 (ADDR_HBUF + 8#64) (by
              intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
              simp [ADDR_HBUF]),
            hs1_m8]
      · simp only [hw0, hw1, ↓reduceIte]
        by_cases hwin : w < 2 + 2 * L
        · have hkeep4 := hmem4 (ADDR_HBUF + BitVec.ofNat 64 (8 * w)) (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_small (by omega)]
            omega)
          rw [hkeep4, hmem3]
          have hcp := hs2_copy (w - 2) (by omega)
          simp only [Nat.zero_add, show 16 + 8 * (w - 2) = 8 * w by omega] at hcp
          rw [hcp, hs1_mne _
            (by intro h; have := congrArg BitVec.toNat h
                rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_small (by omega)] at this
                simp [ADDR_HBUF] at this; omega)
            (by intro h; have := congrArg BitVec.toNat h
                rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_small (by omega)] at this
                simp [ADDR_HBUF] at this; omega)]
          have hidx_lt : (w - 2) / 2 < endpoints.length := by rw [hlen]; omega
          obtain ⟨he0, he1⟩ := hebuf ((w - 2) / 2) hidx_lt
          unfold nodesPayloadWord
          rw [List.getElem?_eq_getElem hidx_lt]
          by_cases heven : (w - 2) % 2 = 0
          · simp only [heven, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) by omega]; exact he0
          · simp only [heven, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) + 8 by omega]; exact he1
        · rw [hs4_zero w (by omega) hw]
          unfold nodesPayloadWord
          rw [List.getElem?_eq_none (by rw [hlen]; omega)]
          rfl
  have hpre_eq : 14 + 6 * (2 * L) + 5 + 3 * (8 * B - 2 - 2 * L) + 4 = 17 + 6 * L + 24 * B := by omega
  have hstAllPre : Steps verifyImage s (17 + 6 * L + 24 * B) (17 + 6 * L + 24 * B) s5 :=
    Steps.of_eq ((((hstHdr.trans hstCp).trans hstZpT).trans hstZp).trans hstPre) hpre_eq hpre_eq
  have hPreHash := SimRun.steps_then hstAllPre (SimRun.of_hash hfEcall hs5_x5 hvalid hquery)
  -- 6. [70..71] `li a0, 56; call hout_red`, [72..73] `s6 = 0, s7 = leaf`
  have hAll := SimRun.then_exists (k := 19) (cyc := 22) hPreHash
    (Q := fun u ans _ w =>
      w.pc = VT + BitVec.ofNat 64 (4 * 74) ∧
      w.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
      w.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
      w.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      w.getReg .x22 = 0#64 ∧ w.getReg .x23 = u.getReg .x20 ∧
      RegsPreserved (.x22 :: .x23 :: .x1 :: .x10 :: houtRedClob) u w ∧
      (∀ a, w.getMem a = u.getMem a))
    (fun u ans c₁ hP _ => by
      obtain ⟨c', ⟨hu, _⟩, _, _⟩ := hP
      have hupc : u.pc = VT + BitVec.ofNat 64 (4 * 70) := by
        rw [hu, writeHash_pc, hpc5, BitVec.add_assoc]; rfl
      have hH : HoutAt u ans := by rw [hu]; exact HoutAt.writeHash ans hs5_x12
      obtain ⟨v, hstR, hpcv, hv14, hv15, hv16, hregsv, hmemv⟩ :=
        vtRed_spec 70 (by norm_num) hsubLi vtCallHrLeaf u hupc ans hH.1 hH.2.1 hH.2.2.1 (by decide)
      have hstP : Steps verifyImage v 2 2 _ := symRun_reloc vtSymLeafPost vtIndepLeafPost hsubPost v hpcv trivial
      set w := vtSymLeafPost.res.st.toState v
        (vtSymLeafPost.res.pc.eval v + (VT + BitVec.ofNat 64 (4 * 72) - 0x1000#64)) with hw
      have hregsP : RegsPreserved [.x22, .x23] v w := SymState.regsPreserved vtPresLeafPost v _
      refine ⟨w, Steps.of_eq (hstR.trans hstP) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hw, SymState.toState_pc, vtSymLeafPost.res, E.eval]
        exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 72)) 8#64
      · rw [hregsP .x14 (by decide), hv14]
      · rw [hregsP .x15 (by decide), hv15]
      · rw [hregsP .x16 (by decide), hv16]
      · simp [hw, vtSymLeafPost.res, RegFile.get, E.eval]
      · simp only [hw, SymState.toState_getReg, vtSymLeafPost.res, RegFile.get, E.eval]
        rw [hregsv .x20 (by decide)]
      · refine RegsPreserved.trans_same ?_ (hregsP.mono (by decide))
        exact hregsv.mono (by decide)
      · intro a; rw [SymState.memEq_of_nil vtMemNilLeafPost v _ a, hmemv])
  refine hAll.conseq (m₂ := 37 + 6 * L + 24 * B) (by omega) ?_
  rintro t ans cost ⟨u, c₁, ⟨c', ⟨hu, rfl⟩, _, rfl⟩, _, ⟨htpc, ht14, ht15, ht16, ht22, ht23, hregsQ, hmemQ⟩, rfl⟩ _
  have hH : HoutAt u ans := by rw [hu]; exact HoutAt.writeHash ans hs5_x12
  have hmem_wh : MemEqOutside htVerTreeScratchMem s5 u := by
    rw [hu]
    apply writeHash_memEqOutside
    intro k hk addr haddr heq
    have hout := haddr (0x1200, 0x1220) (by simp [htVerTreeScratchMem])
    rw [heq, hs5_x12] at hout
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [ADDR_HOUT] at hout
  have hu20 : u.getReg .x20 = BitVec.ofNat 64 leaf := by
    rw [hu, writeHash_getReg, hregs_s5 .x20 (by decide), hs4]
  refine ⟨htpc, ht14, ht15, ht16, HoutAt.of_memEq hmemQ hH, ht22, by rw [ht23, hu20], ?_, ?_, ?_⟩
  · refine RegsPreserved.trans_same ?_ (hregsQ.mono (by decide))
    refine RegsPreserved.trans_same ?_ (by rw [hu]; exact writeHash_regsPreserved _ _ _)
    exact hregs_s5.mono (by decide)
  · intro a ha; rw [hmemQ a, hmem_wh a ha, hmem_s5_scratch a ha]
  · simp only [ExecCost.add, blocks_wireWotsLeaf, ORACLE_QUERY_RISCV_CYCLES, ExecCost.mk.injEq, ← hBdef]
    exact ⟨by omega, by omega, by omega, trivial⟩

/-! ============================================================================
    SECTION 5b: `store_child` (`17` insns at `0x1f54`): ordered merged-root children → `CHILD`
    ============================================================================ -/

/-- `CHILD = [0x2a40, 0x2a78)` holds the ordered children `ch = (left, right)` of a merged root in node
    register form (`lo0`, `lo1`, `hi` at `+0, +8, +16` and `+32, +40, +48`). -/
def ChildAt (s : MachineState) (ch : Node × Node) : Prop :=
  s.getMem ADDR_CHILD = nodeLo0 ch.1 ∧
  s.getMem (ADDR_CHILD + 8#64) = nodeLo1 ch.1 ∧
  s.getMem (ADDR_CHILD + 16#64) = BitVec.ofNat 64 (nodeHiBit ch.1) ∧
  s.getMem (ADDR_CHILD + 32#64) = nodeLo0 ch.2 ∧
  s.getMem (ADDR_CHILD + 40#64) = nodeLo1 ch.2 ∧
  s.getMem (ADDR_CHILD + 48#64) = BitVec.ofNat 64 (nodeHiBit ch.2)

theorem ChildAt.of_memEq {s t : MachineState} {ch : Node × Node}
    (hm : ∀ a, t.getMem a = s.getMem a) (h : ChildAt s ch) : ChildAt t ch := by
  obtain ⟨h0, h8, h16, h32, h40, h48⟩ := h
  exact ⟨by rw [hm]; exact h0, by rw [hm]; exact h8, by rw [hm]; exact h16,
    by rw [hm]; exact h32, by rw [hm]; exact h40, by rw [hm]; exact h48⟩

/-- `ChildAt` survives any run whose memory footprint avoids `CHILD = [0x2a40, 0x2a78)`. -/
theorem ChildAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {ch : Node × Node}
    (hm : MemEqOutside ranges s t) (hr : ∀ r ∈ ranges, r.2 ≤ 0x2a40 ∨ 0x2a78 ≤ r.1)
    (h : ChildAt s ch) : ChildAt t ch := by
  have key : ∀ a : Word, 0x2a40 ≤ a.toNat → a.toNat < 0x2a78 → t.getMem a = s.getMem a :=
    fun a h1 h2 => hm a (fun r hrr => by have := hr r hrr; omega)
  obtain ⟨h0, h8, h16, h32, h40, h48⟩ := h
  exact ⟨by rw [key _ (by decide) (by decide)]; exact h0, by rw [key _ (by decide) (by decide)]; exact h8,
    by rw [key _ (by decide) (by decide)]; exact h16, by rw [key _ (by decide) (by decide)]; exact h32,
    by rw [key _ (by decide) (by decide)]; exact h40, by rw [key _ (by decide) (by decide)]; exact h48⟩

/-- The `17` RV64IM instructions of `store_child` (`0x1f80..0x1fc4`, words `992..1008`). -/
def storeChildCode : List (BitVec 32) := [
  0x00003337#32, 0xa4030313#32, 0x02029063#32, 0x01c33023#32, 0x01d33423#32, 0x01e33823#32,
  0x02e33023#32, 0x02f33423#32, 0x03033823#32, 0x00008067#32, 0x00e33023#32, 0x00f33423#32,
  0x01033823#32, 0x03c33023#32, 0x03d33423#32, 0x03e33823#32, 0x00008067#32]

theorem storeChildCode_len : storeChildCode.length = 17 := rfl

set_option maxRecDepth 100000 in
theorem storeChildCode_eq : AutoLayout.VR_CODE_store_child = storeChildCode := rfl

theorem codeAt_storeChild_verify : CodeAt verifyImage AutoLayout.VR_PC_store_child storeChildCode :=
  storeChildCode_eq ▸ AutoLayout.codeAt_VR_store_child

private def scBlk0 : List (BitVec 32) := (storeChildCode.drop 0).take 3
private def scBlkL : List (BitVec 32) := (storeChildCode.drop 3).take 6
private def scBlkR : List (BitVec 32) := (storeChildCode.drop 10).take 6
shrincs_block scSym0 := symRun {} scBlk0 0x1000#64 4
shrincs_block scSymL := symRun {} scBlkL 0x1000#64 8
shrincs_block scSymR := symRun {} scBlkR 0x1000#64 8
private theorem scIndep0 : allPcIndep scBlk0 = true := rfl
private theorem scIndepL : allPcIndep scBlkL = true := rfl
private theorem scIndepR : allPcIndep scBlkR = true := rfl
private theorem scPres0 : regFilePreserved [.x6] scSym0.res.st.regs = true := rfl
private theorem scPresL : regFilePreserved [] scSymL.res.st.regs = true := rfl
private theorem scPresR : regFilePreserved [] scSymR.res.st.regs = true := rfl
private theorem scMemNil0 : scSym0.res.st.mem = [] := rfl

private abbrev SC : Word := AutoLayout.VR_PC_store_child

/-- `store_child`: with the current node in `t3..t5`, its sibling in `a4..a6` and `t0 = b ∈ {0, 1}`
    (`1` iff the current node is the right child), writes `CHILD[0] = left`, `CHILD[1] = right`
    (`10` steps / `10` cycles) and returns. Only `t1` is clobbered; only `CHILD` is written. -/
theorem storeChild_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_store_child)
    (cur sib : Node) (b : Nat) (hb : b < 2)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 b)
    (h28 : s.getReg .x28 = nodeLo0 cur) (h29 : s.getReg .x29 = nodeLo1 cur)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit cur))
    (h14 : s.getReg .x14 = nodeLo0 sib) (h15 : s.getReg .x15 = nodeLo1 sib)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib)) :
    ∃ t : MachineState,
      Steps verifyImage s 10 10 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      ChildAt t (if b = 0 then (cur, sib) else (sib, cur)) ∧
      RegsPreserved [.x6] s t ∧
      MemEqOutside childMem s t := by
  have hsub0 : CodeAt verifyImage SC scBlk0 := by
    simpa [scBlk0] using CodeAt.sub codeAt_storeChild_verify 0 3 (by rw [storeChildCode_len]; decide)
  have hsubL : CodeAt verifyImage (SC + BitVec.ofNat 64 (4 * 3)) scBlkL :=
    CodeAt.sub codeAt_storeChild_verify 3 6 (by rw [storeChildCode_len]; decide)
  have hsubR : CodeAt verifyImage (SC + BitVec.ofNat 64 (4 * 10)) scBlkR :=
    CodeAt.sub codeAt_storeChild_verify 10 6 (by rw [storeChildCode_len]; decide)
  have hst0 : Steps verifyImage s 3 3 _ := symRun_reloc scSym0 scIndep0 hsub0 s hpc trivial
  set u := scSym0.res.st.toState s (scSym0.res.pc.eval s + (SC - 0x1000#64)) with hu
  have hregs0 : RegsPreserved [.x6] s u := SymState.regsPreserved scPres0 s _
  have hmem0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil scMemNil0 s _
  have hu6 : u.getReg .x6 = ADDR_CHILD := by simp [hu, scSym0.res, RegFile.get, E.eval, ADDR_CHILD]
  have hne : ∀ a : Word, (∀ rng ∈ childMem, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) →
      ∀ k ∈ ([0, 8, 16, 32, 40, 48] : List Nat), a ≠ ADDR_CHILD + BitVec.ofNat 64 k := by
    intro a ha k hk heq
    have hout := ha (0x2a40, 0x2a78) (by simp [childMem])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rw [heq] at hout
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ADDR_CHILD] at hout
  have hret_pc : ∀ v : MachineState, RegsPreserved [] u v →
      (v.setPC (v.getReg .x1 &&& ~~~1#64)).pc = s.getReg .x1 &&& ~~~1#64 := by
    intro v hv
    change v.getReg .x1 &&& ~~~1#64 = _
    rw [hv .x1 (by simp), hregs0 .x1 (by decide)]
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · -- left child: fall through to `+0xc`
    have hupc : u.pc = SC + BitVec.ofNat 64 (4 * 3) := by
      simp only [hu, SymState.toState_pc, scSym0.res, E.eval, CmpOp.eval, h5]
      exact bv_reloc_pc0 SC 0xc#64
    have hobl : scSymL.res.obligs u := by
      simp only [Result.obligs, scSymL.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu6, ADDR_CHILD]
      decide
    have hstL : Steps verifyImage u 6 6 _ := symRun_reloc scSymL scIndepL hsubL u hupc hobl
    set v := scSymL.res.st.toState u (scSymL.res.pc.eval u + (SC + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
      with hv
    have hvpc : v.pc = SC + BitVec.ofNat 64 (4 * 9) := by
      simp only [hv, SymState.toState_pc, scSymL.res, E.eval]
      exact bv_reloc_pc SC (BitVec.ofNat 64 (4 * 3)) 0x18#64
    have hregsv : RegsPreserved [] u v := SymState.regsPreserved scPresL u _
    have hstRet := Steps.of_ret codeAt_storeChild_verify 9 rfl v hvpc
    have hvm : ∀ a, v.getMem a = memEval u scSymL.res.st.mem a := fun a => SymState.toState_getMem _ _ _ a
    refine ⟨_, Steps.of_eq ((hst0.trans hstL).trans hstRet) rfl rfl, hret_pc v hregsv, ?_, ?_, ?_⟩
    · simp only [↓reduceIte, ChildAt, MachineState.getMem_setPC, hvm]
      simp only [scSymL.res, memEval, Addr.eval, E.eval, hu6, hregs0 .x28 (by decide), hregs0 .x29 (by decide),
        hregs0 .x30 (by decide), hregs0 .x14 (by decide), hregs0 .x15 (by decide), hregs0 .x16 (by decide),
        h28, h29, h30, h14, h15, h16, ADDR_CHILD]
      simp
    · intro r hr; rw [MachineState.getReg_setPC, hregsv r (by simp), hregs0 r hr]
    · intro a ha
      have hn := hne a ha
      rw [MachineState.getMem_setPC, hvm]
      simp only [scSymL.res, memEval, Addr.eval, E.eval, hu6]
      rw [if_neg (hn 48 (by simp)), if_neg (hn 40 (by simp)), if_neg (hn 32 (by simp)),
        if_neg (hn 16 (by simp)), if_neg (hn 8 (by simp)), if_neg (hn 0 (by simp)), hmem0]
  · -- right child: branch to `sc_right` (`+0x28`)
    have hupc : u.pc = SC + BitVec.ofNat 64 (4 * 10) := by
      simp only [hu, SymState.toState_pc, scSym0.res, E.eval, CmpOp.eval, h5]
      exact bv_reloc_pc0 SC 0x28#64
    have hobl : scSymR.res.obligs u := by
      simp only [Result.obligs, scSymR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu6, ADDR_CHILD]
      decide
    have hstR : Steps verifyImage u 6 6 _ := symRun_reloc scSymR scIndepR hsubR u hupc hobl
    set v := scSymR.res.st.toState u (scSymR.res.pc.eval u + (SC + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
      with hv
    have hvpc : v.pc = SC + BitVec.ofNat 64 (4 * 16) := by
      simp only [hv, SymState.toState_pc, scSymR.res, E.eval]
      exact bv_reloc_pc SC (BitVec.ofNat 64 (4 * 10)) 0x18#64
    have hregsv : RegsPreserved [] u v := SymState.regsPreserved scPresR u _
    have hstRet := Steps.of_ret codeAt_storeChild_verify 16 rfl v hvpc
    have hvm : ∀ a, v.getMem a = memEval u scSymR.res.st.mem a := fun a => SymState.toState_getMem _ _ _ a
    refine ⟨_, Steps.of_eq ((hst0.trans hstR).trans hstRet) rfl rfl, hret_pc v hregsv, ?_, ?_, ?_⟩
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, ChildAt, MachineState.getMem_setPC, hvm]
      simp only [scSymR.res, memEval, Addr.eval, E.eval, hu6, hregs0 .x28 (by decide), hregs0 .x29 (by decide),
        hregs0 .x30 (by decide), hregs0 .x14 (by decide), hregs0 .x15 (by decide), hregs0 .x16 (by decide),
        h28, h29, h30, h14, h15, h16, ADDR_CHILD]
      simp
    · intro r hr; rw [MachineState.getReg_setPC, hregsv r (by simp), hregs0 r hr]
    · intro a ha
      have hn := hne a ha
      rw [MachineState.getMem_setPC, hvm]
      simp only [scSymR.res, memEval, Addr.eval, E.eval, hu6]
      rw [if_neg (hn 48 (by simp)), if_neg (hn 40 (by simp)), if_neg (hn 32 (by simp)),
        if_neg (hn 16 (by simp)), if_neg (hn 8 (by simp)), if_neg (hn 0 (by simp)), hmem0]

/-! ============================================================================
    SECTION 6: Phase D — HT auth-path climb (`Scheme.authClimbM`, `merkleNodeOf` of each raw answer)
    and the merged-root `store_child` level
    ============================================================================ -/

private def vtAuthClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x22, .x23, .x28, .x29, .x30]

private theorem bv_ofNat_eq_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rwa [bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb] at this
  · intro h; rw [h]

private theorem bv_height_sub1 {height : Nat} (hh : 1 ≤ height) (hht : height < 32) :
    BitVec.ofNat 64 height + 18446744073709551615#64 = BitVec.ofNat 64 (height - 1) := by
  have := bv_ofNat_add_neg1 (n := height - 1) (by omega)
  rwa [show height - 1 + 1 = height by omega] at this

/-- `[79..82]` (`addi t0, s3, -1; bne s6, t0, hvt_go; li t0, 3; beq s1, t0, hvt_go`) on a hashed level
    (`h + 1 < height` or `layer = 3`): reaches `hvt_go` (word `86`) in `2` or `4` steps. -/
private theorem vtAuth_br_go (layer height h : Nat) (hl : layer < 4) (hh : h < height) (hht : height < 32)
    (hgo : h + 1 < height ∨ layer = 3) (s : MachineState)
    (hpc : s.pc = VT + BitVec.ofNat 64 (4 * 79))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 h) :
    ∃ k t, k ≤ 4 ∧ Steps verifyImage s k k t ∧ t.pc = VT + BitVec.ofNat 64 (4 * 86) ∧
      RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hsubA : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 79)) vtBlkBrA :=
    CodeAt.sub codeAt_htVerTree_verify 79 2 (by rw [htVerTreeCode_len]; decide)
  have hsubB : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 81)) vtBlkBrB :=
    CodeAt.sub codeAt_htVerTree_verify 81 2 (by rw [htVerTreeCode_len]; decide)
  have hstA : Steps verifyImage s 2 2 _ := symRun_reloc vtSymBrA vtIndepBrA hsubA s hpc trivial
  set s1 := vtSymBrA.res.st.toState s (vtSymBrA.res.pc.eval s + (VT + BitVec.ofNat 64 (4 * 79) - 0x1000#64))
    with hs1def
  have hregs1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved vtPresBrA s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vtMemNilBrA s _
  have hdec := bv_height_sub1 (by omega : 1 ≤ height) hht
  by_cases hlt : h + 1 < height
  · have hne : (BitVec.ofNat 64 h != BitVec.ofNat 64 (height - 1)) = true := by
      rw [bne_iff_ne, ne_eq, bv_ofNat_eq_small (by omega) (by omega)]; omega
    have hpc1 : s1.pc = VT + BitVec.ofNat 64 (4 * 86) := by
      simp only [hs1def, SymState.toState_pc, vtSymBrA.res, E.eval, CmpOp.eval, BinOp.eval, hs6, hs3, hdec,
        hne, ↓reduceIte]
      exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 79)) 0x1c#64
    exact ⟨2, s1, by omega, hstA, hpc1, hregs1, hmem1⟩
  · have hl3 : layer = 3 := by omega
    have hne : (BitVec.ofNat 64 h != BitVec.ofNat 64 (height - 1)) = false := by
      rw [show h = height - 1 by omega]; simp
    have hpc1 : s1.pc = VT + BitVec.ofNat 64 (4 * 81) := by
      simp only [hs1def, SymState.toState_pc, vtSymBrA.res, E.eval, CmpOp.eval, BinOp.eval, hs6, hs3, hdec,
        hne, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 79)) 8#64
    have hstB : Steps verifyImage s1 2 2 _ := symRun_reloc vtSymBrB vtIndepBrB hsubB s1 hpc1 trivial
    set s2 := vtSymBrB.res.st.toState s1
      (vtSymBrB.res.pc.eval s1 + (VT + BitVec.ofNat 64 (4 * 81) - 0x1000#64)) with hs2def
    have hregs2 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved vtPresBrB s1 _
    have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vtMemNilBrB s1 _
    have hpc2 : s2.pc = VT + BitVec.ofNat 64 (4 * 86) := by
      have h9 : s1.getReg .x9 = 3#64 := by rw [hregs1 .x9 (by decide), hs1, hl3]
      simp only [hs2def, SymState.toState_pc, vtSymBrB.res, E.eval, CmpOp.eval, h9, beq_self_eq_true,
        ↓reduceIte]
      exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 81)) 0x14#64
    exact ⟨4, s2, le_rfl, Steps.of_eq (hstA.trans hstB) rfl rfl, hpc2,
      RegsPreserved.trans_same hregs1 hregs2, fun a => by rw [hmem2 a, hmem1 a]⟩

private theorem vtAuth_iter (layer tree height ab h idx : Nat) (sib : Node) (cur : BitVec 256)
    (hl : layer < 4) (hh : h < height) (hht : height < 32) (hidx_lt : idx < 4096)
    (hgo : h + 1 < height ∨ layer = 3)
    (hsig : ab + h < N_NARR)
    (s : MachineState)
    (hpc : s.pc = VT + BitVec.ofNat 64 (4 * 74))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 h)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (ha4 : s.getReg .x14 = nodeLo0 (merkleNodeOf cur))
    (ha5 : s.getReg .x15 = nodeLo1 (merkleNodeOf cur))
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cur)))
    (kR cR : Nat) (W : List (Nat × Nat)) (Inv : MachineState → Prop)
    (hInv : ∀ u v : MachineState, Inv u → MemEqOutside htVerTreeScratchMem u v → Inv v)
    (hread : ∀ s2 : MachineState, s2.pc = AutoLayout.VR_PC_rsn179 →
      s2.getReg .x10 = BitVec.ofNat 64 (ab + h) → s2.getReg .x1 = VT + BitVec.ofNat 64 (4 * 79) →
      (∀ a, s2.getMem a = s.getMem a) →
      ∃ s3a : MachineState, Steps verifyImage s2 kR cR s3a ∧ s3a.pc = VT + BitVec.ofNat 64 (4 * 79) ∧
        s3a.getReg .x14 = nodeLo0 sib ∧ s3a.getReg .x15 = nodeLo1 sib ∧
        s3a.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) ∧
        RegsPreserved rsnSpliceClob s2 s3a ∧ MemEqOutside W s2 s3a ∧ Inv s3a) :
    let left := if idx % 2 = 0 then merkleNodeOf cur else sib
    let right := if idx % 2 = 0 then sib else merkleNodeOf cur
    SimRun verifyImage s (hQuery (wireH layer tree (idx / 2) h left right)) (58 + kR)
      (fun t ans cost =>
        t.pc = (if h + 1 < height then VT + BitVec.ofNat 64 (4 * 74)
                else VT + BitVec.ofNat 64 (4 * 126)) ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
        HoutAt t ans ∧
        t.getReg .x22 = BitVec.ofNat 64 (h + 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (idx / 2) ∧
        RegsPreserved vtAuthClob s t ∧
        MemEqOutside (htVerTreeScratchMem ++ W) s t ∧ Inv t ∧
        cost.steps ≤ 58 + kR ∧
        cost.cycles ≤ 190 + cR ∧
        cost.blocks = 1 ∧
        cost.calls = 1) := by
  intro left right
  have hsubA0 : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 74)) vtBlkAuth0 :=
    CodeAt.sub codeAt_htVerTree_verify 74 4 (by rw [htVerTreeCode_len]; decide)
  have hsubA1 : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 86)) vtBlkAuth1 :=
    CodeAt.sub codeAt_htVerTree_verify 86 3 (by rw [htVerTreeCode_len]; decide)
  have hsubAL : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 89)) vtBlkAuthLeft :=
    CodeAt.sub codeAt_htVerTree_verify 89 7 (by rw [htVerTreeCode_len]; decide)
  have hsubAR : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 96)) vtBlkAuthRight :=
    CodeAt.sub codeAt_htVerTree_verify 96 6 (by rw [htVerTreeCode_len]; decide)
  have hsubPre : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 102)) vtBlkAuthPre :=
    CodeAt.sub codeAt_htVerTree_verify 102 19 (by rw [htVerTreeCode_len]; decide)
  have hsubLi : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 122)) vtBlkLi56 :=
    CodeAt.sub codeAt_htVerTree_verify 122 1 (by rw [htVerTreeCode_len]; decide)
  have hsubPost : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 124)) vtBlkAuthPost :=
    CodeAt.sub codeAt_htVerTree_verify 124 2 (by rw [htVerTreeCode_len]; decide)
  have hecall_code : htVerTreeCode[121]? = some 0x00000073#32 := rfl
  -- 1. [74..77] save cur (merkle form) to (t3, t4, t5), a0 = s0 + s6
  have hst0 : Steps verifyImage s 4 4 _ := symRun_reloc vtSymAuth0 vtIndepAuth0 hsubA0 s hpc trivial
  set s1 := vtSymAuth0.res.st.toState s
    (vtSymAuth0.res.pc.eval s + (VT + BitVec.ofNat 64 (4 * 74) - 0x1000#64))
  have hpc1 : s1.pc = VT + BitVec.ofNat 64 (4 * 78) := by
    simp only [s1, SymState.toState_pc, vtSymAuth0.res, E.eval]
    exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 74)) 0x10#64
  have hregs1 : RegsPreserved [.x10, .x28, .x29, .x30] s s1 := SymState.regsPreserved vtPresAuth0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vtMemNilAuth0 s _
  have hs1_28 : s1.getReg .x28 = nodeLo0 (merkleNodeOf cur) := by
    simp [s1, vtSymAuth0.res, RegFile.get, E.eval, ha4]
  have hs1_29 : s1.getReg .x29 = nodeLo1 (merkleNodeOf cur) := by
    simp [s1, vtSymAuth0.res, RegFile.get, E.eval, ha5]
  have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cur)) := by
    simp [s1, vtSymAuth0.res, RegFile.get, E.eval, ha6]
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (ab + h) := by
    simp only [s1, SymState.toState_getReg, vtSymAuth0.res, RegFile.get, E.eval, BinOp.eval, hs0, hs6,
      bv_ofNat_add]
  -- 2. [78] call rsn179: the sibling read (`hread`)
  have hstJal := vtCallRsnAuth s1 hpc1
  set s2 := (s1.setReg .x1 (VT + BitVec.ofNat 64 (4 * 79))).setPC AutoLayout.VR_PC_rsn179 with hs2def
  have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2def, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 (ab + h) := by
    rw [hs2def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x10 _ (by decide), hs1_10]
  have hs2_ra : s2.getReg .x1 = VT + BitVec.ofNat 64 (4 * 79) := by
    rw [hs2def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  obtain ⟨s3a, hstRsn, hpc3a, hs3a_14, hs3a_15, hs3a_16, hregs3, hmemW, hInv3a⟩ :=
    hread s2 rfl hs2_a0 hs2_ra hm2
  have hregs_s3a : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29,
      .x30] s s3a := by
    refine RegsPreserved.trans_same ?_ (hregs3.mono (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s1 _)
    exact hregs1.mono (by decide)
  have hs3a_28 : s3a.getReg .x28 = nodeLo0 (merkleNodeOf cur) := by
    rw [hregs3 .x28 (by decide), hs2def, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne s1 .x1 .x28 _ (by decide), hs1_28]
  have hs3a_29 : s3a.getReg .x29 = nodeLo1 (merkleNodeOf cur) := by
    rw [hregs3 .x29 (by decide), hs2def, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne s1 .x1 .x29 _ (by decide), hs1_29]
  have hs3a_30 : s3a.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cur)) := by
    rw [hregs3 .x30 (by decide), hs2def, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne s1 .x1 .x30 _ (by decide), hs1_30]
  -- 3a. [79..82] merged-root test: not the merged top level (`bne` taken) or `layer = 3` (`beq` taken)
  obtain ⟨kBr, s3, hkBr, hstBr, hpc3, hregsBr, hmemBr⟩ :=
    vtAuth_br_go layer height h hl hh hht hgo s3a hpc3a
      (by rw [hregs_s3a .x9 (by decide), hs1]) (by rw [hregs_s3a .x19 (by decide), hs3])
      (by rw [hregs_s3a .x22 (by decide), hs6])
  have hregs_s3 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29,
      .x30] s s3 :=
    RegsPreserved.trans_same hregs_s3a (hregsBr.mono (by decide))
  have hmem_s3 : ∀ a, s3.getMem a = s3a.getMem a := fun a => hmemBr a
  have hs3_14 : s3.getReg .x14 = nodeLo0 sib := by rw [hregsBr .x14 (by decide), hs3a_14]
  have hs3_15 : s3.getReg .x15 = nodeLo1 sib := by rw [hregsBr .x15 (by decide), hs3a_15]
  have hs3_16 : s3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) := by rw [hregsBr .x16 (by decide), hs3a_16]
  have hs3_28 : s3.getReg .x28 = nodeLo0 (merkleNodeOf cur) := by rw [hregsBr .x28 (by decide), hs3a_28]
  have hs3_29 : s3.getReg .x29 = nodeLo1 (merkleNodeOf cur) := by rw [hregsBr .x29 (by decide), hs3a_29]
  have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cur)) := by
    rw [hregsBr .x30 (by decide), hs3a_30]
  -- 3. [86..88] t1 = HBUF, branch on s7 & 1
  have hstA1 : Steps verifyImage s3 3 3 _ := symRun_reloc vtSymAuth1 vtIndepAuth1 hsubA1 s3 hpc3 trivial
  set s4 := vtSymAuth1.res.st.toState s3
    (vtSymAuth1.res.pc.eval s3 + (VT + BitVec.ofNat 64 (4 * 86) - 0x1000#64))
  have hregs4 : RegsPreserved [.x5, .x6] s3 s4 := SymState.regsPreserved vtPresAuth1 s3 _
  have hmem4 : ∀ a, s4.getMem a = s3a.getMem a := fun a =>
    (SymState.memEq_of_nil vtMemNilAuth1 s3 _ a).trans (hmem_s3 a)
  have hs4_x6 : s4.getReg .x6 = ADDR_HBUF := by simp [s4, vtSymAuth1.res, RegFile.get, E.eval, ADDR_HBUF]
  have hbit_eq : (BitVec.ofNat 64 idx &&& 1#64) = BitVec.ofNat 64 (idx % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega), show (1#64 : Word).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_small (by omega)]
  -- 4. [89..101] place (left, right) in HBUF[16..48) and hiMaskOf [left, right] in t5
  have hlr_step : ∃ (kLR : Nat) (s5 : MachineState),
      kLR ≤ 7 ∧ Steps verifyImage s4 kLR kLR s5 ∧
      s5.pc = VT + BitVec.ofNat 64 (4 * 102) ∧
      s5.getReg .x30 = BitVec.ofNat 64 (hiMaskOf [left, right]) ∧
      s5.getMem (ADDR_HBUF + 16#64) = nodeLo0 left ∧
      s5.getMem (ADDR_HBUF + 24#64) = nodeLo1 left ∧
      s5.getMem (ADDR_HBUF + 32#64) = nodeLo0 right ∧
      s5.getMem (ADDR_HBUF + 40#64) = nodeLo1 right ∧
      RegsPreserved [.x7, .x30] s4 s5 ∧
      MemEqOutside [(0x1010, 0x1030)] s4 s5 := by
    have hs4_14 : s4.getReg .x14 = nodeLo0 sib := by rw [hregs4 .x14 (by decide), hs3_14]
    have hs4_15 : s4.getReg .x15 = nodeLo1 sib := by rw [hregs4 .x15 (by decide), hs3_15]
    have hs4_16 : s4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) := by rw [hregs4 .x16 (by decide), hs3_16]
    have hs4_28 : s4.getReg .x28 = nodeLo0 (merkleNodeOf cur) := by rw [hregs4 .x28 (by decide), hs3_28]
    have hs4_29 : s4.getReg .x29 = nodeLo1 (merkleNodeOf cur) := by rw [hregs4 .x29 (by decide), hs3_29]
    have hs4_30 : s4.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cur)) := by
      rw [hregs4 .x30 (by decide), hs3_30]
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    by_cases heven : idx % 2 = 0
    · have hleft : left = merkleNodeOf cur := by simp [left, heven]
      have hright : right = sib := by simp [right, heven]
      have hpc4 : s4.pc = VT + BitVec.ofNat 64 (4 * 89) := by
        simp only [s4, SymState.toState_pc, vtSymAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
          hregs_s3 .x23 (by decide), hs7, hbit_eq, heven]
        exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 86)) 0xc#64
      have hoblL : vtSymAuthLeft.res.obligs s4 := by
        simp only [Result.obligs, vtSymAuthLeft.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_x6, ADDR_HBUF]
        decide
      have hstL : Steps verifyImage s4 7 7 _ := symRun_reloc vtSymAuthLeft vtIndepAuthLeft hsubAL s4 hpc4 hoblL
      set s5 := vtSymAuthLeft.res.st.toState s4
        (vtSymAuthLeft.res.pc.eval s4 + (VT + BitVec.ofNat 64 (4 * 89) - 0x1000#64))
      refine ⟨7, s5, le_rfl, hstL, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved vtPresAuthLeft s4 _, ?_⟩
      · simp only [s5, SymState.toState_pc, vtSymAuthLeft.res, E.eval]
        exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 89)) 0x34#64
      · simp only [s5, SymState.toState_getReg, vtSymAuthLeft.res, RegFile.get, E.eval, BinOp.eval,
          hs4_30, hs4_16, hsh1, hleft, hright]
        exact hiMask_or_shl1 (merkleNodeOf cur) sib
      · simp [s5, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_28, ADDR_HBUF, hleft]
      · simp [s5, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_29, ADDR_HBUF, hleft]
      · simp [s5, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_14, ADDR_HBUF, hright]
      · simp [s5, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_15, ADDR_HBUF, hright]
      · intro a ha
        have hout := ha (0x1010, 0x1030) (by simp)
        simp only [s5, SymState.toState_getMem, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, ADDR_HBUF]
        have h16 : a ≠ 0x1010#64 := by intro h; rw [h] at hout; simp at hout
        have h24 : a ≠ 0x1018#64 := by intro h; rw [h] at hout; simp at hout
        have h32 : a ≠ 0x1020#64 := by intro h; rw [h] at hout; simp at hout
        have h40 : a ≠ 0x1028#64 := by intro h; rw [h] at hout; simp at hout
        simp [h16, h24, h32, h40]
    · have hmod1 : idx % 2 = 1 := by omega
      have hleft : left = sib := by simp [left, heven]
      have hright : right = merkleNodeOf cur := by simp [right, heven]
      have hpc4 : s4.pc = VT + BitVec.ofNat 64 (4 * 96) := by
        simp only [s4, SymState.toState_pc, vtSymAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
          hregs_s3 .x23 (by decide), hs7, hbit_eq, hmod1]
        exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 86)) 0x28#64
      have hoblR : vtSymAuthRight.res.obligs s4 := by
        simp only [Result.obligs, vtSymAuthRight.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_x6, ADDR_HBUF]
        decide
      have hstR : Steps verifyImage s4 6 6 _ := symRun_reloc vtSymAuthRight vtIndepAuthRight hsubAR s4 hpc4 hoblR
      set s5 := vtSymAuthRight.res.st.toState s4
        (vtSymAuthRight.res.pc.eval s4 + (VT + BitVec.ofNat 64 (4 * 96) - 0x1000#64))
      refine ⟨6, s5, by omega, hstR, ?_, ?_, ?_, ?_, ?_, ?_,
        (SymState.regsPreserved vtPresAuthRight s4 _).mono (by decide), ?_⟩
      · simp only [s5, SymState.toState_pc, vtSymAuthRight.res, E.eval]
        exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 96)) 0x18#64
      · simp only [s5, SymState.toState_getReg, vtSymAuthRight.res, RegFile.get, E.eval, BinOp.eval,
          hs4_30, hs4_16, hsh1, hleft, hright]
        exact hiMask_or_shl1 sib (merkleNodeOf cur)
      · simp [s5, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_14, ADDR_HBUF, hleft]
      · simp [s5, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_15, ADDR_HBUF, hleft]
      · simp [s5, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_28, ADDR_HBUF, hright]
      · simp [s5, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_29, ADDR_HBUF, hright]
      · intro a ha
        have hout := ha (0x1010, 0x1030) (by simp)
        simp only [s5, SymState.toState_getMem, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, ADDR_HBUF]
        have h16 : a ≠ 0x1010#64 := by intro h; rw [h] at hout; simp at hout
        have h24 : a ≠ 0x1018#64 := by intro h; rw [h] at hout; simp at hout
        have h32 : a ≠ 0x1020#64 := by intro h; rw [h] at hout; simp at hout
        have h40 : a ≠ 0x1028#64 := by intro h; rw [h] at hout; simp at hout
        simp [h16, h24, h32, h40]
  obtain ⟨kLR, s5, hkLR, hstLR, hpc5, hs5_30, hm16, hm24, hm32, hm40, hregs5, hmem5⟩ := hlr_step
  have hs5_x6 : s5.getReg .x6 = ADDR_HBUF := by rw [hregs5 .x6 (by decide), hs4_x6]
  have hs5_s1 : s5.getReg .x9 = BitVec.ofNat 64 layer := by
    rw [hregs5 .x9 (by decide), hregs4 .x9 (by decide), hregs_s3 .x9 (by decide), hs1]
  have hs5_s2 : s5.getReg .x18 = BitVec.ofNat 64 tree := by
    rw [hregs5 .x18 (by decide), hregs4 .x18 (by decide), hregs_s3 .x18 (by decide), hs2]
  have hs5_s6 : s5.getReg .x22 = BitVec.ofNat 64 h := by
    rw [hregs5 .x22 (by decide), hregs4 .x22 (by decide), hregs_s3 .x22 (by decide), hs6]
  have hs5_s7 : s5.getReg .x23 = BitVec.ofNat 64 idx := by
    rw [hregs5 .x23 (by decide), hregs4 .x23 (by decide), hregs_s3 .x23 (by decide), hs7]
  -- 5. [102..120] header + pre-ecall setup
  have hoblPre : vtSymAuthPre.res.obligs s5 := by
    simp only [Result.obligs, vtSymAuthPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
    decide
  have hstPre : Steps verifyImage s5 19 19 _ := symRun_reloc vtSymAuthPre vtIndepAuthPre hsubPre s5 hpc5 hoblPre
  set s6 := vtSymAuthPre.res.st.toState s5
    (vtSymAuthPre.res.pc.eval s5 + (VT + BitVec.ofNat 64 (4 * 102) - 0x1000#64))
  have hpc6 : s6.pc = VT + BitVec.ofNat 64 (4 * 121) := by
    simp only [s6, SymState.toState_pc, vtSymAuthPre.res, E.eval]
    exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 102)) 0x4c#64
  have hregs6 : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x23, .x30] s5 s6 :=
    SymState.regsPreserved vtPresAuthPre s5 _
  have hs6_x5 : s6.getReg .x5 = 0#64 := by simp [s6, vtSymAuthPre.res, RegFile.get, E.eval]
  have hs6_x10 : s6.getReg .x10 = ADDR_HBUF := by simp [s6, vtSymAuthPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs6_x11 : s6.getReg .x11 = BitVec.ofNat 64 64 := by simp [s6, vtSymAuthPre.res, RegFile.get, E.eval]
  have hs6_x12 : s6.getReg .x12 = ADDR_HOUT := by simp [s6, vtSymAuthPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hs6_23 : s6.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    simp only [s6, SymState.toState_getReg, vtSymAuthPre.res, RegFile.get, E.eval, BinOp.eval,
      hs5_s7, hsh1]
    exact bv_ofNat_shr_small (by omega)
  have hregs_s6 : RegsPreserved vtAuthClob s s6 := by
    refine RegsPreserved.trans_same ?_ (hregs6.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs5.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs4.mono (by decide))
    exact hregs_s3.mono (by decide)
  have hmem_s6_scratch : MemEqOutside htVerTreeScratchMem s3a s6 := by
    intro a ha
    have hout := ha (0x1000, 0x11c0) (by simp [htVerTreeScratchMem])
    have h0  : a ≠ 0x1000#64 := by intro h'; rw [h'] at hout; simp at hout
    have h8  : a ≠ 0x1008#64 := by intro h'; rw [h'] at hout; simp at hout
    have h48 : a ≠ 0x1030#64 := by intro h'; rw [h'] at hout; simp at hout
    have h56 : a ≠ 0x1038#64 := by intro h'; rw [h'] at hout; simp at hout
    have hm6 : s6.getMem a = s5.getMem a := by
      simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
      simp [h0, h8, h48, h56]
    rw [hm6, hmem5 a (by intro rng hrng; simp at hrng; subst hrng; omega), hmem4 a]
  -- 6. [121] ecall (1-block `wireH`)
  have hfEcall : fetch verifyImage s6 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_htVerTree_verify 121 _ hecall_code s6 hpc6, decode_ecall]
  have hvalid : hashArgumentsValid s6 = true :=
    hashArgumentsValid_of s6 ADDR_HBUF ADDR_HOUT 1 hs6_x10 hs6_x11 hs6_x12 (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s6 = wireH layer tree (idx / 2) h left right := by
    rw [hashInput_eq_mkQuery s6 ADDR_HBUF 1 (by decide) hs6_x10 hs6_x11 (by decide) (by decide)]
    unfold wireH wireCircuit
    apply mkQuery_congr; intro w hw
    have h1 : (1#64 : Word).toNat % 64 = 1 := rfl
    have h12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have h16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have h28 : (28#64 : Word).toNat % 64 = 28 := rfl
    have h40 : (40#64 : Word).toNat % 64 = 40 := rfl
    have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero, BitVec.add_zero, ↓reduceIte]
      simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs5_x6, hs5_s1, hs5_s7, hs5_s6, hs5_30, h1, h12, h16, h28, h40, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      rw [bv_ofNat_shr_small (by omega)]
      exact packHdr0_H_ht layer (idx / 2) h left right (by omega) (by omega) (by omega)
    · simp only [Nat.mul_one, ↓reduceIte]
      simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, hs5_s2, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
    · have hm6 : s6.getMem (ADDR_HBUF + 16#64) = s5.getMem (ADDR_HBUF + 16#64) := by
        simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simpa [nodesPayloadWord, hm16] using hm6
    · have hm6 : s6.getMem (ADDR_HBUF + 24#64) = s5.getMem (ADDR_HBUF + 24#64) := by
        simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simpa [nodesPayloadWord, hm24] using hm6
    · have hm6 : s6.getMem (ADDR_HBUF + 32#64) = s5.getMem (ADDR_HBUF + 32#64) := by
        simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simpa [nodesPayloadWord, hm32] using hm6
    · have hm6 : s6.getMem (ADDR_HBUF + 40#64) = s5.getMem (ADDR_HBUF + 40#64) := by
        simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      simpa [nodesPayloadWord, hm40] using hm6
    · simp only [nodesPayloadWord]
      simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
      rw [if_neg (by decide), if_pos (by decide)]; rfl
    · simp only [nodesPayloadWord]
      simp only [s6, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs5_x6, ADDR_HBUF]
      rw [if_pos (by decide)]; rfl
  have hstAllPre : Steps verifyImage s (27 + kR + kBr + kLR) (27 + cR + kBr + kLR) s6 :=
    Steps.of_eq ((((((hst0.trans hstJal).trans hstRsn).trans hstBr).trans hstA1).trans hstLR).trans hstPre)
      (by omega) (by omega)
  have hPreHash := SimRun.steps_then hstAllPre (SimRun.of_hash hfEcall hs6_x5 hvalid hquery)
  -- 7. [122..123] `li a0, 56; call hout_red`, [124..125] s6++, blt s6, s3
  have hAll := SimRun.then_exists (k := 19) (cyc := 22) hPreHash
    (Q := fun u ans _ w =>
      w.pc = (if h + 1 < height then VT + BitVec.ofNat 64 (4 * 74) else VT + BitVec.ofNat 64 (4 * 126)) ∧
      w.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
      w.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
      w.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      w.getReg .x22 = BitVec.ofNat 64 (h + 1) ∧
      RegsPreserved (.x22 :: .x1 :: .x10 :: houtRedClob) u w ∧
      (∀ a, w.getMem a = u.getMem a))
    (fun u ans c₁ hP _ => by
      obtain ⟨c', ⟨hu, _⟩, _, _⟩ := hP
      have hupc : u.pc = VT + BitVec.ofNat 64 (4 * 122) := by
        rw [hu, writeHash_pc, hpc6, BitVec.add_assoc]; rfl
      have hH : HoutAt u ans := by rw [hu]; exact HoutAt.writeHash ans hs6_x12
      obtain ⟨v, hstR, hpcv, hv14, hv15, hv16, hregsv, hmemv⟩ :=
        vtRed_spec 122 (by norm_num) hsubLi vtCallHrAuth u hupc ans hH.1 hH.2.1 hH.2.2.1 (by decide)
      have hstP : Steps verifyImage v 2 2 _ := symRun_reloc vtSymAuthPost vtIndepAuthPost hsubPost v hpcv trivial
      set w := vtSymAuthPost.res.st.toState v
        (vtSymAuthPost.res.pc.eval v + (VT + BitVec.ofNat 64 (4 * 124) - 0x1000#64)) with hw
      have hregsP : RegsPreserved [.x22] v w := SymState.regsPreserved vtPresAuthPost v _
      have hv22 : v.getReg .x22 = BitVec.ofNat 64 h := by
        rw [hregsv .x22 (by decide), hu, writeHash_getReg, hregs6 .x22 (by decide), hs5_s6]
      have hv19 : v.getReg .x19 = BitVec.ofNat 64 height := by
        rw [hregsv .x19 (by decide), hu, writeHash_getReg, hregs_s6 .x19 (by decide), hs3]
      have hlt_slt : BitVec.slt (BitVec.ofNat 64 h + 1#64) (BitVec.ofNat 64 height) = decide (h + 1 < height) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
            bv_ofNat_slt_small (by omega) (by omega)]
      refine ⟨w, Steps.of_eq (hstR.trans hstP) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hw, SymState.toState_pc, vtSymAuthPost.res, E.eval, CmpOp.eval, BinOp.eval, hv22, hv19,
          hlt_slt]
        by_cases hlt : h + 1 < height
        · simp only [hlt, decide_true, ↓reduceIte]
          simpa using bv_reloc_pc VT (BitVec.ofNat 64 (4 * 124)) 0xffffffffffffff38#64
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 124)) 8#64
      · rw [hregsP .x14 (by decide), hv14]
      · rw [hregsP .x15 (by decide), hv15]
      · rw [hregsP .x16 (by decide), hv16]
      · simp only [hw, SymState.toState_getReg, vtSymAuthPost.res, RegFile.get, E.eval, BinOp.eval, hv22,
          bv_ofNat_add]
      · refine RegsPreserved.trans_same ?_ (hregsP.mono (by decide))
        exact hregsv.mono (by decide)
      · intro a; rw [SymState.memEq_of_nil vtMemNilAuthPost v _ a, hmemv])
  refine hAll.conseq (m₂ := 58 + kR) (by omega) ?_
  rintro t ans cost ⟨u, c₁, ⟨c', ⟨hu, rfl⟩, _, rfl⟩, _, ⟨htpc, ht14, ht15, ht16, ht22, hregsQ, hmemQ⟩, rfl⟩ _
  have hH : HoutAt u ans := by rw [hu]; exact HoutAt.writeHash ans hs6_x12
  have hmem_wh : MemEqOutside htVerTreeScratchMem s6 u := by
    rw [hu]
    apply writeHash_memEqOutside
    intro k hk addr haddr heq
    have hout := haddr (0x1200, 0x1220) (by simp [htVerTreeScratchMem])
    rw [heq, hs6_x12] at hout
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [ADDR_HOUT] at hout
  have hmem_s3a_t : MemEqOutside htVerTreeScratchMem s3a t := fun a ha => by
    rw [hmemQ a, hmem_wh a ha, hmem_s6_scratch a ha]
  refine ⟨htpc, ht14, ht15, ht16, HoutAt.of_memEq hmemQ hH, ht22, ?_, ?_, ?_, hInv s3a t hInv3a hmem_s3a_t,
    ?_, ?_, ?_, ?_⟩
  · rw [hregsQ .x23 (by decide), hu, writeHash_getReg, hs6_23]
  · refine RegsPreserved.trans_same ?_ (hregsQ.mono (by decide))
    refine RegsPreserved.trans_same ?_ (by rw [hu]; exact writeHash_regsPreserved _ _ _)
    exact hregs_s6
  · intro a ha
    rw [hmem_s3a_t a (fun rng hr => ha rng (List.mem_append_left _ hr)),
      hmemW a (fun rng hr => ha rng (List.mem_append_right _ hr)), hm2 a]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, blocks_wireH, ORACLE_QUERY_RISCV_CYCLES]; omega
  · simp only [ExecCost.add, blocks_wireH]
  · simp only [ExecCost.add]

/-- The merged-root level (`layer < 3`, `h = height - 1`): `[74..78]` save `cur`, read the top sibling,
    `[79..82]` fall through both tests, `[83..84]` `t0 = s7 & 1; call store_child`, `[85]` `j hvt_done`.
    `31` steps / `31` cycles (the read through `rsn179`); writes `CHILD = mergedChildren idx cur sib`, no hash. -/
private theorem vtAuth_store (layer height ab h idx : Nat) (sib : Node) (cur : BitVec 256)
    (hl3 : layer < 3) (hh : h + 1 = height) (hht : height < 32) (hidx_lt : idx < 4096)
    (hsig : ab + h < N_NARR) (hne : ab + h ≠ RSN_HOOK)
    (s : MachineState)
    (hpc : s.pc = VT + BitVec.ofNat 64 (4 * 74))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 h)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (ha4 : s.getReg .x14 = nodeLo0 (merkleNodeOf cur))
    (ha5 : s.getReg .x15 = nodeLo1 (merkleNodeOf cur))
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cur)))
    (hsib : NarrAt s (ab + h) sib) :
    ∃ t : MachineState,
      Steps verifyImage s 31 31 t ∧
      t.pc = VT + BitVec.ofNat 64 (4 * 126) ∧
      ChildAt t (mergedChildren idx cur sib) ∧
      RegsPreserved vtAuthClob s t ∧
      MemEqOutside childMem s t := by
  have hsubA0 : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 74)) vtBlkAuth0 :=
    CodeAt.sub codeAt_htVerTree_verify 74 4 (by rw [htVerTreeCode_len]; decide)
  have hsubBA : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 79)) vtBlkBrA :=
    CodeAt.sub codeAt_htVerTree_verify 79 2 (by rw [htVerTreeCode_len]; decide)
  have hsubBB : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 81)) vtBlkBrB :=
    CodeAt.sub codeAt_htVerTree_verify 81 2 (by rw [htVerTreeCode_len]; decide)
  have hsubSA : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 83)) vtBlkStA :=
    CodeAt.sub codeAt_htVerTree_verify 83 1 (by rw [htVerTreeCode_len]; decide)
  have hsubJ : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 85)) vtBlkJDone :=
    CodeAt.sub codeAt_htVerTree_verify 85 1 (by rw [htVerTreeCode_len]; decide)
  -- 1. [74..77] save cur (merkle form) to (t3, t4, t5), a0 = s0 + s6
  have hst0 : Steps verifyImage s 4 4 _ := symRun_reloc vtSymAuth0 vtIndepAuth0 hsubA0 s hpc trivial
  set s1 := vtSymAuth0.res.st.toState s
    (vtSymAuth0.res.pc.eval s + (VT + BitVec.ofNat 64 (4 * 74) - 0x1000#64))
  have hpc1 : s1.pc = VT + BitVec.ofNat 64 (4 * 78) := by
    simp only [s1, SymState.toState_pc, vtSymAuth0.res, E.eval]
    exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 74)) 0x10#64
  have hregs1 : RegsPreserved [.x10, .x28, .x29, .x30] s s1 := SymState.regsPreserved vtPresAuth0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vtMemNilAuth0 s _
  have hs1_28 : s1.getReg .x28 = nodeLo0 (merkleNodeOf cur) := by
    simp [s1, vtSymAuth0.res, RegFile.get, E.eval, ha4]
  have hs1_29 : s1.getReg .x29 = nodeLo1 (merkleNodeOf cur) := by
    simp [s1, vtSymAuth0.res, RegFile.get, E.eval, ha5]
  have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cur)) := by
    simp [s1, vtSymAuth0.res, RegFile.get, E.eval, ha6]
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (ab + h) := by
    simp only [s1, SymState.toState_getReg, vtSymAuth0.res, RegFile.get, E.eval, BinOp.eval, hs0, hs6,
      bv_ofNat_add]
  -- 2. [78] call read_sig_node
  have hstJal := vtCallRsnAuth s1 hpc1
  set s2 := (s1.setReg .x1 (VT + BitVec.ofNat 64 (4 * 79))).setPC AutoLayout.VR_PC_rsn179 with hs2def
  have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2def, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 (ab + h) := by
    rw [hs2def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x10 _ (by decide), hs1_10]
  obtain ⟨s3, hstRsn, hpc3', hs3_14, hs3_15, hs3_16, hmem3, hregs3⟩ :=
    rsn179_other_spec s2 rfl _ hsig hne hs2_a0 sib (NarrAt.of_memEq hm2 hsib)
  have hpc3 : s3.pc = VT + BitVec.ofNat 64 (4 * 79) := by
    rw [hpc3', hs2def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  have hregs_s3 : RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16, .x28, .x29, .x30] s s3 := by
    refine RegsPreserved.trans_same ?_ (hregs3.mono (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s1 _)
    exact hregs1.mono (by decide)
  have hmem_s3 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hmem3 a, hm2]
  have hs3_28 : s3.getReg .x28 = nodeLo0 (merkleNodeOf cur) := by
    rw [hregs3 .x28 (by decide), hs2def, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne s1 .x1 .x28 _ (by decide), hs1_28]
  have hs3_29 : s3.getReg .x29 = nodeLo1 (merkleNodeOf cur) := by
    rw [hregs3 .x29 (by decide), hs2def, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne s1 .x1 .x29 _ (by decide), hs1_29]
  have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cur)) := by
    rw [hregs3 .x30 (by decide), hs2def, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne s1 .x1 .x30 _ (by decide), hs1_30]
  -- 3. [79..80] `addi t0, s3, -1; bne s6, t0` falls through (`h = height - 1`)
  have hstBA : Steps verifyImage s3 2 2 _ := symRun_reloc vtSymBrA vtIndepBrA hsubBA s3 hpc3 trivial
  set s4 := vtSymBrA.res.st.toState s3 (vtSymBrA.res.pc.eval s3 + (VT + BitVec.ofNat 64 (4 * 79) - 0x1000#64))
    with hs4def
  have hregs4 : RegsPreserved [.x5] s3 s4 := SymState.regsPreserved vtPresBrA s3 _
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil vtMemNilBrA s3 _
  have hpc4 : s4.pc = VT + BitVec.ofNat 64 (4 * 81) := by
    have hdec := bv_height_sub1 (by omega : 1 ≤ height) hht
    have hne : (BitVec.ofNat 64 h != BitVec.ofNat 64 (height - 1)) = false := by
      rw [show h = height - 1 by omega]; simp
    simp only [hs4def, SymState.toState_pc, vtSymBrA.res, E.eval, CmpOp.eval, BinOp.eval,
      hregs_s3 .x22 (by decide), hregs_s3 .x19 (by decide), hs6, hs3, hdec, hne, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 79)) 8#64
  -- 4. [81..82] `li t0, 3; beq s1, t0` falls through (`layer ≠ 3`)
  have hstBB : Steps verifyImage s4 2 2 _ := symRun_reloc vtSymBrB vtIndepBrB hsubBB s4 hpc4 trivial
  set s5 := vtSymBrB.res.st.toState s4 (vtSymBrB.res.pc.eval s4 + (VT + BitVec.ofNat 64 (4 * 81) - 0x1000#64))
    with hs5def
  have hregs5 : RegsPreserved [.x5] s4 s5 := SymState.regsPreserved vtPresBrB s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil vtMemNilBrB s4 _
  have hpc5 : s5.pc = VT + BitVec.ofNat 64 (4 * 83) := by
    have h9 : s4.getReg .x9 = BitVec.ofNat 64 layer := by
      rw [hregs4 .x9 (by decide), hregs_s3 .x9 (by decide), hs1]
    have hne : (BitVec.ofNat 64 layer == 3#64) = false := by
      rw [show (3#64 : Word) = BitVec.ofNat 64 3 by rfl, beq_eq_false_iff_ne, ne_eq,
        bv_ofNat_eq_small (by omega) (by omega)]; omega
    simp only [hs5def, SymState.toState_pc, vtSymBrB.res, E.eval, CmpOp.eval, h9, hne, Bool.false_eq_true,
      ↓reduceIte]
    exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 81)) 8#64
  -- 5. [83] `andi t0, s7, 1`
  have hstSA : Steps verifyImage s5 1 1 _ := symRun_reloc vtSymStA vtIndepStA hsubSA s5 hpc5 trivial
  set s6 := vtSymStA.res.st.toState s5 (vtSymStA.res.pc.eval s5 + (VT + BitVec.ofNat 64 (4 * 83) - 0x1000#64))
    with hs6def
  have hregs6 : RegsPreserved [.x5] s5 s6 := SymState.regsPreserved vtPresStA s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil vtMemNilStA s5 _
  have hpc6 : s6.pc = VT + BitVec.ofNat 64 (4 * 84) := by
    simp only [hs6def, SymState.toState_pc, vtSymStA.res, E.eval]
    exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 83)) 4#64
  have hregs_s5 : RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16, .x28, .x29, .x30] s s5 :=
    RegsPreserved.trans_same (RegsPreserved.trans_same hregs_s3 (hregs4.mono (by decide))) (hregs5.mono (by decide))
  have hs6_5 : s6.getReg .x5 = BitVec.ofNat 64 (idx % 2) := by
    simp only [hs6def, SymState.toState_getReg, vtSymStA.res, RegFile.get, E.eval, BinOp.eval,
      hregs_s5 .x23 (by decide), hs7]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega), show (1#64 : Word).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_small (by omega)]
  -- 6. [84] call store_child
  have hstJ2 := vtCallSc s6 hpc6
  set s7 := (s6.setReg .x1 (VT + BitVec.ofNat 64 (4 * 85))).setPC AutoLayout.VR_PC_store_child with hs7def
  have g : ∀ r, r ≠ Reg.x1 → r ≠ Reg.x5 → s7.getReg r = s5.getReg r := fun r h1 h5 => by
    rw [hs7def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 r _ (Ne.symm h1),
      hregs6 r (by simp [h5])]
  have gs : ∀ r, r ≠ Reg.x1 → r ≠ Reg.x5 → s7.getReg r = s3.getReg r := fun r h1 h5 => by
    rw [g r h1 h5, hregs5 r (by simp [h5]), hregs4 r (by simp [h5])]
  obtain ⟨s8, hstSc, hpc8, hch8, hregs8, hmem8⟩ :=
    storeChild_spec s7 rfl (merkleNodeOf cur) sib (idx % 2) (Nat.mod_lt _ (by decide))
      (by rw [hs7def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s6 .x1 .x5 _ (by decide), hs6_5])
      (by rw [gs .x28 (by decide) (by decide), hs3_28]) (by rw [gs .x29 (by decide) (by decide), hs3_29])
      (by rw [gs .x30 (by decide) (by decide), hs3_30]) (by rw [gs .x14 (by decide) (by decide), hs3_14])
      (by rw [gs .x15 (by decide) (by decide), hs3_15]) (by rw [gs .x16 (by decide) (by decide), hs3_16])
  have hpc8' : s8.pc = VT + BitVec.ofNat 64 (4 * 85) := by
    rw [hpc8, hs7def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  -- 7. [85] `j hvt_done`
  have hstJ : Steps verifyImage s8 1 1 _ := symRun_reloc vtSymJDone vtIndepJDone hsubJ s8 hpc8' trivial
  set s9 := vtSymJDone.res.st.toState s8
    (vtSymJDone.res.pc.eval s8 + (VT + BitVec.ofNat 64 (4 * 85) - 0x1000#64)) with hs9def
  have hregs9 : RegsPreserved [] s8 s9 := SymState.regsPreserved vtPresJDone s8 _
  have hmem9 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil vtMemNilJDone s8 _
  have hpc9 : s9.pc = VT + BitVec.ofNat 64 (4 * 126) := by
    simp only [hs9def, SymState.toState_pc, vtSymJDone.res, E.eval]
    exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 85)) 0xa4#64
  have hm7 : ∀ a, s7.getMem a = s.getMem a := fun a => by
    rw [hs7def, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6, hmem5, hmem4, hmem_s3]
  refine ⟨s9, Steps.of_eq ((((((((hst0.trans hstJal).trans hstRsn).trans hstBA).trans hstBB).trans hstSA).trans
      hstJ2).trans hstSc).trans hstJ) rfl rfl, hpc9, ?_, ?_, ?_⟩
  · unfold mergedChildren; exact ChildAt.of_memEq hmem9 hch8
  · intro r hr
    have hr1 : r ≠ Reg.x1 := fun h => hr (by subst h; decide)
    have hr5 : r ≠ Reg.x5 := fun h => hr (by subst h; decide)
    have hr6 : r ≠ Reg.x6 := fun h => hr (by subst h; decide)
    rw [hregs9 r (by simp), hregs8 r (by simp [hr6]), gs r hr1 hr5, hregs_s3 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; intro hc
      rcases hc with h | h | h | h | h | h | h | h | h | h <;> subst h <;> exact hr (by decide))]
  · intro a ha; rw [hmem9 a, hmem8 a ha, hm7 a]

/-- An ordinary sibling read (`NARR[ab + h]`, `ab + h ≠ RSN_HOOK`) through `rsn179`: `9` steps / cycles. -/
private theorem vtRead_other (ab h : Nat) (sib : Node) (hsig : ab + h < N_NARR) (hne : ab + h ≠ RSN_HOOK)
    (s : MachineState) (hsib : NarrAt s (ab + h) sib) :
    ∀ s2 : MachineState, s2.pc = AutoLayout.VR_PC_rsn179 → s2.getReg .x10 = BitVec.ofNat 64 (ab + h) →
      s2.getReg .x1 = VT + BitVec.ofNat 64 (4 * 79) → (∀ a, s2.getMem a = s.getMem a) →
      ∃ s3a : MachineState, Steps verifyImage s2 9 9 s3a ∧ s3a.pc = VT + BitVec.ofNat 64 (4 * 79) ∧
        s3a.getReg .x14 = nodeLo0 sib ∧ s3a.getReg .x15 = nodeLo1 sib ∧
        s3a.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) ∧
        RegsPreserved rsnSpliceClob s2 s3a ∧ MemEqOutside [] s2 s3a ∧ True := by
  intro s2 hpc2 ha0 hra hm
  obtain ⟨t, hst, hpct, h14, h15, h16, hmem, hregs⟩ :=
    rsn179_other_spec s2 hpc2 (ab + h) hsig hne ha0 sib (NarrAt.of_memEq hm hsib)
  refine ⟨t, hst, ?_, h14, h15, h16, hregs.mono (by decide), fun a _ => hmem a, trivial⟩
  rw [hpct, hra]; decide

/-- The hashed auth levels `h .. h + |auth| - 1` (each with `h' + 1 < height` or `layer = 3`): lockstep with
    `authClimbM`; ends at `hvt_auth_loop` (`74`) if levels remain, else at `hvt_done` (`126`). -/
private theorem vtAuth_loop (layer tree height ab : Nat) (hl : layer < 4) (hht : height < 32) :
    ∀ (auth : List Node) (h idx : Nat) (cur : BitVec 256) (s : MachineState),
      h < height → h + auth.length ≤ height → (layer = 3 ∨ h + auth.length < height) → idx < 4096 →
      ab + h + auth.length ≤ N_NARR →
      (∀ i, i < auth.length → ab + h + i ≠ RSN_HOOK) →
      s.pc = VT + BitVec.ofNat 64 (4 * 74) →
      s.getReg .x8 = BitVec.ofNat 64 ab →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x19 = BitVec.ofNat 64 height →
      s.getReg .x22 = BitVec.ofNat 64 h →
      s.getReg .x23 = BitVec.ofNat 64 idx →
      s.getReg .x14 = nodeLo0 (merkleNodeOf cur) →
      s.getReg .x15 = nodeLo1 (merkleNodeOf cur) →
      s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cur)) →
      HoutAt s cur →
      (∀ i (hi : i < auth.length), NarrAt s (ab + h + i) auth[i]) →
      SimRun verifyImage s (authClimbM layer tree h idx auth cur) (67 * auth.length)
        (fun t root cost =>
          t.pc = (if h + auth.length < height then VT + BitVec.ofNat 64 (4 * 74)
                  else VT + BitVec.ofNat 64 (4 * 126)) ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf root) ∧
          t.getReg .x15 = nodeLo1 (merkleNodeOf root) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf root)) ∧
          HoutAt t root ∧
          t.getReg .x22 = BitVec.ofNat 64 (h + auth.length) ∧
          t.getReg .x23 = BitVec.ofNat 64 (idx / 2 ^ auth.length) ∧
          RegsPreserved vtAuthClob s t ∧
          MemEqOutside htVerTreeScratchMem s t ∧
          cost.steps ≤ 67 * auth.length ∧
          cost.cycles ≤ 199 * auth.length ∧
          cost.blocks = auth.length ∧
          cost.calls = auth.length) := by
  intro auth
  induction auth with
  | nil =>
    intro h idx cur s hh _ _ _ _ _ hpc _ _ _ _ hs6 hs7 ha4 ha5 ha6 hH _
    simp only [authClimbM]
    refine (SimRun.of_steps_val cur (Steps.refl s)).conseq (m₂ := 67 * ([] : List Node).length)
      (by simp) ?_
    rintro t root cost ⟨rfl, rfl, rfl⟩ _
    simp only [List.length_nil, Nat.add_zero, hh, ↓reduceIte, pow_zero, Nat.div_one, Nat.mul_zero, le_refl,
      and_true]
    exact ⟨hpc, ha4, ha5, ha6, hH, hs6, hs7, RegsPreserved.refl _ _, MemEqOutside.refl _ _⟩
  | cons sib rest ih =>
    intro h idx cur s hh hlen hgo hidx htot hhk hpc hs0 hs1 hs2 hs3 hs6 hs7 ha4 ha5 ha6 _ hauth
    simp only [List.length_cons] at hlen hgo htot
    have hsib : NarrAt s (ab + h) sib := by
      have h0 := hauth 0 (by simp)
      rwa [Nat.add_zero] at h0
    have hgo1 : h + 1 < height ∨ layer = 3 := by omega
    have hne0 : ab + h ≠ RSN_HOOK := by
      have := hhk 0 (by simp); simpa using this
    have hiter := vtAuth_iter layer tree height ab h idx sib cur
      hl hh hht hidx hgo1 (by omega) s hpc hs0 hs1 hs2 hs3 hs6 hs7 ha4 ha5 ha6
      9 9 [] (fun _ => True) (fun _ _ _ _ => trivial) (vtRead_other ab h sib (by omega) hne0 s hsib)
    cases rest with
    | nil =>
      simp only [authClimbM, bind_pure]
      refine hiter.conseq (m₂ := 67 * [sib].length) (by simp) ?_
      rintro t root cost ⟨htpc, ht14, ht15, ht16, htH, ht22, ht23, hregs, hmem, _, hst, hcy, hbl, hca⟩ _
      refine ⟨by simpa using htpc, ht14, ht15, ht16, htH, by simpa using ht22, by simpa using ht23, hregs,
        by simpa only [List.append_nil] using hmem,
        by simpa using hst, by simpa using hcy, by simpa using hbl, by simpa using hca⟩
    | cons sib' rest' =>
      simp only [List.length_cons] at hlen hgo htot
      have hlt : h + 1 < height := by omega
      simp only [authClimbM]
      refine (SimRun.bind hiter (fun s1 ans c₁ ⟨hs1_pc, hs1_14, hs1_15, hs1_16, hs1_H, hs1_22, hs1_23,
          hregs1, hmem1, _, _, _, _, _⟩ _ => by
        have hmem1' : MemEqOutside htVerTreeScratchMem s s1 := by simpa only [List.append_nil] using hmem1
        exact ih (h + 1) (idx / 2) ans s1
          hlt (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) (by omega)
          (by simp only [List.length_cons]; omega)
          (fun i hi => by
            have := hhk (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
            rw [show ab + (h + 1) + i = ab + h + (i + 1) by omega]; exact this)
          (by simpa [hlt] using hs1_pc)
          (by rw [hregs1 .x8 (by decide), hs0])
          (by rw [hregs1 .x9 (by decide), hs1])
          (by rw [hregs1 .x18 (by decide), hs2])
          (by rw [hregs1 .x19 (by decide), hs3])
          hs1_22 hs1_23 hs1_14 hs1_15 hs1_16 hs1_H
          (fun i hi => by
            have hprev : NarrAt s (ab + h + (i + 1)) (sib' :: rest')[i] :=
              hauth (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
            rw [show ab + (h + 1) + i = ab + h + (i + 1) by omega]
            exact narr_of_scratch hmem1' (by simp only [List.length_cons] at hi; omega) hprev)
      )).conseq (m₂ := 67 * (sib :: sib' :: rest').length) (by simp only [List.length_cons]; omega) ?_
      rintro t root cost ⟨s1, ans, c₁, c₂,
        ⟨_, _, _, _, _, _, _, hregs1, hmem1, _, hst1, hcy1, hbl1, hca1⟩, _,
        ⟨htpc, ht14, ht15, ht16, htH, ht22, ht23, hregs2, hmem2, hst2, hcy2, hbl2, hca2⟩, _, rfl⟩ _
      simp only [List.length_cons] at htpc ht22 ht23 hst2 hcy2 hbl2 hca2 ⊢
      refine ⟨by rw [htpc]; simp only [show h + 1 + (rest'.length + 1) = h + (rest'.length + 1 + 1) by omega], ht14, ht15,
        ht16, htH, by rw [ht22, show h + 1 + (rest'.length + 1) = h + (rest'.length + 1 + 1) by omega],
        by rw [ht23, Nat.div_div_eq_div_mul, ← pow_succ'],
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h),
        (show MemEqOutside htVerTreeScratchMem s s1 by simpa only [List.append_nil] using hmem1).trans hmem2,
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add, hbl1, hbl2]; omega,
        by simp only [ExecCost.add, hca1, hca2]; omega⟩

/-! ============================================================================
    SECTION 7: Top-level `htVerTree_spec`
    ============================================================================ -/

/-- `HOUT` survives any run whose memory footprint avoids `[0x1200, 0x1220)`. -/
theorem HoutAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {ans : BitVec 256}
    (hm : MemEqOutside ranges s t) (hr : ∀ r ∈ ranges, r.2 ≤ 0x1200 ∨ 0x1220 ≤ r.1)
    (h : HoutAt s ans) : HoutAt t ans := by
  have key : ∀ a : Word, 0x1200 ≤ a.toNat → a.toNat < 0x1220 → t.getMem a = s.getMem a :=
    fun a h1 h2 => hm a (fun r hrr => by have := hr r hrr; omega)
  obtain ⟨h0, h8, h16, h24⟩ := h
  exact ⟨by rw [key _ (by decide) (by decide)]; exact h0, by rw [key _ (by decide) (by decide)]; exact h8,
    by rw [key _ (by decide) (by decide)]; exact h16, by rw [key _ (by decide) (by decide)]; exact h24⟩

/-- Hashed auth levels of `ht_ver_tree`: all `height` levels on the top layer (`3`), the lower `height - 1`
    on a merged layer (`0..2`, whose root is never hashed). -/
def vtHashed (layer height : Nat) : Nat := if layer = 3 then height else height - 1

/-- Ideal `ht_ver_tree`: `Scheme.verifyLeafM`, then `Scheme.authClimbM` over the hashed auth levels. -/
def verTreeM (layer tree leaf height : Nat) (vf : Nat → Nat) (chains auth : List Node) :
    OracleComp HashSpec (BitVec 256) := do
  let leafAns ← verifyLeafM layer tree leaf vf chains
  authClimbM layer tree 0 leaf (auth.take (vtHashed layer height)) leafAns

/-- Top layer: `verTreeM` is `verifyLeafM` followed by the full `authClimbM` (`Scheme.verifyHtLoop`'s
    non-merged branch). -/
theorem verTreeM_top (tree leaf height : Nat) (vf : Nat → Nat) (chains auth : List Node)
    (hlen : auth.length = height) :
    verTreeM 3 tree leaf height vf chains auth =
      (verifyLeafM 3 tree leaf vf chains >>= fun la => authClimbM 3 tree 0 leaf auth la) := by
  unfold verTreeM vtHashed
  rw [if_pos rfl, ← hlen, List.take_length]

/-- Merged layer: `verTreeM` is `verifyLeafM` followed by `authClimbM` over `auth.take (height - 1)`
    (`Scheme.verifyHtLoop`'s merged branch). -/
theorem verTreeM_merged {layer : Nat} (hl : layer ≠ 3) (tree leaf height : Nat) (vf : Nat → Nat)
    (chains auth : List Node) :
    verTreeM layer tree leaf height vf chains auth =
      (verifyLeafM layer tree leaf vf chains >>= fun la =>
        authClimbM layer tree 0 leaf (auth.take (height - 1)) la) := by
  unfold verTreeM vtHashed
  rw [if_neg hl]

private theorem memEqOutside_append_left {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t) : MemEqOutside (r₁ ++ r₂) s t :=
  fun a ha => h a (fun rng hr => ha rng (List.mem_append_left _ hr))

private theorem memEqOutside_append_right {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₂ s t) : MemEqOutside (r₁ ++ r₂) s t :=
  fun a ha => h a (fun rng hr => ha rng (List.mem_append_right _ hr))

/-- **`ht_ver_tree` spec** (`S = 2,899 B`): exact RV64IM lockstep simulation of `ht_ver_tree` against
    `verTreeM layer tree leaf height vf chains auth` for HT layer `layer < 4`.

    Inputs: `s0 = AB_l` (`ab`), `s1 = layer`, `s2 = tree`, `s3 = height`, `s4 = leaf`, `s5 = OB_l` (`ob`),
    `s8 = L`, `s9 = w − 1`, `CTRS[6] = step1Idx` (`si`), digit `ci` at `DIGITS[ci]`, chain `ci` at
    `NARR[chainIdxNat layer ob si ci]`, auth node `h` at `NARR[ab + h]`.

    Output: the raw `256`-bit answer `root` of the last hashed node (the layer-3 root, or the top merge of a
    merged layer) is the result and is held at `HOUT[0..32)` (`HoutAt`); on a merged layer (`layer ≠ 3`) the
    ordered root children `mergedChildren (leaf / 2^(height-1)) root auth[height-1]` are at `CHILD` (`ChildAt`).
    Exact block / call counts; step / cycle upper bounds. -/
theorem htVerTree_spec
    (layer tree height leaf ob ab si : Nat)
    (vf : Nat → Nat) (chains auth : List Node)
    (hl : layer < 4) (hh1 : 1 ≤ height) (hh2 : height < 32) (hlf : leaf < 4096)
    (hchainsLen : chains.length = htL layer)
    (hauthLen : auth.length = height)
    (hob : ob + htL layer ≤ N_NARR) (hab : ab + height ≤ N_NARR) (hsi : si < htL layer)
    (hvf : ∀ ci < htL layer, vf ci ≤ htW layer - 1)
    (s : MachineState)
    (hpc : s.pc = AutoLayout.VR_PC_ht_ver_tree)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (htL layer))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (htW layer - 1))
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hctr : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 si)
    (hdigits : ∀ ci < htL layer, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hchainsMem : ∀ i (hi : i < chains.length), NarrAt s (chainIdxNat layer ob si i) chains[i])
    (hhook : ∀ i, i < height → ab + i ≠ RSN_HOOK)
    (hauthMem : ∀ i (hi : i < auth.length), NarrAt s (ab + i) auth[i]) :
    let L := htL layer
    let sumV := ∑ i ∈ Finset.range L, vf i
    SimRun verifyImage s (verTreeM layer tree leaf height vf chains auth)
      (htVerTreeMaxSteps L height sumV)
      (fun t root cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        HoutAt t root ∧
        (layer ≠ 3 →
          ChildAt t (mergedChildren (leaf / 2 ^ (height - 1)) root (auth.getD (height - 1) 0))) ∧
        RegsPreserved htVerTreeClob s t ∧
        MemEqOutside (htVerTreeMem (s.getReg .x2)) s t ∧
        cost.steps ≤ htVerTreeMaxSteps L height sumV ∧
        cost.cycles ≤ htVerTreeMaxCycles L height sumV ∧
        cost.blocks = sumV + htWotsLeafBlocks layer + vtHashed layer height ∧
        cost.calls = sumV + 1 + vtHashed layer height) := by
  intro L sumV
  have hB_le : htWotsLeafBlocks layer ≤ 6 := htWotsLeafBlocks_le layer
  set sp₀ := s.getReg .x2
  have hL_ge : 1 ≤ L := (htL_bounds layer).1
  have hL_le : L ≤ 24 := (htL_bounds layer).2
  have hsp_lo32 : 32 ≤ sp₀.toNat := by omega
  -- Phase A: prologue
  obtain ⟨s1, hstA, hpc1, hs1_sp, hs1_17, hs1_22, hs1_23, hm_ra, hm_s6, hm_s7, hregsA, hmemA⟩ :=
    vtPrologue_spec s hpc hsp_al hsp_lo32 hsp_hi
  have hs1_s0 : s1.getReg .x8 = BitVec.ofNat 64 ab := by rw [hregsA .x8 (by decide), hs0]
  have hs1_s1 : s1.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregsA .x9 (by decide), hs1]
  have hs1_s2 : s1.getReg .x18 = BitVec.ofNat 64 tree := by rw [hregsA .x18 (by decide), hs2]
  have hs1_s3 : s1.getReg .x19 = BitVec.ofNat 64 height := by rw [hregsA .x19 (by decide), hs3]
  have hs1_s4 : s1.getReg .x20 = BitVec.ofNat 64 leaf := by rw [hregsA .x20 (by decide), hs4]
  have hs1_s5 : s1.getReg .x21 = BitVec.ofNat 64 ob := by rw [hregsA .x21 (by decide), hs5]
  have hs1_s8 : s1.getReg .x24 = BitVec.ofNat 64 L := by rw [hregsA .x24 (by decide), hs8]
  have hs1_s9 : s1.getReg .x25 = BitVec.ofNat 64 (htW layer - 1) := by rw [hregsA .x25 (by decide), hs9]
  -- Phase B: chain loop
  have hChains := vtChain_loop layer tree leaf ob si vf hl hlf hob hsi hvf chains 0 [] s1
    (by omega) (by omega) rfl hpc1 hs1_s1 hs1_s2 hs1_s4 hs1_s5 hs1_22 (by simpa [hiMaskOf] using hs1_23)
    hs1_s8 hs1_s9 hs1_17 (by rw [ctr_of_stack hmemA hsp_lo, hctr])
    (fun j hj => by omega)
    (fun j hj => by
      simpa using narr_of_stack hmemA hsp_lo
        (chainIdxNat_lt hl (by omega : j < htL layer) hob) (hchainsMem j hj))
    (fun k hk => by rw [digits_of_stack hmemA hsp_lo hsp_al (lt_of_lt_of_le hk hL_le), hdigits k hk])
  -- the hashed auth prefix
  set authH := auth.take (vtHashed layer height) with hauthH
  have hlenH : authH.length = vtHashed layer height := by
    rw [hauthH, List.length_take, hauthLen]; unfold vtHashed; split <;> omega
  have hvt_le : vtHashed layer height ≤ height := by unfold vtHashed; split <;> omega
  have hauthH_get : ∀ i (hi : i < authH.length), authH[i] = auth[i]'(by rw [hlenH] at hi; omega) := by
    intro i hi; simp only [hauthH, List.getElem_take]
  -- Phase B + C + D (+ the merged `store_child` level)
  have hBody : SimRun verifyImage s1 (verTreeM layer tree leaf height vf chains auth)
      (51 * L + 26 * sumV + (37 + 6 * L + 24 * htWotsLeafBlocks layer) + 67 * height)
      (fun u root cost =>
        u.pc = VT + BitVec.ofNat 64 (4 * 126) ∧
        HoutAt u root ∧
        (layer ≠ 3 →
          ChildAt u (mergedChildren (leaf / 2 ^ (height - 1)) root (auth.getD (height - 1) 0))) ∧
        RegsPreserved (vtChainClob ++ vtLeafClob ++ vtAuthClob) s1 u ∧
        MemEqOutside (htVerTreeScratchMem ++ childMem) s1 u ∧
        cost.steps ≤ 51 * L + 26 * sumV + (37 + 6 * L + 24 * htWotsLeafBlocks layer) + 67 * height ∧
        cost.cycles ≤ 51 * L + 158 * sumV + (39 + 6 * L + 154 * htWotsLeafBlocks layer) + 199 * height ∧
        cost.blocks = sumV + htWotsLeafBlocks layer + vtHashed layer height ∧
        cost.calls = sumV + 1 + vtHashed layer height) := by
    have hunf : verTreeM layer tree leaf height vf chains auth =
        (verifyLeafM.goChains layer tree leaf vf (htW layer - 1) 0 chains [] >>= fun endpoints =>
          hQuery (wireWotsLeaf layer tree leaf endpoints) >>= fun la =>
            authClimbM layer tree 0 leaf authH la) := by
      unfold verTreeM verifyLeafM; simp only [bind_assoc, ← hauthH]
    rw [hunf]
    have hBC := SimRun.bind hChains (fun s2 endpoints cB
        ⟨hs2_pc, hendLen, hs2_23, hs2_ebuf, hregsB, hmemB, hstB, hcyB, hblB, hcaB⟩ _ => by
      have hLeaf := vtLeafHash_spec layer tree leaf endpoints hl hlf hendLen s2 hs2_pc
        (by rw [hregsB .x9 (by decide), hs1_s1])
        (by rw [hregsB .x18 (by decide), hs1_s2])
        (by rw [hregsB .x20 (by decide), hs1_s4])
        hs2_23
        (by rw [hregsB .x24 (by decide), hs1_s8])
        hs2_ebuf
      exact SimRun.bind hLeaf (fun s3 ans cC
          ⟨hs3_pc, hs3_14, hs3_15, hs3_16, hs3_H, hs3_22, hs3_23, hregsC, hmemC, hcC⟩ _ => by
        have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 ab := by
          rw [hregsC .x8 (by decide), hregsB .x8 (by decide), hs1_s0]
        have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 layer := by
          rw [hregsC .x9 (by decide), hregsB .x9 (by decide), hs1_s1]
        have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 tree := by
          rw [hregsC .x18 (by decide), hregsB .x18 (by decide), hs1_s2]
        have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 height := by
          rw [hregsC .x19 (by decide), hregsB .x19 (by decide), hs1_s3]
        have hnarr3 : ∀ i (hi : i < auth.length), NarrAt s3 (ab + i) auth[i] := fun i hi => by
          have h0 := narr_of_stack hmemA hsp_lo (by omega : ab + i < N_NARR) (hauthMem i hi)
          exact narr_of_scratch (hmemB.trans hmemC) (by omega) h0
        have hloop := vtAuth_loop layer tree height ab hl hh2 authH 0 leaf ans s3
          (by omega) (by omega) (by unfold vtHashed at hlenH; split at hlenH <;> omega) hlf (by omega)
          (fun i hi => by rw [Nat.add_zero]; exact hhook i (by rw [hlenH] at hi; omega)) hs3_pc
          hs3_8 hs3_9 hs3_18 hs3_19
          (by rw [hs3_22]) hs3_23 hs3_14 hs3_15 hs3_16 hs3_H
          (fun i hi => by rw [Nat.add_zero, hauthH_get i hi]; exact hnarr3 i (by omega))
        have hAuthAll : SimRun verifyImage s3 (authClimbM layer tree 0 leaf authH ans) (67 * height)
            (fun u root cost =>
              u.pc = VT + BitVec.ofNat 64 (4 * 126) ∧
              HoutAt u root ∧
              (layer ≠ 3 →
                ChildAt u (mergedChildren (leaf / 2 ^ (height - 1)) root (auth.getD (height - 1) 0))) ∧
              RegsPreserved vtAuthClob s3 u ∧
              MemEqOutside (htVerTreeScratchMem ++ childMem) s3 u ∧
              cost.steps ≤ 67 * height ∧
              cost.cycles ≤ 199 * height ∧
              cost.blocks = vtHashed layer height ∧
              cost.calls = vtHashed layer height) := by
         by_cases h3 : layer = 3
         · have hvt : vtHashed layer height = height := by unfold vtHashed; rw [if_pos h3]
           refine hloop.conseq (m₂ := 67 * height) (by rw [hlenH, hvt]) ?_
           rintro u root cost ⟨hupc, _, _, _, huH, _, _, hregs, hmem, hst, hcy, hbl, hca⟩ _
           rw [hlenH, hvt] at hupc hst hcy hbl hca
           exact ⟨by rw [hupc, if_neg (by omega)], huH, fun hne => absurd h3 hne, hregs,
             memEqOutside_append_left hmem, hst, hcy, by rw [hbl, hvt], by rw [hca, hvt]⟩
         · have hvt : vtHashed layer height = height - 1 := by unfold vtHashed; rw [if_neg h3]
           have hsibIdx : height - 1 < auth.length := by omega
           have hgetD : auth.getD (height - 1) 0 = auth[height - 1] := by
             rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsibIdx]; rfl
           have h2 := SimRun.then_exists (k := 31) (cyc := 31) hloop
             (Q := fun t root _ u =>
               u.pc = VT + BitVec.ofNat 64 (4 * 126) ∧
               ChildAt u (mergedChildren (leaf / 2 ^ (height - 1)) root (auth.getD (height - 1) 0)) ∧
               RegsPreserved vtAuthClob t u ∧ MemEqOutside childMem t u)
             (fun t root c ⟨htpc, ht14, ht15, ht16, _, ht22, ht23, hregs, hmem, _, _, _, _⟩ _ => by
               rw [hlenH, hvt] at htpc ht22 ht23
               rw [hgetD]
               obtain ⟨u, hst, hupc, hch, hregsU, hmemU⟩ :=
                 vtAuth_store layer height ab (height - 1) (leaf / 2 ^ (height - 1)) auth[height - 1] root
                   (by omega) (by omega) hh2 (lt_of_le_of_lt (Nat.div_le_self _ _) hlf) (by omega)
                   (hhook (height - 1) (by omega)) t
                   (by rw [htpc, if_pos (by omega)])
                   (by rw [hregs .x8 (by decide), hs3_8]) (by rw [hregs .x9 (by decide), hs3_9])
                   (by rw [hregs .x19 (by decide), hs3_19]) (by rw [ht22, Nat.zero_add]) ht23
                   ht14 ht15 ht16 (narr_of_scratch hmem (by omega) (hnarr3 (height - 1) hsibIdx))
               exact ⟨u, hst, hupc, hch, hregsU, hmemU⟩)
           refine h2.conseq (m₂ := 67 * height) (by rw [hlenH, hvt]; omega) ?_
           rintro u root cost ⟨t, c', ⟨_, _, _, _, htH, _, _, hregs, hmem, hst, hcy, hbl, hca⟩, _,
             ⟨hupc, hch, hregsU, hmemU⟩, rfl⟩ _
           rw [hlenH, hvt] at hst hcy hbl hca
           refine ⟨hupc, HoutAt.of_memEqOutside hmemU (by
             intro r hr; simp only [childMem, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; decide) htH,
             fun _ => hch, hregs.trans hregsU (fun _ h => h) (fun _ h => h),
             fun a ha => (memEqOutside_append_right hmemU a ha).trans (memEqOutside_append_left hmem a ha),
             ?_, ?_, ?_, ?_⟩
           · simp only [ExecCost.add]
             have : 67 * (height - 1) + 31 ≤ 67 * height := by omega
             omega
           · simp only [ExecCost.add]
             have : 199 * (height - 1) + 31 ≤ 199 * height := by omega
             omega
           · simp only [ExecCost.add, hbl, hvt, Nat.add_zero]
           · simp only [ExecCost.add, hca, hvt, Nat.add_zero]
        exact hAuthAll))
    have hsum_eq : (∑ i ∈ Finset.range chains.length, vf (0 + i)) = sumV := by
      simp [sumV, hchainsLen, L]
    refine hBC.conseq (m₂ := 51 * L + 26 * sumV + (37 + 6 * L + 24 * htWotsLeafBlocks layer) + 67 * height)
      (by rw [hsum_eq, hchainsLen]
          show 51 * htL layer + 26 * sumV + (37 + 6 * htL layer + 24 * htWotsLeafBlocks layer + 67 * height) ≤
            51 * htL layer + 26 * sumV + (37 + 6 * htL layer + 24 * htWotsLeafBlocks layer) + 67 * height
          omega) ?_
    rintro u root cost ⟨s2, endpoints, cB, cCD,
      ⟨_, _, _, _, hregsB, hmemB, hstB, hcyB, hblB, hcaB⟩, _,
      ⟨s3, ans, cC, cD, ⟨_, _, _, _, _, _, _, hregsC, hmemC, rfl⟩, _,
        ⟨hupc, huH, huCh, hregsD, hmemD, hstD, hcyD, hblD, hcaD⟩, _, rfl⟩, _, rfl⟩ _
    rw [hsum_eq] at hstB hcyB hblB hcaB
    rw [hchainsLen] at hstB hcyB
    refine ⟨hupc, huH, huCh, ?_,
      ((memEqOutside_append_left hmemB).trans (memEqOutside_append_left hmemC)).trans hmemD,
      ?_, ?_, ?_, ?_⟩
    · have hBC_regs : RegsPreserved (vtChainClob ++ vtLeafClob) s1 s3 :=
        hregsB.trans hregsC (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
      exact hBC_regs.trans hregsD (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add, hblB, hblD]; omega
    · simp only [ExecCost.add, hcaB, hcaD]; omega
  -- Phase A + body + Phase E (epilogue)
  have hAB := SimRun.steps_then hstA hBody
  have hABE := SimRun.then_steps hAB (f := vtEpiOut)
    (fun u _ _ ⟨cB, ⟨hupc, _, _, hregsB, _, _, _, _, _⟩, _, _⟩ _ => by
      have hu_sp : u.getReg .x2 = sp₀ + 0xffffffffffffffe0#64 := by
        rw [hregsB .x2 (by decide), hs1_sp]
      exact (vtEpi_spec sp₀ hsp_al hsp_lo32 hsp_hi u hupc hu_sp).1)
  refine hABE.conseq (m₂ := htVerTreeMaxSteps L height sumV) (by unfold htVerTreeMaxSteps; omega) ?_
  rintro t root cost ⟨u, cAB, ⟨cB, ⟨hupc, huH, huCh, hregsB, hmemB, hstB, hcyB, hblB, hcaB⟩, _, rfl⟩,
    _, rfl, rfl⟩ _
  have hu_sp : u.getReg .x2 = sp₀ + 0xffffffffffffffe0#64 := by
    rw [hregsB .x2 (by decide), hs1_sp]
  obtain ⟨_, htpc, ht1, ht2, ht22, ht23, hregsE, hmemE⟩ :=
    vtEpi_spec sp₀ hsp_al hsp_lo32 hsp_hi u hupc hu_sp
  have hmem_stk_out : ∀ k ∈ ([0, 8, 16] : List Nat),
      u.getMem (sp₀ + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k) =
      s1.getMem (sp₀ + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k) := by
    intro k hk
    have hkle : k ≤ 24 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> omega
    apply hmemB
    intro rng hrng
    rw [stackSlot32_toNat hsp_lo32 k hkle]
    simp only [htVerTreeScratchMem, childMem, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;> omega
  have hu_ra : u.getMem (sp₀ + 0xffffffffffffffe0#64) = s.getReg .x1 := by
    have h0 := hmem_stk_out 0 (by simp)
    simp only [BitVec.add_zero] at h0
    rw [h0, hm_ra]
  have hu_s6 : u.getMem (sp₀ + 0xffffffffffffffe0#64 + 8#64) = s.getReg .x22 := by
    rw [hmem_stk_out 8 (by simp), hm_s6]
  have hu_s7 : u.getMem (sp₀ + 0xffffffffffffffe0#64 + 16#64) = s.getReg .x23 := by
    rw [hmem_stk_out 16 (by simp), hm_s7]
  refine ⟨by rw [htpc, hu_ra], HoutAt.of_memEq hmemE huH,
    fun hne => ChildAt.of_memEq hmemE (huCh hne), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    cases r with
    | x0 => simp [MachineState.getReg]
    | x1 => rw [ht1, hu_ra]
    | x2 => rw [ht2]
    | x22 => rw [ht22, hu_s6]
    | x23 => rw [ht23, hu_s7]
    | _ =>
      first
        | exact absurd (by decide : _ ∈ htVerTreeClob) hr
        | (rw [hregsE _ (by decide), hregsB _ (by decide), hregsA _ (by decide)])
  · have hmemA' : MemEqOutside (htVerTreeMem sp₀) s s1 :=
      MemEqOutside.mono hmemA (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
        exact ⟨(sp₀.toNat - 32, sp₀.toNat), by simp [htVerTreeMem], le_rfl, le_rfl⟩)
    have hmemB' : MemEqOutside (htVerTreeMem sp₀) s1 u :=
      MemEqOutside.mono hmemB (scratchMem_sub_htVerTreeMem sp₀)
    intro a ha; rw [hmemE a, hmemB' a ha, hmemA' a ha]
  · simp only [ExecCost.add, htVerTreeMaxSteps]; omega
  · simp only [ExecCost.add, htVerTreeMaxCycles]; omega
  · simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, hblB]
  · simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, hcaB]

/-! ### Layer 3 with the top-node splice (`rsn179` on node `171`, the first auth read)

`htVerTree_head`: the prologue, the chain loop and the leaf hash (the leader's phases A to C) up to word `74`.
`htVerTreeTop_none`: when `Carry1.topRecomp` of the pieces is `none`, `ht_ver_tree` reaches `ver_fail` after the leaf
hash and before any climb hash (the ideal's `match topRecomp … | none => pure none`). -/

/-- Phases A to C of `ht_ver_tree` (prologue, chains, leaf hash), from the entry to the first auth level. -/
theorem htVerTree_head
    (layer tree height leaf ob ab si : Nat) (vf : Nat → Nat) (chains : List Node)
    (hl : layer < 4) (hlf : leaf < 4096) (hchainsLen : chains.length = htL layer)
    (hob : ob + htL layer ≤ N_NARR) (hsi : si < htL layer)
    (hvf : ∀ ci < htL layer, vf ci ≤ htW layer - 1)
    (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_ht_ver_tree)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab) (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree) (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf) (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (htL layer))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (htW layer - 1))
    (hsp_al : (s.getReg .x2).toNat % 8 = 0) (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hctr : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 si)
    (hdigits : ∀ ci < htL layer, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hchainsMem : ∀ i (hi : i < chains.length), NarrAt s (chainIdxNat layer ob si i) chains[i]) :
    let L := htL layer
    let sumV := ∑ i ∈ Finset.range L, vf i
    SimRun verifyImage s (verifyLeafM layer tree leaf vf chains)
      (7 + (51 * L + 26 * sumV + (37 + 6 * L + 24 * htWotsLeafBlocks layer)))
      (fun u la cost =>
        u.pc = VT + BitVec.ofNat 64 (4 * 74) ∧
        u.getReg .x14 = nodeLo0 (merkleNodeOf la) ∧ u.getReg .x15 = nodeLo1 (merkleNodeOf la) ∧
        u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf la)) ∧ HoutAt u la ∧
        u.getReg .x22 = 0#64 ∧ u.getReg .x23 = BitVec.ofNat 64 leaf ∧
        u.getReg .x8 = BitVec.ofNat 64 ab ∧ u.getReg .x9 = BitVec.ofNat 64 layer ∧
        u.getReg .x18 = BitVec.ofNat 64 tree ∧ u.getReg .x19 = BitVec.ofNat 64 height ∧
        MemEqOutside (htVerTreeScratchMem ++ [((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat)]) s u ∧
        cost.steps ≤ 7 + (51 * L + 26 * sumV + (37 + 6 * L + 24 * htWotsLeafBlocks layer)) ∧
        cost.cycles ≤ 7 + (51 * L + 158 * sumV + (39 + 6 * L + 154 * htWotsLeafBlocks layer)) ∧
        u.getReg .x2 = s.getReg .x2 + 0xffffffffffffffe0#64 ∧
        u.getMem (s.getReg .x2 + 0xffffffffffffffe0#64) = s.getReg .x1 ∧
        u.getMem (s.getReg .x2 + 0xffffffffffffffe0#64 + 8#64) = s.getReg .x22 ∧
        u.getMem (s.getReg .x2 + 0xffffffffffffffe0#64 + 16#64) = s.getReg .x23 ∧
        RegsPreserved ([.x2, .x17, .x22, .x23] ++ vtChainClob ++ vtLeafClob) s u) := by
  intro L sumV
  set sp₀ := s.getReg .x2
  have hL_le : L ≤ 24 := (htL_bounds layer).2
  have hsp_lo32 : 32 ≤ sp₀.toNat := by omega
  obtain ⟨s1, hstA, hpc1, hs1_sp, hs1_17, hs1_22, hs1_23, hm_ra, hm_s6, hm_s7, hregsA, hmemA⟩ :=
    vtPrologue_spec s hpc hsp_al hsp_lo32 hsp_hi
  have hs1_s0 : s1.getReg .x8 = BitVec.ofNat 64 ab := by rw [hregsA .x8 (by decide), hs0]
  have hs1_s1 : s1.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregsA .x9 (by decide), hs1]
  have hs1_s2 : s1.getReg .x18 = BitVec.ofNat 64 tree := by rw [hregsA .x18 (by decide), hs2]
  have hs1_s3 : s1.getReg .x19 = BitVec.ofNat 64 height := by rw [hregsA .x19 (by decide), hs3]
  have hs1_s4 : s1.getReg .x20 = BitVec.ofNat 64 leaf := by rw [hregsA .x20 (by decide), hs4]
  have hs1_s5 : s1.getReg .x21 = BitVec.ofNat 64 ob := by rw [hregsA .x21 (by decide), hs5]
  have hs1_s8 : s1.getReg .x24 = BitVec.ofNat 64 L := by rw [hregsA .x24 (by decide), hs8]
  have hs1_s9 : s1.getReg .x25 = BitVec.ofNat 64 (htW layer - 1) := by rw [hregsA .x25 (by decide), hs9]
  have hChains := vtChain_loop layer tree leaf ob si vf hl hlf hob hsi hvf chains 0 [] s1
    (by have := (htL_bounds layer).1; omega) (by omega) rfl hpc1 hs1_s1 hs1_s2 hs1_s4 hs1_s5 hs1_22
    (by simpa [hiMaskOf] using hs1_23)
    hs1_s8 hs1_s9 hs1_17 (by rw [ctr_of_stack hmemA hsp_lo, hctr])
    (fun j hj => by omega)
    (fun j hj => by
      simpa using narr_of_stack hmemA hsp_lo
        (chainIdxNat_lt hl (by omega : j < htL layer) hob) (hchainsMem j hj))
    (fun k hk => by rw [digits_of_stack hmemA hsp_lo hsp_al (lt_of_lt_of_le hk hL_le), hdigits k hk])
  have hunf : verifyLeafM layer tree leaf vf chains =
      (verifyLeafM.goChains layer tree leaf vf (htW layer - 1) 0 chains [] >>= fun endpoints =>
        hQuery (wireWotsLeaf layer tree leaf endpoints)) := by
    unfold verifyLeafM; rfl
  rw [hunf]
  have hBC := SimRun.bind hChains (fun s2 endpoints cB
      ⟨hs2_pc, hendLen, hs2_23, hs2_ebuf, hregsB, hmemB, hstB, hcyB, hblB, hcaB⟩ _ =>
    vtLeafHash_spec layer tree leaf endpoints hl hlf hendLen s2 hs2_pc
      (by rw [hregsB .x9 (by decide), hs1_s1])
      (by rw [hregsB .x18 (by decide), hs1_s2])
      (by rw [hregsB .x20 (by decide), hs1_s4])
      hs2_23
      (by rw [hregsB .x24 (by decide), hs1_s8])
      hs2_ebuf)
  have hsum_eq : (∑ i ∈ Finset.range chains.length, vf (0 + i)) = sumV := by
    simp [sumV, hchainsLen, L]
  refine (SimRun.steps_then hstA hBC).conseq (by rw [hsum_eq, hchainsLen] <;> omega) ?_
  rintro u la cost ⟨c', ⟨s2, endpoints, cB, cC, ⟨_, _, _, _, hregsB, hmemB, hstB, hcyB, hblB, hcaB⟩, _,
      ⟨hu_pc, hu14, hu15, hu16, huH, hu22, hu23, hregsC, hmemC, rfl⟩, _, rfl⟩, _, rfl⟩ _
  rw [hsum_eq, hchainsLen] at hstB hcyB
  have hstk : ∀ k ∈ ([0, 8, 16] : List Nat),
      u.getMem (sp₀ + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k) =
        s1.getMem (sp₀ + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k) := by
    intro k hk
    have hkle : k ≤ 24 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> omega
    have hout : ∀ rng ∈ htVerTreeScratchMem, (sp₀ + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k).toNat < rng.1 ∨
        rng.2 ≤ (sp₀ + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k).toNat := by
      intro rng hrng
      rw [stackSlot32_toNat hsp_lo32 k hkle]
      simp only [htVerTreeScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> simp only <;> omega
    rw [hmemC _ hout, hmemB _ hout]
  refine ⟨hu_pc, hu14, hu15, hu16, huH, hu22, hu23, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hregsC .x8 (by decide), hregsB .x8 (by decide), hs1_s0]
  · rw [hregsC .x9 (by decide), hregsB .x9 (by decide), hs1_s1]
  · rw [hregsC .x18 (by decide), hregsB .x18 (by decide), hs1_s2]
  · rw [hregsC .x19 (by decide), hregsB .x19 (by decide), hs1_s3]
  · intro a ha
    rw [hmemC a (fun rng hr => ha rng (List.mem_append_left _ hr)),
      hmemB a (fun rng hr => ha rng (List.mem_append_left _ hr)),
      hmemA a (fun rng hr => ha rng (List.mem_append_right _ hr))]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; omega
  · rw [hregsC .x2 (by decide), hregsB .x2 (by decide), hs1_sp]
  · have h0 := hstk 0 (by simp); simp only [BitVec.add_zero] at h0; rw [h0, hm_ra]
  · rw [hstk 8 (by simp), hm_s6]
  · rw [hstk 16 (by simp), hm_s7]
  · exact (hregsA.trans hregsB (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
      (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))).trans hregsC (fun _ h => h)
      (fun _ h => List.mem_append_right _ h)

/-- **Layer 3, the splice fails** (`topRecomp` of the pieces is `none`): `ht_ver_tree` hashes the chains and the
    leaf, then `rsn179` on node `171` (auth level `0`) branches to `ver_fail`, before any climb hash: the ideal is
    `verifyLeafM` then `pure none`. -/
theorem htVerTreeTop_none
    (tree leaf ob si : Nat) (vf : Nat → Nat) (chains : List Node)
    (g r d0 d1 d2 d3 sq : Nat) (hrec : Carry1.topRecomp ⟨g, r, [d0, d1, d2, d3], sq⟩ = none)
    (hg : g < 2 ^ 16) (hr : r < 2 ^ 42)
    (h0 : d0 < 58099) (h1 : d1 < 58099) (h2 : d2 < 54666) (h3 : d3 < 54666) (hsq : sq < 64)
    (hlf : leaf < 4096) (hchainsLen : chains.length = htL 3)
    (hob : ob + htL 3 ≤ N_NARR) (hsi : si < htL 3)
    (hvf : ∀ ci < htL 3, vf ci ≤ htW 3 - 1)
    (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_ht_ver_tree)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 171) (hs1 : s.getReg .x9 = BitVec.ofNat 64 3)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree) (hs3 : s.getReg .x19 = BitVec.ofNat 64 9)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf) (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (htL 3))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (htW 3 - 1))
    (hsp_al : (s.getReg .x2).toNat % 8 = 0) (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hctr : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 si)
    (hdigits : ∀ ci < htL 3, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hchainsMem : ∀ i (hi : i < chains.length), NarrAt s (chainIdxNat 3 ob si i) chains[i])
    (hm0 : s.getMem 0x2ec0#64 = BitVec.ofNat 64 d0) (hm1 : s.getMem 0x2ec8#64 = BitVec.ofNat 64 d1)
    (hm2 : s.getMem 0x2ed0#64 = BitVec.ofNat 64 d2) (hm3 : s.getMem 0x2ed8#64 = BitVec.ofNat 64 d3)
    (hmsq : s.getByte 0x49b2#64 = BitVec.ofNat 8 sq)
    (hn179 : NarrAt s TOP_IDX (BitVec.ofNat 129 (g + 2 ^ 16 * r)))
    (nd : Node) (hnd : NarrAt s RSN_HOOK nd) :
    SimRun verifyImage s
      (verifyLeafM 3 tree leaf vf chains >>= fun _ => (pure none : OracleComp HashSpec (Option (BitVec 256))))
      (7 + (51 * htL 3 + 26 * (∑ i ∈ Finset.range (htL 3), vf i) + (37 + 6 * htL 3 + 24 * htWotsLeafBlocks 3))
        + 34)
      (fun t res cost => res = none ∧ t.pc = AutoLayout.VR_PC_ver_fail ∧
        cost.steps ≤ 7 + (51 * htL 3 + 26 * (∑ i ∈ Finset.range (htL 3), vf i) +
          (37 + 6 * htL 3 + 24 * htWotsLeafBlocks 3)) + 34 ∧
        cost.cycles ≤ 7 + (51 * htL 3 + 158 * (∑ i ∈ Finset.range (htL 3), vf i) +
          (39 + 6 * htL 3 + 154 * htWotsLeafBlocks 3)) + 49) := by
  have hH := htVerTree_head 3 tree 9 leaf ob 171 si vf chains (by decide) hlf hchainsLen hob hsi hvf s hpc
    hs0 hs1 hs2 hs3 hs4 hs5 hs8 hs9 hsp_al hsp_lo hsp_hi hctr hdigits hchainsMem
  refine (SimRun.bind hH (m₂ := 34)
    (P₂ := fun _ _ _ t res c => res = none ∧ t.pc = AutoLayout.VR_PC_ver_fail ∧ c.steps ≤ 34 ∧ c.cycles ≤ 49)
    (fun u la c ⟨hu_pc, _, _, _, _, hu22, _, hu8, _, _, _, hmemU, _, _, _, _, _, _, _⟩ _ => ?_)).conseq le_rfl ?_
  · -- [74..77] save `cur`, `a0 = s0 + s6 = 171`; [78] `jal rsn179`; `rsn179`'s range check fails
    have hsubA0 : CodeAt verifyImage (VT + BitVec.ofNat 64 (4 * 74)) vtBlkAuth0 :=
      CodeAt.sub codeAt_htVerTree_verify 74 4 (by rw [htVerTreeCode_len]; decide)
    have hst0 : Steps verifyImage u 4 4 _ := symRun_reloc vtSymAuth0 vtIndepAuth0 hsubA0 u hu_pc trivial
    set u1 := vtSymAuth0.res.st.toState u
      (vtSymAuth0.res.pc.eval u + (VT + BitVec.ofNat 64 (4 * 74) - 0x1000#64)) with hu1
    have hpc1 : u1.pc = VT + BitVec.ofNat 64 (4 * 78) := by
      simp only [hu1, SymState.toState_pc, vtSymAuth0.res, E.eval]
      exact bv_reloc_pc VT (BitVec.ofNat 64 (4 * 74)) 0x10#64
    have hmem1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil vtMemNilAuth0 u _
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (171 + 0) := by
      simp only [hu1, SymState.toState_getReg, vtSymAuth0.res, RegFile.get, E.eval, BinOp.eval, hu8, hu22,
        bv_ofNat_add]
    have hstJ := vtCallRsnAuth u1 hpc1
    set u2 := (u1.setReg .x1 (VT + BitVec.ofNat 64 (4 * 79))).setPC AutoLayout.VR_PC_rsn179 with hu2
    have hmu2 : ∀ a, u2.getMem a = u.getMem a := fun a => by
      rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 RSN_HOOK := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne u1 .x1 .x10 _ (by decide), hu1_10]; rfl
    have hfar : ∀ a : Word, 0x2980 ≤ a.toNat → a.toNat < 0x5fe0 → u2.getMem a = s.getMem a := by
      intro a ha1 ha2
      rw [hmu2 a]
      apply hmemU a
      intro rng hrng
      simp only [htVerTreeScratchMem, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hrng
      rcases hrng with rfl | rfl | rfl | rfl <;> simp only <;> omega
    have hnarr : ∀ j nd', j < N_NARR → NarrAt s j nd' → NarrAt u2 j nd' := by
      intro j nd' hj hjn
      have hw : ∀ k, k < 32 → u2.getMem (narrW j k) = s.getMem (narrW j k) := fun k hk => by
        apply hfar <;> rw [narrW_toNat hj hk] <;> unfold N_NARR at hj <;> omega
      exact ⟨(hw 0 (by decide)).trans hjn.1, (hw 8 (by decide)).trans hjn.2.1, (hw 16 (by decide)).trans hjn.2.2⟩
    have hsq2 : u2.getByte 0x49b2#64 = BitVec.ofNat 8 sq := by
      unfold MachineState.getByte
      rw [hfar (alignToDword 0x49b2#64) (by decide) (by decide)]
      exact hmsq
    have hsp := rsn179_splice_spec u2 rfl hu2_10 g r d0 d1 d2 d3 sq hg hr h0 h1 h2 h3 hsq
      ((hfar 0x2ec0#64 (by decide) (by decide)).trans hm0) ((hfar 0x2ec8#64 (by decide) (by decide)).trans hm1)
      ((hfar 0x2ed0#64 (by decide) (by decide)).trans hm2) ((hfar 0x2ed8#64 (by decide) (by decide)).trans hm3)
      hsq2
      (hnarr _ _ (by decide) hn179) nd (hnarr _ _ (by decide) hnd)
    rw [hrec] at hsp
    obtain ⟨t, hstF, hpcF, _⟩ := hsp
    refine (SimRun.of_steps_val none ((hst0.trans hstJ).trans hstF)).conseq le_rfl ?_
    rintro t' res c' ⟨rfl, rfl, rfl⟩ _
    exact ⟨rfl, hpcF, by decide, by decide⟩
  · rintro t res cost ⟨u, la, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, hst1, hcy1, _, _, _, _, _⟩, _,
      ⟨hres, hpcT, hst2, hcy2⟩, _, rfl⟩ _
    exact ⟨hres, hpcT, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

/-- **Layer 3, the splice succeeds** (`topRecomp` of the pieces is `some node`): `ht_ver_tree` lockstep-simulates
    `verifyLeafM` then `authClimbM` over the spliced path `A` (at the call site `topSpliceAuth (htAuthOf p 3) node`:
    `A[i] = NARR[171 + i]` for `i < 8`, `A[8] = node`). Level `0` reads node `171` through the hook, which writes
    `node` into `NARR[179]`; levels `1..8` are ordinary reads. Bounds: the leader's per-level `67 / 199` plus the
    splice's `38` steps / `53` cycles; `NARR[179]`'s two low words are written. -/
theorem htVerTreeTop_some
    (tree leaf ob si : Nat) (vf : Nat → Nat) (chains A : List Node)
    (g r d0 d1 d2 d3 sq : Nat) (node : Node) (hrec : Carry1.topRecomp ⟨g, r, [d0, d1, d2, d3], sq⟩ = some node)
    (hg : g < 2 ^ 16) (hr : r < 2 ^ 42)
    (h0 : d0 < 58099) (h1 : d1 < 58099) (h2 : d2 < 54666) (h3 : d3 < 54666) (hsq : sq < 64)
    (hlf : leaf < 4096) (hchainsLen : chains.length = htL 3)
    (hob : ob + htL 3 ≤ N_NARR) (hsi : si < htL 3)
    (hvf : ∀ ci < htL 3, vf ci ≤ htW 3 - 1)
    (hAlen : A.length = 9) (hA8 : A.getD 8 0 = node)
    (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_ht_ver_tree)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 171) (hs1 : s.getReg .x9 = BitVec.ofNat 64 3)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree) (hs3 : s.getReg .x19 = BitVec.ofNat 64 9)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf) (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (htL 3))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (htW 3 - 1))
    (hsp_al : (s.getReg .x2).toNat % 8 = 0) (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hctr : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 si)
    (hdigits : ∀ ci < htL 3, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hchainsMem : ∀ i (hi : i < chains.length), NarrAt s (chainIdxNat 3 ob si i) chains[i])
    (hm0 : s.getMem 0x2ec0#64 = BitVec.ofNat 64 d0) (hm1 : s.getMem 0x2ec8#64 = BitVec.ofNat 64 d1)
    (hm2 : s.getMem 0x2ed0#64 = BitVec.ofNat 64 d2) (hm3 : s.getMem 0x2ed8#64 = BitVec.ofNat 64 d3)
    (hmsq : s.getByte 0x49b2#64 = BitVec.ofNat 8 sq)
    (hn179 : NarrAt s TOP_IDX (BitVec.ofNat 129 (g + 2 ^ 16 * r)))
    (hAmem : ∀ i, i < 8 → NarrAt s (171 + i) (A.getD i 0)) :
    SimRun verifyImage s (verifyLeafM 3 tree leaf vf chains >>= fun la => authClimbM 3 tree 0 leaf A la)
      (7 + (51 * htL 3 + 26 * (∑ i ∈ Finset.range (htL 3), vf i) + (37 + 6 * htL 3 + 24 * htWotsLeafBlocks 3))
        + 641 + 5)
      (fun t root cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ HoutAt t root ∧
        RegsPreserved htVerTreeClob s t ∧
        MemEqOutside (htVerTreeMem (s.getReg .x2) ++ [(0x4660, 0x4670)]) s t ∧
        cost.steps ≤ 7 + (51 * htL 3 + 26 * (∑ i ∈ Finset.range (htL 3), vf i) +
          (37 + 6 * htL 3 + 24 * htWotsLeafBlocks 3)) + 641 + 5 ∧
        cost.cycles ≤ 7 + (51 * htL 3 + 158 * (∑ i ∈ Finset.range (htL 3), vf i) +
          (39 + 6 * htL 3 + 154 * htWotsLeafBlocks 3)) + 1844 + 5) := by
  have hH := htVerTree_head 3 tree 9 leaf ob 171 si vf chains (by decide) hlf hchainsLen hob hsi hvf s hpc
    hs0 hs1 hs2 hs3 hs4 hs5 hs8 hs9 hsp_al hsp_lo hsp_hi hctr hdigits hchainsMem
  set sp₀ := s.getReg .x2 with hsp₀
  have hsp_lo32 : 32 ≤ sp₀.toNat := by omega
  obtain ⟨a0, rest, rfl⟩ : ∃ a0 rest, A = a0 :: rest := by
    cases A with
    | nil => simp at hAlen
    | cons a rs => exact ⟨a, rs, rfl⟩
  have hrlen : rest.length = 8 := by simpa using hAlen
  -- the auth phase (levels 0..8) from the head's state
  have hAuth : ∀ (u : MachineState) (la : BitVec 256), u.pc = VT + BitVec.ofNat 64 (4 * 74) →
      u.getReg .x14 = nodeLo0 (merkleNodeOf la) → u.getReg .x15 = nodeLo1 (merkleNodeOf la) →
      u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf la)) → HoutAt u la →
      u.getReg .x22 = 0#64 → u.getReg .x23 = BitVec.ofNat 64 leaf → u.getReg .x8 = BitVec.ofNat 64 171 →
      u.getReg .x9 = BitVec.ofNat 64 3 → u.getReg .x18 = BitVec.ofNat 64 tree →
      u.getReg .x19 = BitVec.ofNat 64 9 →
      MemEqOutside (htVerTreeScratchMem ++ [(sp₀.toNat - 32, sp₀.toNat)]) s u →
      SimRun verifyImage u (authClimbM 3 tree 0 leaf (a0 :: rest) la) 641
        (fun w root cost => w.pc = VT + BitVec.ofNat 64 (4 * 126) ∧ HoutAt w root ∧
          RegsPreserved vtAuthClob u w ∧ MemEqOutside (htVerTreeScratchMem ++ [(0x4660, 0x4670)]) u w ∧
          cost.steps ≤ 641 ∧ cost.cycles ≤ 1844) := by
    intro u la hu_pc hu14 hu15 hu16 huH hu22 hu23 hu8 hu9 hu18 hu19 hmemU
    have hfarU : ∀ a : Word, 0x2980 ≤ a.toNat → a.toNat < 0x5fe0 → u.getMem a = s.getMem a := by
      intro a ha1 ha2
      apply hmemU a
      intro rng hrng
      simp only [htVerTreeScratchMem, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hrng
      rcases hrng with rfl | rfl | rfl | rfl <;> simp only <;> omega
    have hnarrU : ∀ j nd', j < N_NARR → NarrAt s j nd' → NarrAt u j nd' := by
      intro j nd' hj hjn
      have hw : ∀ k, k < 32 → u.getMem (narrW j k) = s.getMem (narrW j k) := fun k hk => by
        apply hfarU <;> rw [narrW_toNat hj hk] <;> unfold N_NARR at hj <;> omega
      exact ⟨(hw 0 (by decide)).trans hjn.1, (hw 8 (by decide)).trans hjn.2.1, (hw 16 (by decide)).trans hjn.2.2⟩
    have hread0 : ∀ s2 : MachineState, s2.pc = AutoLayout.VR_PC_rsn179 →
        s2.getReg .x10 = BitVec.ofNat 64 (171 + 0) → s2.getReg .x1 = VT + BitVec.ofNat 64 (4 * 79) →
        (∀ a, s2.getMem a = u.getMem a) →
        ∃ s3a : MachineState, Steps verifyImage s2 47 62 s3a ∧ s3a.pc = VT + BitVec.ofNat 64 (4 * 79) ∧
          s3a.getReg .x14 = nodeLo0 a0 ∧ s3a.getReg .x15 = nodeLo1 a0 ∧
          s3a.getReg .x16 = BitVec.ofNat 64 (nodeHiBit a0) ∧
          RegsPreserved rsnSpliceClob s2 s3a ∧ MemEqOutside [(0x4660, 0x4670)] s2 s3a ∧
          NarrAt s3a TOP_IDX node := by
      intro s2 hpc2 ha0 hra hm
      have hfar2 : ∀ a : Word, 0x2980 ≤ a.toNat → a.toNat < 0x5fe0 → s2.getMem a = s.getMem a :=
        fun a h1' h2' => (hm a).trans (hfarU a h1' h2')
      have hnarr2 : ∀ j nd', j < N_NARR → NarrAt s j nd' → NarrAt s2 j nd' := fun j nd' hj hjn =>
        ⟨(hm _).trans (hnarrU j nd' hj hjn).1, (hm _).trans (hnarrU j nd' hj hjn).2.1,
          (hm _).trans (hnarrU j nd' hj hjn).2.2⟩
      have hsq2 : s2.getByte 0x49b2#64 = BitVec.ofNat 8 sq := by
        unfold MachineState.getByte
        rw [hfar2 (alignToDword 0x49b2#64) (by decide) (by decide)]
        exact hmsq
      have ha0' : NarrAt s RSN_HOOK a0 := by
        have := hAmem 0 (by decide); simpa [RSN_HOOK] using this
      have hsp := rsn179_splice_spec s2 hpc2 (by rw [ha0]; rfl) g r d0 d1 d2 d3 sq hg hr h0 h1 h2 h3 hsq
        ((hfar2 0x2ec0#64 (by decide) (by decide)).trans hm0) ((hfar2 0x2ec8#64 (by decide) (by decide)).trans hm1)
        ((hfar2 0x2ed0#64 (by decide) (by decide)).trans hm2) ((hfar2 0x2ed8#64 (by decide) (by decide)).trans hm3)
        hsq2 (hnarr2 _ _ (by decide) hn179) a0 (hnarr2 _ _ (by decide) ha0')
      rw [hrec] at hsp
      obtain ⟨t, hst, hpct, h14, h15, h16, hN, hfr, hregs⟩ := hsp
      refine ⟨t, hst, by rw [hpct, hra]; decide, h14, h15, h16, hregs, ?_, hN⟩
      intro a ha
      have hout := ha (0x4660, 0x4670) (List.mem_singleton_self _)
      apply hfr
      · intro h; rw [h] at hout; revert hout; decide
      · intro h; rw [h] at hout; revert hout; decide
    have hiter := vtAuth_iter 3 tree 9 171 0 leaf a0 la (by decide) (by decide) (by decide) hlf (Or.inr rfl)
      (by decide) u hu_pc hu8 hu9 hu18 hu19 hu22 hu23 hu14 hu15 hu16
      47 62 [(0x4660, 0x4670)] (fun v => NarrAt v TOP_IDX node)
      (fun v w hv hm => narr_of_scratch hm (by decide) hv) hread0
    simp only [authClimbM]
    refine (SimRun.bind hiter (fun s4 ans c4 ⟨h4pc, h414, h415, h416, h4H, h422, h423, hregs4, hmem4, hinv4,
        _, _, _, _⟩ _ =>
      vtAuth_loop 3 tree 9 171 (by decide) (by decide) rest 1 (leaf / 2) ans s4 (by decide)
        (by rw [hrlen]) (Or.inl rfl) (by omega) (by rw [hrlen]; decide)
        (fun i hi => by unfold RSN_HOOK; omega) (by simpa using h4pc)
        (by rw [hregs4 .x8 (by decide), hu8]) (by rw [hregs4 .x9 (by decide), hu9])
        (by rw [hregs4 .x18 (by decide), hu18]) (by rw [hregs4 .x19 (by decide), hu19])
        h422 h423 h414 h415 h416 h4H
        (fun i hi => by
          have hi8 : i < 8 := by rw [hrlen] at hi; exact hi
          have hget : (a0 :: rest).getD (i + 1) 0 = rest[i] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          by_cases h7 : i < 7
          · have hN := hAmem (i + 1) (by omega)
            rw [hget] at hN
            have hj : 171 + (i + 1) < N_NARR := by unfold N_NARR; omega
            have hNu := hnarrU _ _ hj hN
            have hw : ∀ k, k < 24 → s4.getMem (narrW (171 + (i + 1)) k) = u.getMem (narrW (171 + (i + 1)) k) :=
              fun k hk => by
                apply hmem4
                intro rng hrng
                rw [narrW_toNat hj (by omega)]
                simp only [htVerTreeScratchMem, List.cons_append, List.nil_append, List.mem_cons,
                  List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl | rfl <;> simp only <;> omega
            rw [show 171 + 1 + i = 171 + (i + 1) by omega]
            exact ⟨(hw 0 (by decide)).trans hNu.1, (hw 8 (by decide)).trans hNu.2.1,
              (hw 16 (by decide)).trans hNu.2.2⟩
          · have hi7 : i = 7 := by omega
            subst hi7
            have hn : rest[7] = node := by rw [← hget]; exact hA8
            rw [hn]
            exact hinv4))).conseq (by rw [hrlen] <;> omega) ?_
    rintro w root cost ⟨s4, ans, c1, c2, ⟨_, _, _, _, _, _, _, hregs4, hmem4, _, hst4, hcy4, _, _⟩, _,
      ⟨hwpc, _, _, _, hwH, _, _, hregs5, hmem5, hst5, hcy5, _, _⟩, _, rfl⟩ _
    rw [hrlen] at hwpc hst5 hcy5
    refine ⟨by rw [hwpc]; simp, hwH, hregs4.trans hregs5 (fun _ h => h) (fun _ h => h), ?_, ?_, ?_⟩
    · intro a ha
      rw [hmem5 a (fun rng hr => ha rng (List.mem_append_left _ hr)), hmem4 a ha]
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add]; omega
  -- head, auth phase, epilogue
  have hBody := SimRun.bind hH (fun u la c ⟨hu_pc, hu14, hu15, hu16, huH, hu22, hu23, hu8, hu9, hu18, hu19, hmemU,
      _, _, _, _, _, _, _⟩ _ =>
    hAuth u la hu_pc hu14 hu15 hu16 huH hu22 hu23 hu8 hu9 hu18 hu19 hmemU)
  have hABE := SimRun.then_steps hBody (f := vtEpiOut)
    (fun w root c ⟨u, la, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hu_sp, _, _, _, _⟩, _,
        ⟨hwpc, _, hregsW, _, _, _⟩, _, _⟩ _ => by
      have hw_sp : w.getReg .x2 = sp₀ + 0xffffffffffffffe0#64 := by rw [hregsW .x2 (by decide), hu_sp]
      exact (vtEpi_spec sp₀ hsp_al hsp_lo32 hsp_hi w hwpc hw_sp).1)
  refine hABE.conseq (by omega) ?_
  rintro t root cost ⟨w, cB, ⟨u, la, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, hmemU, hst1, hcy1, hu_sp, hu_ra,
      hu_s6, hu_s7, hregsU⟩, _, ⟨hwpc, hwH, hregsW, hmemW, hst2, hcy2⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw_sp : w.getReg .x2 = sp₀ + 0xffffffffffffffe0#64 := by rw [hregsW .x2 (by decide), hu_sp]
  obtain ⟨_, htpc, ht1, ht2, ht22, ht23, hregsE, hmemE⟩ :=
    vtEpi_spec sp₀ hsp_al hsp_lo32 hsp_hi w hwpc hw_sp
  have hslot : ∀ k ∈ ([0, 8, 16] : List Nat),
      w.getMem (sp₀ + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k) =
        u.getMem (sp₀ + 0xffffffffffffffe0#64 + BitVec.ofNat 64 k) := by
    intro k hk
    have hkle : k ≤ 24 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> omega
    apply hmemW
    intro rng hrng
    rw [stackSlot32_toNat hsp_lo32 k hkle]
    simp only [htVerTreeScratchMem, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;> simp only <;> omega
  have hw_ra : w.getMem (sp₀ + 0xffffffffffffffe0#64) = s.getReg .x1 := by
    have h0 := hslot 0 (by simp); simp only [BitVec.add_zero] at h0; rw [h0, hu_ra]
  have hw_s6 : w.getMem (sp₀ + 0xffffffffffffffe0#64 + 8#64) = s.getReg .x22 := by
    rw [hslot 8 (by simp), hu_s6]
  have hw_s7 : w.getMem (sp₀ + 0xffffffffffffffe0#64 + 16#64) = s.getReg .x23 := by
    rw [hslot 16 (by simp), hu_s7]
  have hsub1 : ∀ rng₁ ∈ htVerTreeScratchMem ++ [(sp₀.toNat - 32, sp₀.toNat)],
      ∃ rng₂ ∈ htVerTreeMem sp₀ ++ [(0x4660, 0x4670)], rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
    intro rng hr
    simp only [htVerTreeScratchMem, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0x1000, 0x11c0), by simp [htVerTreeMem], le_rfl, le_rfl⟩
    · exact ⟨(0x1200, 0x1220), by simp [htVerTreeMem], le_rfl, le_rfl⟩
    · exact ⟨(0x2800, 0x2980), by simp [htVerTreeMem], le_rfl, le_rfl⟩
    · exact ⟨(sp₀.toNat - 32, sp₀.toNat), by simp [htVerTreeMem], le_rfl, le_rfl⟩
  have hsub2 : ∀ rng₁ ∈ htVerTreeScratchMem ++ [((0x4660 : Nat), (0x4670 : Nat))],
      ∃ rng₂ ∈ htVerTreeMem sp₀ ++ [(0x4660, 0x4670)], rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
    intro rng hr
    simp only [htVerTreeScratchMem, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0x1000, 0x11c0), by simp [htVerTreeMem], le_rfl, le_rfl⟩
    · exact ⟨(0x1200, 0x1220), by simp [htVerTreeMem], le_rfl, le_rfl⟩
    · exact ⟨(0x2800, 0x2980), by simp [htVerTreeMem], le_rfl, le_rfl⟩
    · exact ⟨(0x4660, 0x4670), by simp, le_rfl, le_rfl⟩
  refine ⟨by rw [htpc, hw_ra], HoutAt.of_memEq hmemE hwH, ?_, ?_, ?_, ?_⟩
  · intro r hr
    cases r with
    | x0 => simp [MachineState.getReg]
    | x1 => rw [ht1, hw_ra]
    | x2 => rw [ht2]
    | x22 => rw [ht22, hw_s6]
    | x23 => rw [ht23, hw_s7]
    | _ =>
      first
        | exact absurd (by decide : _ ∈ htVerTreeClob) hr
        | (rw [hregsE _ (by decide), hregsW _ (by decide), hregsU _ (by decide)])
  · intro a ha
    rw [hmemE a, (MemEqOutside.mono hmemW hsub2) a ha, (MemEqOutside.mono hmemU hsub1) a ha]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; omega

/-! ============================================================================
    SECTION 8: The `_start` code slice (shared by `VerHtLoop`, `BgsVerify` and `VerifyProof`)
    ============================================================================ -/

/-- The `353` RV64IM instructions of `verify`'s `_start` (`0x1000..0x1584`, words `0..352`). -/
def verifyTopCode : List (BitVec 32) := [
  0x584000ef#32, 0x2bc010ef#32, 0x034010ef#32, 0x56051663#32, 0x00d00513#32, 0x545000ef#32,
  0x00001337#32, 0x00881293#32, 0x0032e293#32, 0x00533023#32, 0x00e33423#32, 0x00f33823#32,
  0x03003383#32, 0x00733c23#32, 0x03803383#32, 0x02733023#32, 0x04003383#32, 0x02733423#32,
  0x04803383#32, 0x02733823#32, 0x02033c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32,
  0x00001637#32, 0x24060613#32, 0x00000073#32, 0x1c8010ef#32, 0x50050463#32, 0x1f9000ef#32,
  0x000012b7#32, 0x24028293#32, 0x0002b303#32, 0x01b35213#32, 0x0082bd83#32, 0x00800413#32,
  0x03600a13#32, 0x000012b7#32, 0x33028293#32, 0x00141313#32, 0x006282b3#32, 0x0002d503#32,
  0x0b1000ef#32, 0x04040863#32, 0x00100293#32, 0x02540863#32, 0x00241393#32, 0x008383b3#32,
  0xfff38293#32, 0x005dd2b3#32, 0x01f2f293#32, 0xffa38313#32, 0x006dd333#32, 0x00337313#32,
  0x00531313#32, 0x0062e933#32, 0x0200006f#32, 0x004dd293#32, 0x01f2f293#32, 0x003df313#32,
  0x00531313#32, 0x0062e933#32, 0x0080006f#32, 0x00fdf913#32, 0x00241393#32, 0x008383b3#32,
  0x00438393#32, 0x007dd9b3#32, 0x01f9f993#32, 0x03091493#32, 0x009264b3#32, 0x00040513#32,
  0x439000ef#32, 0x000012b7#32, 0x32028293#32, 0x0052c303#32, 0x000012b7#32, 0x30028293#32,
  0x0052c683#32, 0x40d30633#32, 0x30000513#32, 0x00c41393#32, 0x00756533#32, 0x01099393#32,
  0x00756533#32, 0x00500393#32, 0x01c39393#32, 0x00756533#32, 0x00048593#32, 0x00100893#32,
  0x2f9000ef#32, 0x00800393#32, 0x06740663#32, 0x00001337#32, 0x40000293#32, 0x00c41393#32,
  0x0072e2b3#32, 0x01099393#32, 0x0072e2b3#32, 0x02881393#32, 0x0072e2b3#32, 0x00933423#32,
  0x00e33823#32, 0x00f33c23#32, 0x02033823#32, 0x02033c23#32, 0x03733023#32, 0x03833423#32,
  0x029c9393#32, 0x0072e2b3#32, 0x00533023#32, 0x00000293#32, 0x00001537#32, 0x04000593#32,
  0x00001637#32, 0x20060613#32, 0x00000073#32, 0x03900513#32, 0x329000ef#32, 0x00000a93#32,
  0x00098b13#32, 0x00400293#32, 0x41528d33#32, 0x30000513#32, 0x00c41393#32, 0x00756533#32,
  0x010b1393#32, 0x00756533#32, 0x01cd1393#32, 0x00756533#32, 0x00048593#32, 0x00000613#32,
  0x000012b7#32, 0x32028293#32, 0x01a282b3#32, 0x0002c683#32, 0x00000893#32, 0x23d000ef#32,
  0x00070b93#32, 0x00078c13#32, 0x00080c93#32, 0x01aa0533#32, 0x321000ef#32, 0x000012b7#32,
  0x32028293#32, 0x01a282b3#32, 0x0002c303#32, 0x000012b7#32, 0x30028293#32, 0x01a282b3#32,
  0x0002c683#32, 0x40d30633#32, 0x30000513#32, 0x00c41393#32, 0x00756533#32, 0x001b4393#32,
  0x01039393#32, 0x00756533#32, 0x01cd1393#32, 0x00756533#32, 0x00048593#32, 0x00000893#32,
  0x1d9000ef#32, 0x00001337#32, 0x001b7293#32, 0x02029063#32, 0x01733823#32, 0x01833c23#32,
  0x02e33023#32, 0x02f33423#32, 0x00181f13#32, 0x01ecef33#32, 0x01c0006f#32, 0x00e33823#32,
  0x00f33c23#32, 0x03733023#32, 0x03833423#32, 0x001c9f13#32, 0x01e86f33#32, 0x001b5b13#32,
  0x50000293#32, 0x00c41393#32, 0x0072e2b3#32, 0x010b1393#32, 0x0072e2b3#32, 0x01cd1393#32,
  0x0072e2b3#32, 0x028f1f13#32, 0x01e2e2b3#32, 0x00533023#32, 0x00933423#32, 0x02033823#32,
  0x02033c23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x20060613#32,
  0x00000073#32, 0x01a03533#32, 0x03850513#32, 0x1dd000ef#32, 0x001a8a93#32, 0x00500293#32,
  0xea5acae3#32, 0x00070b93#32, 0x00078c13#32, 0x00080c93#32, 0xffba0a13#32, 0xfff40413#32,
  0xd40456e3#32, 0x00000413#32, 0x00090993#32, 0x08b40513#32, 0x201000ef#32, 0x00300293#32,
  0x00541e63#32, 0x000b8e13#32, 0x000c0e93#32, 0x000c8f13#32, 0x0019f293#32, 0x40d000ef#32,
  0x0a80006f#32, 0x00001337#32, 0x0019f293#32, 0x02029063#32, 0x01733823#32, 0x01833c23#32,
  0x02e33023#32, 0x02f33423#32, 0x00181f13#32, 0x01ecef33#32, 0x01c0006f#32, 0x00e33823#32,
  0x00f33c23#32, 0x03733023#32, 0x03833423#32, 0x001c9f13#32, 0x01e86f33#32, 0x0019d993#32,
  0x60000293#32, 0x01099393#32, 0x0072e2b3#32, 0x01c41393#32, 0x0072e2b3#32, 0x028f1f13#32,
  0x01e2e2b3#32, 0x00533023#32, 0x00433423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32,
  0x00001537#32, 0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x03800513#32,
  0x0f9000ef#32, 0x00070b93#32, 0x00078c13#32, 0x00080c93#32, 0x00140413#32, 0xf39ff06f#32,
  0x00000193#32, 0x00719293#32, 0x00003337#32, 0xc0030313#32, 0x00628d33#32, 0x000d3983#32,
  0x048d3a83#32, 0x068d3403#32, 0x00100313#32, 0x01331333#32, 0xfff30313#32, 0x00627a33#32,
  0x01325933#32, 0x00001337#32, 0x000032b7#32, 0xa4028293#32, 0x0002be03#32, 0x01c33823#32,
  0x0082be03#32, 0x01c33c23#32, 0x0202be03#32, 0x03c33023#32, 0x0282be03#32, 0x03c33423#32,
  0x02033823#32, 0x02033c23#32, 0x0102be03#32, 0x0302b383#32, 0x00139393#32, 0x007e6e33#32,
  0x030e1e13#32, 0x01233423#32, 0x000012b7#32, 0x35828293#32, 0x00319393#32, 0x007282b3#32,
  0x0002b383#32, 0x004e6293#32, 0x00819e13#32, 0x01c2e2b3#32, 0x00ca1e13#32, 0x01c2e2b3#32,
  0x01839e13#32, 0x01c2e2b3#32, 0x00533023#32, 0x00000293#32, 0x00001537#32, 0x04000593#32,
  0x00001637#32, 0x20060613#32, 0x00000073#32, 0x00018513#32, 0x6fd000ef#32, 0x08050263#32,
  0x000012b7#32, 0x38b2b023#32, 0x00018493#32, 0x008d3c03#32, 0x010d3c83#32, 0xfffc8c93#32,
  0x065000ef#32, 0x00090213#32, 0x00118193#32, 0x00400293#32, 0xf051c2e3#32, 0x00001337#32,
  0x20030313#32, 0x00033283#32, 0x02003383#32, 0x04729263#32, 0x00833283#32, 0x02803383#32,
  0x02729c63#32, 0x00100293#32, 0x00000513#32, 0x00000073#32, 0x00319293#32, 0x00001337#32,
  0x006282b3#32, 0x3582b303#32, 0x000623b7#32, 0x51d38393#32, 0x00730333#32, 0x3462bc23#32,
  0x040d3383#32, 0xea7368e3#32, 0x00100293#32, 0x00100513#32, 0x00000073#32
]

theorem verifyTopCode_len : verifyTopCode.length = 353 := rfl

set_option maxRecDepth 100000 in
theorem verifyTopCode_eq : AutoLayout.VR_CODE_start = verifyTopCode := rfl

theorem codeAt_verifyTop : CodeAt verifyImage 0x1000#64 verifyTopCode :=
  verifyTopCode_eq ▸ AutoLayout.codeAt_VR_start

end ShrincsGolfCandidate.Bgs4.Machine.VerTree
