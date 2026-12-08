import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSign

/-!
# Wave 9B upfront Layer-3 Merkle Cache (`BuildL3Cache.lean`)

When `sign` invokes `ht_build_tree` with `layer = 3, tree = 0, height = 9, targetLeaf = none`
(`htBuildTreeLayout_sign`, `cs = 13`), every completed subtree `(h, nodeIdx)` executes the
13-word `hbtCacheWrite_spec` hook at `rel 159`, writing `merkleNodeOf root` into
`L3_CACHE[(1 << (9 - h)) + nodeIdx]` (`0x80000..0x88000`).

This module proves:
- `SubtreeCacheAt s k baseIdx t` / `L3CacheAt s t`: memory predicate tying `L3_CACHE` to `Scheme.MerkleTree`.
- `L3CacheAt.leftChild`, `L3CacheAt.rightChild`, `L3CacheAt.authPath_slot`: O(1) slot accessors used by
  `SignStart` (`ADDR_TC0`/`ADDR_TC1`) and `BuildL3Leaf` (`auth[3][0..8]` copy).
- `htBuildL3Cache_spec`: `signImage` at `SG_PC_ht_build_tree` with `layer = 3` lockstep-simulates
  `Scheme.buildL3CacheM skSeed` (`392,639` blocks) and populates `L3CacheAt t l3Cache`.

Tail7 overlay (2026-12-05): sections 3 and 4 are proved once for any image carrying the cache-mode layout
`HtBuildTreeLayout image base rcBase wsnBase hrBase 13` (`hbtL3CacheSubtreeGen_spec`, `htBuildL3CacheGen_spec`);
`hbtL3CacheSubtree_spec` and `htBuildL3Cache_spec` keep their parent statements as the instances at
`htBuildTreeLayout_sign`. Absolute data addresses (the cache at `0x80000`, HBUF, HOUT, TSTACK, EBUF, the seed at
`16`/`24`, `HT_PARAMS`) stay constants: they are fixed by the routine's own words, not by the image.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. `L3_CACHE` slot addressing and `SubtreeCacheAt` -/

/-- Exact byte address of `L3_CACHE[(1 << (9 - h)) + idx]`. -/
def l3SlotAddrNat (h idx : Nat) : Nat :=
  0x80000 + 32 * (2 ^ (9 - h) + idx)

/-- Whether slot `(h, idx)` belongs to the height-`k` subtree rooted at `baseIdx`. -/
def L3CacheInSub (k baseIdx h idx : Nat) : Prop :=
  h ≤ k ∧ idx / 2 ^ (k - h) = baseIdx

theorem l3Slot_injective {h₁ n₁ h₂ n₂ : Nat}
    (hh₁ : h₁ ≤ 9) (hn₁ : n₁ < 2 ^ (9 - h₁))
    (hh₂ : h₂ ≤ 9) (hn₂ : n₂ < 2 ^ (9 - h₂))
    (heq : 2 ^ (9 - h₁) + n₁ = 2 ^ (9 - h₂) + n₂) :
    h₁ = h₂ ∧ n₁ = n₂ := by
  have hlt : ∀ a b, a < b → 2 ^ a + (2 ^ a - 1) < 2 ^ b := fun a b hab => by
    have hle : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
    have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
    rw [pow_succ] at hle; omega
  by_cases h12 : 9 - h₁ < 9 - h₂
  · exfalso; have := hlt (9 - h₁) (9 - h₂) h12; omega
  · by_cases h21 : 9 - h₂ < 9 - h₁
    · exfalso; have := hlt (9 - h₂) (9 - h₁) h21; omega
    · have hh : h₁ = h₂ := by omega
      subst hh; exact ⟨rfl, by omega⟩

theorem l3SlotAddr_toNat {h idx : Nat} (hh : h ≤ 9) (hidx : idx < 2 ^ (9 - h)) {off : Nat} (hoff : off ≤ 16) :
    (ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - h) + idx)) + BitVec.ofNat 64 off).toNat =
      l3SlotAddrNat h idx + off := by
  have h2le : 2 ^ (9 - h) ≤ 512 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - h ≤ 9 by omega)
  have hbase : (ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - h) + idx))).toNat = l3SlotAddrNat h idx := by
    rw [BitVec.toNat_add, show ADDR_L3_CACHE.toNat = 0x80000 by decide, bv_ofNat_toNat_small (by omega)]
    unfold l3SlotAddrNat; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, hbase, bv_ofNat_toNat_small (by omega)]
  unfold l3SlotAddrNat; exact Nat.mod_eq_of_lt (by omega)

theorem l3SlotAddr_in_cache {h idx : Nat} (hh : h ≤ 9) (hidx : idx < 2 ^ (9 - h)) {off : Nat} (hoff : off ≤ 16) :
    0x80000 ≤ l3SlotAddrNat h idx + off ∧ l3SlotAddrNat h idx + off < 0x88000 := by
  have h2le : 2 ^ (9 - h) ≤ 512 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - h ≤ 9 by omega)
  unfold l3SlotAddrNat; omega

theorem l3Slot_disjoint_range {h₁ n₁ h₂ n₂ : Nat}
    (hh₁ : h₁ ≤ 9) (hn₁ : n₁ < 2 ^ (9 - h₁))
    (hh₂ : h₂ ≤ 9) (hn₂ : n₂ < 2 ^ (9 - h₂))
    (hne : h₁ ≠ h₂ ∨ n₁ ≠ n₂) {off : Nat} (hoff : off ≤ 16) :
    l3SlotAddrNat h₁ n₁ + off < l3SlotAddrNat h₂ n₂ ∨
      l3SlotAddrNat h₂ n₂ + 24 ≤ l3SlotAddrNat h₁ n₁ + off := by
  have hne_s : 2 ^ (9 - h₁) + n₁ ≠ 2 ^ (9 - h₂) + n₂ := fun heq => by
    have ⟨rfl, rfl⟩ := l3Slot_injective hh₁ hn₁ hh₂ hn₂ heq
    exact hne.elim (fun h => h rfl) (fun h => h rfl)
  unfold l3SlotAddrNat; omega

private theorem tstack_addr_toNat (j off : Nat) (hj : j < 10) (hoff : off ≤ 16) :
    (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)).toNat = 0x1600 + 32 * j + off := by
  rw [BitVec.toNat_add, show ADDR_TSTACK.toNat = 0x1600 by decide, bv_ofNat_toNat_small (by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

/-- `L3CacheEqExcept P s t`: `s` and `t` agree on every `L3_CACHE` slot `(h, idx)` not satisfying `P`. -/
def L3CacheEqExcept (P : Nat → Nat → Prop) (s t : MachineState) : Prop :=
  ∀ h idx, h ≤ 9 → idx < 2 ^ (9 - h) → ¬ P h idx →
    ∀ off ∈ [0, 8, 16],
      t.getMem (ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - h) + idx)) + BitVec.ofNat 64 off) =
      s.getMem (ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - h) + idx)) + BitVec.ofNat 64 off)

theorem L3CacheEqExcept.of_memEqOutside {P : Nat → Nat → Prop} {ranges : List (Nat × Nat)} {s t : MachineState}
    (hm : MemEqOutside ranges s t)
    (hdisj : ∀ r ∈ ranges, r.2 ≤ 0x80000 ∨ 0x88000 ≤ r.1) :
    L3CacheEqExcept P s t := fun h idx hh hidx _ off hoff => by
  have hoff16 : off ≤ 16 := by simp at hoff; rcases hoff with rfl | rfl | rfl <;> omega
  apply hm; intro r hr
  have hd := hdisj r hr
  have htn := l3SlotAddr_toNat hh hidx hoff16
  have hin := l3SlotAddr_in_cache hh hidx hoff16
  omega

theorem L3CacheEqExcept.of_highMem_nil {P : Nat → Nat → Prop} {s t : MachineState}
    (hm : HighMemEqOutside [] s t) : L3CacheEqExcept P s t := fun h idx hh hidx _ off hoff => by
  have hoff16 : off ≤ 16 := by simp at hoff; rcases hoff with rfl | rfl | rfl <;> omega
  have htn := l3SlotAddr_toNat hh hidx hoff16
  have hin := l3SlotAddr_in_cache hh hidx hoff16
  exact hm _ (by omega) (fun _ h => nomatch h)

theorem HoutAt.of_highMem_nil {s t : MachineState} {ans : BitVec 256}
    (hh : HoutAt s ans) (hm : HighMemEqOutside [] s t) : HoutAt t ans := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hh.1]; exact hm 0x1200#64 (by decide) (fun _ h => nomatch h)
  · rw [← hh.2.1]; exact hm 0x1208#64 (by decide) (fun _ h => nomatch h)
  · rw [← hh.2.2.1]; exact hm 0x1210#64 (by decide) (fun _ h => nomatch h)
  · rw [← hh.2.2.2]; exact hm 0x1218#64 (by decide) (fun _ h => nomatch h)

private theorem houtAt_of_memEqOutside {s t : MachineState} {ans : BitVec 256} {ranges : List (Nat × Nat)}
    (hh : HoutAt s ans) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ r ∈ ranges, r.2 ≤ 0x1200 ∨ 0x1220 ≤ r.1) : HoutAt t ans := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hh.1]; exact hm 0x1200#64 (fun r hr => by have := hdisj r hr; simp; omega)
  · rw [← hh.2.1]; exact hm 0x1208#64 (fun r hr => by have := hdisj r hr; simp; omega)
  · rw [← hh.2.2.1]; exact hm 0x1210#64 (fun r hr => by have := hdisj r hr; simp; omega)
  · rw [← hh.2.2.2]; exact hm 0x1218#64 (fun r hr => by have := hdisj r hr; simp; omega)

theorem L3CacheEqExcept.of_single_slot {P : Nat → Nat → Prop} {h₀ n₀ : Nat} {s t : MachineState}
    (hh₀ : h₀ ≤ 9) (hn₀ : n₀ < 2 ^ (9 - h₀)) (hp : P h₀ n₀)
    (hm : MemEqOutside [(0x80000 + 32 * (2 ^ (9 - h₀) + n₀), 0x80000 + 32 * (2 ^ (9 - h₀) + n₀) + 24)] s t) :
    L3CacheEqExcept P s t := fun h idx hh hidx hnp off hoff => by
  have hoff16 : off ≤ 16 := by simp at hoff; rcases hoff with rfl | rfl | rfl <;> omega
  have hne : h ≠ h₀ ∨ idx ≠ n₀ := by
    by_contra hcon; push Not at hcon; rcases hcon with ⟨rfl, rfl⟩; exact hnp hp
  apply hm; intro r hr; simp at hr; rw [hr]
  rw [l3SlotAddr_toNat hh hidx hoff16]
  exact l3Slot_disjoint_range hh hidx hh₀ hn₀ hne hoff16

theorem L3CacheEqExcept.trans {P Q R : Nat → Nat → Prop} {s m t : MachineState}
    (h1 : L3CacheEqExcept P s m) (h2 : L3CacheEqExcept Q m t)
    (hP : ∀ h n, P h n → R h n) (hQ : ∀ h n, Q h n → R h n) :
    L3CacheEqExcept R s t := fun h idx hh hidx hnr off hoff =>
  (h2 h idx hh hidx (fun hq => hnr (hQ h idx hq)) off hoff).trans
    (h1 h idx hh hidx (fun hp => hnr (hP h idx hp)) off hoff)

theorem L3CacheEqExcept.mono {P Q : Nat → Nat → Prop} {s t : MachineState}
    (h1 : L3CacheEqExcept P s t) (hPQ : ∀ h n, P h n → Q h n) :
    L3CacheEqExcept Q s t := fun h idx hh hidx hnq off hoff =>
  h1 h idx hh hidx (fun hp => hnq (hPQ h idx hp)) off hoff

/-- Subtree invariant: every node in the height-`k` subtree `tree` rooted at `baseIdx`
    matches its slot in `L3_CACHE`. -/
def SubtreeCacheAt (s : MachineState) : Nat → Nat → MerkleTree → Prop
  | 0, baseIdx, t => L3CacheSlot s 0 baseIdx (merkleNodeOf t.root)
  | k + 1, baseIdx, .node ans l r =>
      L3CacheSlot s (k + 1) baseIdx (merkleNodeOf ans) ∧
      SubtreeCacheAt s k (2 * baseIdx) l ∧
      SubtreeCacheAt s k (2 * baseIdx + 1) r
  | _ + 1, _, .leaf _ => False

/-- Full Layer-3 Merkle cache at `ADDR_L3_CACHE = 0x80000`. -/
def L3CacheAt (s : MachineState) (t : MerkleTree) : Prop :=
  SubtreeCacheAt s 9 0 t

theorem SubtreeCacheAt.of_eqExcept {s t : MachineState} {P : Nat → Nat → Prop} :
    ∀ {k baseIdx : Nat} {tr : MerkleTree},
      k ≤ 9 → baseIdx < 2 ^ (9 - k) →
      SubtreeCacheAt s k baseIdx tr →
      L3CacheEqExcept P s t →
      (∀ h idx, L3CacheInSub k baseIdx h idx → ¬ P h idx) →
      SubtreeCacheAt t k baseIdx tr
  | 0, baseIdx, tr, _, hbi, hsub, heq, hdisj => by
      refine hsub.of_memEq (heq 0 baseIdx (by omega) hbi (hdisj 0 baseIdx ⟨le_rfl, by simp⟩))
  | k + 1, baseIdx, .leaf _, _, _, hsub, _, _ => hsub.elim
  | k + 1, baseIdx, .node ans l r, hk, hbi, ⟨hroot, hl, hr⟩, heq, hdisj => by
      have hpow : 2 ^ (9 - k) = 2 * 2 ^ (9 - (k + 1)) := by
        rw [show 9 - k = (9 - (k + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
      refine ⟨hroot.of_memEq (heq (k + 1) baseIdx hk hbi
        (hdisj (k + 1) baseIdx ⟨le_rfl, by simp⟩)),
        SubtreeCacheAt.of_eqExcept (by omega) (by omega) hl heq (fun h idx ⟨hh, hd⟩ =>
          hdisj h idx ⟨by omega, by
            rw [show k + 1 - h = (k - h) + 1 by omega, div_pow_succ, hd]; omega⟩),
        SubtreeCacheAt.of_eqExcept (by omega) (by omega) hr heq (fun h idx ⟨hh, hd⟩ =>
          hdisj h idx ⟨by omega, by
            rw [show k + 1 - h = (k - h) + 1 by omega, div_pow_succ, hd]; omega⟩)⟩

theorem L3CacheAt.of_memEqOutside {s t : MachineState} {tr : MerkleTree} {ranges : List (Nat × Nat)}
    (hc : L3CacheAt s tr) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ r ∈ ranges, r.2 ≤ 0x80000 ∨ 0x88000 ≤ r.1) :
    L3CacheAt t tr :=
  SubtreeCacheAt.of_eqExcept le_rfl (by decide) hc
    (L3CacheEqExcept.of_memEqOutside (P := fun _ _ => False) hm hdisj)
    (fun _ _ _ hf => hf)

/-! ### 2. O(1) accessors from `L3CacheAt` (`leftChild`, `rightChild`, `authPath`) -/

theorem L3CacheAt.leftChild {s : MachineState} {tr : MerkleTree} (hc : L3CacheAt s tr) :
    L3CacheSlot s 8 0 tr.leftChild := by
  cases tr with
  | leaf _ => exact hc.elim
  | node ans l r =>
      obtain ⟨_, hl, _⟩ := hc
      cases l with
      | leaf _ => exact hl.elim
      | node _ _ _ => exact hl.1

theorem L3CacheAt.rightChild {s : MachineState} {tr : MerkleTree} (hc : L3CacheAt s tr) :
    L3CacheSlot s 8 1 tr.rightChild := by
  cases tr with
  | leaf _ => exact hc.elim
  | node ans l r =>
      obtain ⟨_, _, hr⟩ := hc
      cases r with
      | leaf _ => exact hr.elim
      | node _ _ _ => exact hr.1

theorem SubtreeCacheAt.root_slot {s : MachineState} {k baseIdx : Nat} {tr : MerkleTree}
    (hc : SubtreeCacheAt s k baseIdx tr) :
    L3CacheSlot s k baseIdx (merkleNodeOf tr.root) := by
  cases k with
  | zero => exact hc
  | succ k' =>
      cases tr with
      | leaf _ => exact hc.elim
      | node ans l r => exact hc.1

theorem authPath_length : ∀ (k tl : Nat) (tr : MerkleTree),
    (∀ s baseIdx, SubtreeCacheAt s k baseIdx tr → (tr.authPath k tl).length = k)
  | 0, _, _, _, _, _ => rfl
  | k + 1, tl, .leaf _, _, _, hc => hc.elim
  | k + 1, tl, .node _ l r, s, baseIdx, ⟨_, hl, hr⟩ => by
      unfold MerkleTree.authPath
      split_ifs
      · simp [authPath_length k tl l s (2 * baseIdx) hl]
      · simp [authPath_length k tl r s (2 * baseIdx + 1) hr]

theorem SubtreeCacheAt.authPath_slot {s : MachineState} :
    ∀ {k baseIdx tl h : Nat} {tr : MerkleTree},
      SubtreeCacheAt s k baseIdx tr →
      tl / 2 ^ k = baseIdx → h < k →
      L3CacheSlot s h ((tl / 2 ^ h) ^^^ 1) ((tr.authPath k tl).getD h 0)
  | 0, _, _, _, _, _, _, hh => by omega
  | k + 1, baseIdx, tl, h, .leaf _, hc, _, _ => hc.elim
  | k + 1, baseIdx, tl, h, .node _ l r, ⟨_, hl, hr⟩, hin, hh => by
      have hdiv : tl / 2 ^ k = 2 * baseIdx + (tl / 2 ^ k) % 2 := by
        have h1 : (tl / 2 ^ k) / 2 = baseIdx := by rw [← div_pow_succ]; exact hin
        omega
      unfold MerkleTree.authPath
      split_ifs with hpar
      · have hlen := authPath_length k tl l s (2 * baseIdx) hl
        rw [getD_append_sing, hlen]
        by_cases hlt : h < k
        · rw [if_pos hlt]
          exact SubtreeCacheAt.authPath_slot hl (by omega) hlt
        · have heq : h = k := by omega
          subst heq
          rw [if_neg (lt_irrefl _), if_pos rfl]
          have hslot : (tl / 2 ^ h) ^^^ 1 = 2 * baseIdx + 1 := by
            rw [show tl / 2 ^ h = 2 * baseIdx by omega, two_mul_xor_one]
          rw [hslot]
          exact hr.root_slot
      · have hlen := authPath_length k tl r s (2 * baseIdx + 1) hr
        rw [getD_append_sing, hlen]
        by_cases hlt : h < k
        · rw [if_pos hlt]
          exact SubtreeCacheAt.authPath_slot hr (by omega) hlt
        · have heq : h = k := by omega
          subst heq
          rw [if_neg (lt_irrefl _), if_pos rfl]
          have hslot : (tl / 2 ^ h) ^^^ 1 = 2 * baseIdx := by
            rw [show tl / 2 ^ h = 2 * baseIdx + 1 by omega, two_mul_add_one_xor_one]
          rw [hslot]
          exact hl.root_slot

/-- O(1) auth-path slot lookup for `BuildL3Leaf`: for any `leaf3 < 512` and `h < 9`,
    `L3_CACHE[(1 << (9 - h)) + ((leaf3 >> h) ^ 1)]` holds `(l3Cache.authPath 9 leaf3).getD h 0`. -/
theorem L3CacheAt.authPath_slot {s : MachineState} {tr : MerkleTree}
    (hc : L3CacheAt s tr) {leaf3 h : Nat} (hl3 : leaf3 < 512) (hh : h < 9) :
    L3CacheSlot s h ((leaf3 / 2 ^ h) ^^^ 1) ((tr.authPath 9 leaf3).getD h 0) :=
  SubtreeCacheAt.authPath_slot hc (Nat.div_eq_of_lt hl3) hh

/-! ### 3. Subtree induction for `buildTreeCacheM skSeed 3 0 k baseIdx` -/

/-- Memory footprint of `ht_build_tree` when populating `L3_CACHE`: `htBuildTreeMem sp` plus `L3_CACHE`. -/
def htBuildL3CacheMem (sp : Word) : List (Nat × Nat) :=
  (0x80000, 0x88000) :: htBuildTreeMem sp

theorem htBuildL3CacheMem_of_buildTree {sp : Word} {s t : MachineState}
    (h : HighMemEqOutside (htBuildTreeMem sp) s t) :
    HighMemEqOutside (htBuildL3CacheMem sp) s t :=
  h.mono (fun r hr => ⟨r, List.mem_cons_of_mem _ hr, le_rfl, le_rfl⟩)

theorem l3CacheInSub_left {k baseIdx h idx : Nat}
    (h1 : L3CacheInSub k (2 * baseIdx) h idx) : L3CacheInSub (k + 1) baseIdx h idx :=
  ⟨by have := h1.1; omega, by have := h1.1; rw [show k + 1 - h = (k - h) + 1 by omega, div_pow_succ, h1.2]; omega⟩

theorem l3CacheInSub_right {k baseIdx h idx : Nat}
    (h1 : L3CacheInSub k (2 * baseIdx + 1) h idx) : L3CacheInSub (k + 1) baseIdx h idx :=
  ⟨by have := h1.1; omega, by have := h1.1; rw [show k + 1 - h = (k - h) + 1 by omega, div_pow_succ, h1.2]; omega⟩

theorem l3CacheInSub_left_right_disj {k baseIdx h idx : Nat}
    (h1 : L3CacheInSub k (2 * baseIdx) h idx) (h2 : L3CacheInSub k (2 * baseIdx + 1) h idx) : False := by
  have := h1.2.symm.trans h2.2; omega

/-- Post-order subtree induction for `ht_build_tree` in cache mode (`cs = 13`, `layer = 3`, `tree = 0`,
    `height = 9`, `targetLeaf = none`) in any image carrying the layout `lay` (Tail7: generic in the image,
    so that a second image can reuse it): lockstep-simulates `buildTreeCacheM skSeed 3 0 k baseIdx` and
    populates `SubtreeCacheAt t k baseIdx tr`, preserving all `L3_CACHE` slots outside `L3CacheInSub k baseIdx`. -/
theorem hbtL3CacheSubtreeGen_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase 13)
    (skSeed : BitVec 128) (ab : Nat) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x88000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES) :
    ∀ (k baseIdx : Nat) (s : MachineState),
      k ≤ 9 → baseIdx < 2 ^ (9 - k) →
      s.pc = base + BitVec.ofNat 64 (4 * 10) →
      s.getReg .x2 = sp - 48#64 →
      s.getReg .x8 = BitVec.ofNat 64 ab →
      s.getReg .x9 = 3#64 →
      s.getReg .x18 = 0#64 →
      s.getReg .x19 = 9#64 →
      s.getReg .x20 = targetLeafWord none →
      s.getReg .x22 = BitVec.ofNat 64 (baseIdx * 2 ^ k) →
      s.getReg .x23 = 512#64 →
      s.getReg .x26 = BitVec.ofNat 64 (htL 3) →
      s.getReg .x27 = BitVec.ofNat 64 (htW 3 - 1) →
      s.getReg .x17 = 1#64 →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      s.getMem (htNAddr 3) = BitVec.ofNat 64 (htN 3) →
      SimRun image s (buildTreeCacheM skSeed 3 0 k baseIdx) (subtreeMaxSteps k)
        (fun t tr cost =>
          t.pc = base + BitVec.ofNat 64 (4 * (159 + 13)) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ k - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 k ∧
          t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf tr.root) ∧
          t.getReg .x15 = nodeLo1 (merkleNodeOf tr.root) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf tr.root)) ∧
          HoutAt t tr.root ∧
          SubtreeCacheAt t k baseIdx tr ∧
          RegsPreserved hbtBodyClob s t ∧
          HighMemEqOutside (htBuildL3CacheMem sp) s t ∧
          L3CacheEqExcept (L3CacheInSub k baseIdx) s t ∧
          StackSavedPreserved sp s t ∧
          TStackPreservedFrom k s t ∧
          cost.steps ≤ subtreeMaxSteps k ∧ cost.cycles ≤ subtreeMaxCycles k) := by
  have hsp_lo' : 0x6000 ≤ sp.toNat - 48 := by omega
  intro k
  induction k with
  | zero =>
      intro baseIdx s _ hbi hpc hx2 hs0 hs1 hs2 hs3 hs4 hs6 hs7 hs10 hs11 ha7 hsk0 hsk1 hN
      have hbi_512 : baseIdx < 512 := by simpa using hbi
      have hbi_4096 : baseIdx < 4096 := by omega
      have hs6' : s.getReg .x22 = BitVec.ofNat 64 baseIdx := by simpa using hs6
      unfold buildTreeCacheM
      split_ifs with hpres
      · -- present leaf (`baseIdx < 416`)
        have hleaf := hbtLeaf_spec lay skSeed 3 0 baseIdx (s.getReg .x21).toNat 0 none none sp
          (by decide) hbi_4096 (fun _ h => nomatch h) (fun h => nomatch h) hpres
          hsp_al hsp_lo' hsp_hi s hpc hx2 hs1 hs2 hs4
          (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (s.getReg .x21).isLt]))
          hs6' hs10 hs11 ha7 hsk0 hsk1 hN (fun h => nomatch h)
        rw [show leafSaveV none none baseIdx = none from rfl] at hleaf
        have hcomp : (do let (nd, _) ← leafM skSeed 3 0 baseIdx none; pure (MerkleTree.leaf nd)) =
            (leafM skSeed 3 0 baseIdx none >>= fun res => pure (.leaf res.1)) := rfl
        rw [hcomp]
        have hbind := SimRun.bind (m₁ := 55000) (ideal₂ := fun res => pure (MerkleTree.leaf res.1)) (m₂ := 29)
          (P₂ := fun _ res _ t tr c =>
            tr = MerkleTree.leaf res.1 ∧
            t.pc = base + BitVec.ofNat 64 (4 * (159 + 13)) ∧
            t.getReg .x22 = BitVec.ofNat 64 baseIdx ∧
            t.getReg .x24 = 0#64 ∧
            t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
            t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
            t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
            HoutAt t res.1 ∧
            L3CacheSlot t 0 baseIdx (merkleNodeOf res.1) ∧
            RegsPreserved hbtBodyClob s t ∧
            HighMemEqOutside (htBuildL3CacheMem sp) s t ∧
            L3CacheEqExcept (L3CacheInSub 0 baseIdx) s t ∧
            StackSavedPreserved sp s t ∧
            TStackPreservedFrom 0 s t ∧
            c.steps ≤ 29 ∧ c.cycles ≤ 29)
          hleaf (fun u ⟨nd, _⟩ c1 ⟨hu_pc, _, hu_14, hu_15, hu_16, hu_hout, hu_22, hu_24, hu_25, hregsL, hhighL, _, _, _, _⟩ _ => by
            obtain ⟨kA, u1, hstA, hkA, hu1_pc, hregsA, hhighA0, htsA, _, _⟩ :=
              hbtAuthCheck_spec lay 9 0 baseIdx ab none (merkleNodeOf nd)
                (by decide) (by decide) (by decide) hbi_4096 (fun _ h => nomatch h)
                u hu_pc (by rw [hregsL .x8 (by decide), hs0])
                (by rw [hregsL .x19 (by decide), hs3])
                (by rw [hregsL .x20 (by decide), hs4]) hu_24 hu_25 hu_14 hu_15 hu_16
                (fun _ h => nomatch h)
            obtain ⟨t, hstC, ht_pc, hslot, hregsC, hmemC⟩ :=
              hbtCacheWrite_spec lay 0 baseIdx (merkleNodeOf nd) (by decide) hbi u1 hu1_pc
                (by rw [hregsA .x9 (by decide), hregsL .x9 (by decide), hs1])
                (by rw [hregsA .x24 (by decide), hu_24])
                (by rw [hregsA .x25 (by decide), hu_25])
                (by rw [hregsA .x14 (by decide), hu_14])
                (by rw [hregsA .x15 (by decide), hu_15])
                (by rw [hregsA .x16 (by decide), hu_16])
            have hregs_u_t : RegsPreserved [.x1, .x5, .x6, .x7, .x10] u t :=
              hregsA.trans hregsC (by decide) (by decide)
            have hhighL' : HighMemEqOutside (htBuildL3CacheMem sp) s u :=
              hhighL.mono (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl
                · exact ⟨(0x1000, 0x11c0), by simp [htBuildL3CacheMem, htBuildTreeMem], le_rfl, le_rfl⟩
                · exact ⟨(0x1200, 0x1220), by simp [htBuildL3CacheMem, htBuildTreeMem], le_rfl, le_rfl⟩
                · exact ⟨(0x2800, 0x2980), by simp [htBuildL3CacheMem, htBuildTreeMem], le_rfl, le_rfl⟩
                · exact ⟨(0x2a00, 0x2a80), by simp [htBuildL3CacheMem, htBuildTreeMem], le_rfl, by omega⟩
                · exact ⟨(sp.toNat - 48, sp.toNat), by simp [htBuildL3CacheMem, htBuildTreeMem], by omega, le_rfl⟩)
            have hhighA : HighMemEqOutside (htBuildL3CacheMem sp) u u1 :=
              hhighA0.mono (fun _ h => nomatch h)
            have hhighC : HighMemEqOutside (htBuildL3CacheMem sp) u1 t :=
              (HighMemEqOutside.of_memEqOutside hmemC).mono (fun r hr => by
                simp at hr; rw [hr]
                exact ⟨(0x80000, 0x88000), by simp [htBuildL3CacheMem], by omega, by omega⟩)
            have hcacheL : L3CacheEqExcept (L3CacheInSub 0 baseIdx) s u := fun h idx hh hidx _ off hoff => by
              have hoff16 : off ≤ 16 := by simp at hoff; rcases hoff with rfl | rfl | rfl <;> omega
              have htn := l3SlotAddr_toNat hh hidx hoff16
              have hin := l3SlotAddr_in_cache hh hidx hoff16
              exact hhighL _ (by omega) (by
                intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
            have hcacheA : L3CacheEqExcept (L3CacheInSub 0 baseIdx) u u1 :=
              L3CacheEqExcept.of_highMem_nil hhighA0
            have hcacheC : L3CacheEqExcept (L3CacheInSub 0 baseIdx) u1 t :=
              L3CacheEqExcept.of_single_slot (by decide) hbi ⟨le_rfl, by simp⟩ hmemC
            have hstkL : StackSavedPreserved sp s u :=
              StackSavedPreserved.of_highMem hhighL hsp_al hsp_lo' hsp_hi (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl <;> [left; left; left; left; right] <;> omega)
            have hstkA : StackSavedPreserved sp u u1 :=
              StackSavedPreserved.of_highMem hhighA0 hsp_al hsp_lo' hsp_hi (fun _ h => nomatch h)
            have hstkC : StackSavedPreserved sp u1 t :=
              StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemC) hsp_al hsp_lo' hsp_hi
                (fun r hr => by simp at hr; rw [hr]; left; omega)
            have htsL : TStackPreservedFrom 0 s u := fun j _ h10 =>
              have go : ∀ off ≤ 16, u.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) =
                  s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff => by
                have htn := tstack_addr_toNat j off h10 hoff
                exact hhighL _ (by omega) (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
              ⟨by simpa using go 0 (by omega), go 8 (by omega), go 16 (by omega)⟩
            have htsC : TStackPreservedFrom 0 u1 t :=
              TStackPreservedFrom.of_memEqOutside hmemC (fun r hr => by simp at hr; rw [hr]; right; omega)
            have hhout_t : HoutAt t nd :=
              houtAt_of_memEqOutside (HoutAt.of_highMem_nil hu_hout hhighA0) hmemC (fun r hr => by simp at hr; rw [hr]; right; omega)
            refine (SimRun.of_steps_val (MerkleTree.leaf nd) (Steps.of_eq (hstA.trans hstC) rfl rfl)).conseq (m₂ := 29) (by omega) ?_
            rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
            exact ⟨rfl, ht_pc,
                by rw [hregs_u_t .x22 (by decide), hu_22],
                by rw [hregs_u_t .x24 (by decide), hu_24],
                by rw [hregs_u_t .x25 (by decide), hu_25],
                by rw [hregs_u_t .x14 (by decide), hu_14],
                by rw [hregs_u_t .x15 (by decide), hu_15],
                by rw [hregs_u_t .x16 (by decide), hu_16],
                hhout_t, hslot,
                hregsL.trans hregs_u_t (fun _ h => h) (by decide),
                (hhighL'.trans hhighA).trans hhighC,
                (hcacheL.trans hcacheA (fun _ _ h => h) (fun _ _ h => h)).trans hcacheC (fun _ _ h => h) (fun _ _ h => h),
                (hstkL.trans hstkA).trans hstkC,
                (htsL.trans htsA).trans htsC,
                by simp; omega, by simp; omega⟩)
        refine hbind.conseq (m₂ := subtreeMaxSteps 0) (by unfold subtreeMaxSteps; omega) ?_
        rintro t tr c ⟨_, res, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
          ⟨rfl, ht_pc, ht_22, ht_24, ht_25, ht_14, ht_15, ht_16, ht_hout, hslot, hregs, hhigh, hcache, hstk, hts, hst2, hcy2⟩, _, rfl⟩ _
        exact ⟨ht_pc, by simpa using ht_22, ht_24, ht_25, ht_14, ht_15, ht_16, ht_hout, hslot,
          hregs, hhigh, hcache, hstk, hts,
          by simp only [ExecCost.add, subtreeMaxSteps]; omega,
          by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩
      · -- pad leaf (`416 ≤ baseIdx < 512`)
        have hpad := hbtPadLeaf_spec lay skSeed 3 0 baseIdx
          (by decide) hbi_4096 hpres s hpc hs1 hs2 hs6' hs10 hsk0 hsk1 hN
        refine (SimRun.bind (ideal₂ := fun nd => pure (MerkleTree.leaf nd)) (m₂ := 29)
          (P₂ := fun _ nd _ t tr c =>
            tr = MerkleTree.leaf nd ∧
            t.pc = base + BitVec.ofNat 64 (4 * (159 + 13)) ∧
            t.getReg .x22 = BitVec.ofNat 64 baseIdx ∧
            t.getReg .x24 = 0#64 ∧
            t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
            t.getReg .x14 = nodeLo0 (merkleNodeOf nd) ∧
            t.getReg .x15 = nodeLo1 (merkleNodeOf nd) ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf nd)) ∧
            HoutAt t nd ∧
            L3CacheSlot t 0 baseIdx (merkleNodeOf nd) ∧
            RegsPreserved hbtBodyClob s t ∧
            HighMemEqOutside (htBuildL3CacheMem sp) s t ∧
            L3CacheEqExcept (L3CacheInSub 0 baseIdx) s t ∧
            StackSavedPreserved sp s t ∧
            TStackPreservedFrom 0 s t ∧
            c.steps ≤ 29 ∧ c.cycles ≤ 29)
          hpad (fun u nd c1 ⟨hu_pc, hu_14, hu_15, hu_16, hu_hout, hu_22, hu_24, hu_25, hregsP, hmemP, _, _⟩ _ => by
            obtain ⟨kA, u1, hstA, hkA, hu1_pc, hregsA, hhighA0, htsA, _, _⟩ :=
              hbtAuthCheck_spec lay 9 0 baseIdx ab none (merkleNodeOf nd)
                (by decide) (by decide) (by decide) hbi_4096 (fun _ h => nomatch h)
                u hu_pc (by rw [hregsP .x8 (by decide), hs0])
                (by rw [hregsP .x19 (by decide), hs3])
                (by rw [hregsP .x20 (by decide), hs4]) hu_24 hu_25 hu_14 hu_15 hu_16
                (fun _ h => nomatch h)
            obtain ⟨t, hstC, ht_pc, hslot, hregsC, hmemC⟩ :=
              hbtCacheWrite_spec lay 0 baseIdx (merkleNodeOf nd) (by decide) hbi u1 hu1_pc
                (by rw [hregsA .x9 (by decide), hregsP .x9 (by decide), hs1])
                (by rw [hregsA .x24 (by decide), hu_24])
                (by rw [hregsA .x25 (by decide), hu_25])
                (by rw [hregsA .x14 (by decide), hu_14])
                (by rw [hregsA .x15 (by decide), hu_15])
                (by rw [hregsA .x16 (by decide), hu_16])
            have hregs_u_t : RegsPreserved [.x1, .x5, .x6, .x7, .x10] u t := hregsA.trans hregsC (by decide) (by decide)
            have hhighP : HighMemEqOutside (htBuildL3CacheMem sp) s u :=
              (HighMemEqOutside.of_memEqOutside hmemP).mono (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> exact ⟨_, by simp [htBuildL3CacheMem, htBuildTreeMem], le_rfl, le_rfl⟩)
            have hhighA : HighMemEqOutside (htBuildL3CacheMem sp) u u1 :=
              hhighA0.mono (fun _ h => nomatch h)
            have hhighC : HighMemEqOutside (htBuildL3CacheMem sp) u1 t :=
              (HighMemEqOutside.of_memEqOutside hmemC).mono (fun r hr => by
                simp at hr; rw [hr]; exact ⟨(0x80000, 0x88000), by simp [htBuildL3CacheMem], by omega, by omega⟩)
            have hcacheP : L3CacheEqExcept (L3CacheInSub 0 baseIdx) s u :=
              L3CacheEqExcept.of_memEqOutside hmemP (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> left <;> omega)
            have hcacheA : L3CacheEqExcept (L3CacheInSub 0 baseIdx) u u1 :=
              L3CacheEqExcept.of_highMem_nil hhighA0
            have hcacheC : L3CacheEqExcept (L3CacheInSub 0 baseIdx) u1 t :=
              L3CacheEqExcept.of_single_slot (by decide) hbi ⟨le_rfl, by simp⟩ hmemC
            have hstkP : StackSavedPreserved sp s u :=
              StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemP) hsp_al hsp_lo' hsp_hi
                (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> left <;> omega)
            have hstkA : StackSavedPreserved sp u u1 :=
              StackSavedPreserved.of_highMem hhighA0 hsp_al hsp_lo' hsp_hi (fun _ h => nomatch h)
            have hstkC : StackSavedPreserved sp u1 t :=
              StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemC) hsp_al hsp_lo' hsp_hi
                (fun r hr => by simp at hr; rw [hr]; left; omega)
            have htsP : TStackPreservedFrom 0 s u :=
              TStackPreservedFrom.of_memEqOutside hmemP (fun r hr => by
                simp at hr; rcases hr with rfl | rfl | rfl <;> [left; left; right] <;> omega)
            have htsC : TStackPreservedFrom 0 u1 t :=
              TStackPreservedFrom.of_memEqOutside hmemC (fun r hr => by simp at hr; rw [hr]; right; omega)
            have hhout_t : HoutAt t nd :=
              houtAt_of_memEqOutside (HoutAt.of_highMem_nil hu_hout hhighA0) hmemC (fun r hr => by simp at hr; rw [hr]; right; omega)
            refine (SimRun.of_steps_val (MerkleTree.leaf nd) (Steps.of_eq (hstA.trans hstC) rfl rfl)).conseq (m₂ := 29) (by omega) ?_
            rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
            exact ⟨rfl, ht_pc,
                by rw [hregs_u_t .x22 (by decide), hu_22],
                by rw [hregs_u_t .x24 (by decide), hu_24],
                by rw [hregs_u_t .x25 (by decide), hu_25],
                by rw [hregs_u_t .x14 (by decide), hu_14],
                by rw [hregs_u_t .x15 (by decide), hu_15],
                by rw [hregs_u_t .x16 (by decide), hu_16],
                hhout_t, hslot,
                hregsP.trans hregs_u_t (fun _ h => h) (by decide),
                (hhighP.trans hhighA).trans hhighC,
                (hcacheP.trans hcacheA (fun _ _ h => h) (fun _ _ h => h)).trans hcacheC (fun _ _ h => h) (fun _ _ h => h),
                (hstkP.trans hstkA).trans hstkC,
                (htsP.trans htsA).trans htsC,
                by simp; omega, by simp; omega⟩)).conseq
          (m₂ := subtreeMaxSteps 0) (by unfold subtreeMaxSteps; omega) ?_
        rintro t tr c ⟨_, nd, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
          ⟨rfl, ht_pc, ht_22, ht_24, ht_25, ht_14, ht_15, ht_16, ht_hout, hslot, hregs, hhigh, hcache, hstk, hts, hst2, hcy2⟩, _, rfl⟩ _
        exact ⟨ht_pc, by simpa using ht_22, ht_24, ht_25, ht_14, ht_15, ht_16, ht_hout, hslot,
          hregs, hhigh, hcache, hstk, hts,
          by simp only [ExecCost.add, subtreeMaxSteps]; omega,
          by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩
  | succ k ih =>
      intro baseIdx s hk hbi hpc hx2 hs0 hs1 hs2 hs3 hs4 hs6 hs7 hs10 hs11 ha7 hsk0 hsk1 hN
      have hpow_succ : 2 ^ (9 - k) = 2 * 2 ^ (9 - (k + 1)) := by
        rw [show 9 - k = (9 - (k + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
      have hbi_l : 2 * baseIdx < 2 ^ (9 - k) := by omega
      have hbi_r : 2 * baseIdx + 1 < 2 ^ (9 - k) := by omega
      have hpow_k : 2 ^ k ≤ 256 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show k ≤ 8 by omega)
      have hpow_mul : 2 ^ (k + 1) * 2 ^ (9 - (k + 1)) = 512 := by
        rw [← Nat.pow_add, show k + 1 + (9 - (k + 1)) = 9 by omega]
      have hleaf_lt : (baseIdx + 1) * 2 ^ (k + 1) ≤ 512 := by
        calc (baseIdx + 1) * 2 ^ (k + 1) ≤ 2 ^ (9 - (k + 1)) * 2 ^ (k + 1) := Nat.mul_le_mul_right (2 ^ (k + 1)) (show baseIdx + 1 ≤ 2 ^ (9 - (k + 1)) by omega)
          _ = 512 := by rw [Nat.mul_comm]; exact hpow_mul
      have hbi_4096 : 2 * baseIdx + 1 < 4096 := by
        have : 2 ^ (9 - k) ≤ 512 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - k ≤ 9 by omega); omega
      have hs6_l : s.getReg .x22 = BitVec.ofNat 64 ((2 * baseIdx) * 2 ^ k) := by
        rw [hs6, show baseIdx * 2 ^ (k + 1) = (2 * baseIdx) * 2 ^ k by rw [pow_succ]; ring]
      -- 1. Left subtree `(k, 2 * baseIdx)`
      have hleft := ih (2 * baseIdx) s (by omega) hbi_l hpc hx2 hs0 hs1 hs2 hs3 hs4 hs6_l hs7 hs10 hs11 ha7 hsk0 hsk1 hN
      unfold buildTreeCacheM
      refine (SimRun.bind (m₂ := 13 + subtreeMaxSteps k + 94)
        (P₂ := fun _ l _ t tr c =>
          (∃ r ans, tr = .node ans l r) ∧
          t.pc = base + BitVec.ofNat 64 (4 * (159 + 13)) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
          t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf tr.root) ∧
          t.getReg .x15 = nodeLo1 (merkleNodeOf tr.root) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf tr.root)) ∧
          HoutAt t tr.root ∧
          SubtreeCacheAt t (k + 1) baseIdx tr ∧
          RegsPreserved hbtBodyClob s t ∧
          HighMemEqOutside (htBuildL3CacheMem sp) s t ∧
          L3CacheEqExcept (L3CacheInSub (k + 1) baseIdx) s t ∧
          StackSavedPreserved sp s t ∧
          TStackPreservedFrom (k + 1) s t ∧
          c.steps ≤ 13 + subtreeMaxSteps k + 94 ∧ c.cycles ≤ 13 + subtreeMaxCycles k + 226)
        hleft (fun u1 l c1 ⟨hu1_pc, hu1_22, hu1_24, hu1_25, hu1_14, hu1_15, hu1_16, _, hsubL, hregsL, hhighL, hcacheL, hstkL, htsL, _, _⟩ _ => by
          -- 2. Push left root onto TSTACK[k], advance leaf to `(2 * baseIdx + 1) * 2 ^ k`
          have hleaf_l_lt : (2 * baseIdx + 1) * 2 ^ k - 1 + 1 < 512 := by
            have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
            have : (2 * baseIdx + 1) * 2 ^ k < (baseIdx + 1) * 2 ^ (k + 1) := by
              rw [pow_succ]; nlinarith
            omega
          obtain ⟨u2, hstPush, hu2_pc, hu2_22, hu2_t0, hu2_t8, hu2_t16, hregsPush, hmemPush⟩ :=
            hbtPushNext_spec lay 9 k baseIdx ((2 * baseIdx + 1) * 2 ^ k - 1)
              (merkleNodeOf l.root) (by decide) (by decide) (by omega) (by omega) hleaf_l_lt
              u1 hu1_pc (by rw [hregsL .x19 (by decide), hs3]) hu1_22
              (by rw [hregsL .x23 (by decide), hs7]; rfl) hu1_24 hu1_25 hu1_14 hu1_15 hu1_16
          have hhighPush : HighMemEqOutside (htBuildL3CacheMem sp) u1 u2 :=
            (HighMemEqOutside.of_memEqOutside hmemPush).mono (fun r hr => by
              simp at hr; rw [hr]; exact ⟨(0x1600, 0x1740), by simp [htBuildL3CacheMem, htBuildTreeMem], by omega, by omega⟩)
          have hcachePush : L3CacheEqExcept (L3CacheInSub (k + 1) baseIdx) u1 u2 :=
            L3CacheEqExcept.of_memEqOutside hmemPush (fun r hr => by simp at hr; rw [hr]; left; omega)
          have hstkPush : StackSavedPreserved sp u1 u2 :=
            StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemPush) hsp_al hsp_lo' hsp_hi
              (fun r hr => by simp at hr; rw [hr]; left; omega)
          have htsPush : TStackPreservedFrom (k + 1) u1 u2 := fun j hj h10 =>
            have go : ∀ off ≤ 16, u2.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) =
                u1.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff => by
              apply hmemPush; intro r hr; simp at hr; rw [hr]
              rw [tstack_addr_toNat j off h10 hoff]; right; omega
            ⟨by simpa using go 0 (by omega), go 8 (by omega), go 16 (by omega)⟩
          have hregs_s_2 : RegsPreserved hbtBodyClob s u2 := hregsL.trans hregsPush (fun _ h => h) (by decide)
          have hhigh_s_2 : HighMemEqOutside (htBuildL3CacheMem sp) s u2 := hhighL.trans hhighPush
          have hcache_s_2 : L3CacheEqExcept (L3CacheInSub (k + 1) baseIdx) s u2 :=
            hcacheL.trans hcachePush (fun _ _ h => l3CacheInSub_left h) (fun _ _ h => h)
          have hsubL_2 : SubtreeCacheAt u2 k (2 * baseIdx) l :=
            SubtreeCacheAt.of_eqExcept (by omega) hbi_l hsubL
              (L3CacheEqExcept.of_memEqOutside (P := fun _ _ => False) hmemPush
                (fun r hr => by simp at hr; rw [hr]; left; omega))
              (fun _ _ _ hf => hf)
          have hlow_2 : ∀ a : Word, a.toNat < 0x1000 → u2.getMem a = s.getMem a := fun a ha =>
            hhigh_s_2 a (by omega) (fun r hr => by
              simp only [htBuildL3CacheMem, htBuildTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          have hN_2 : u2.getMem (htNAddr 3) = BitVec.ofNat 64 (htN 3) := by
            rw [← hN]
            have htn : (htNAddr 3).toNat = 0x2c50 + 128 * 3 := htNAddr_toNat 3 (by decide)
            exact hhigh_s_2 _ (by omega) (fun r hr => by
              simp only [htBuildL3CacheMem, htBuildTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          -- 3. Right subtree `(k, 2 * baseIdx + 1)`
          have hright := ih (2 * baseIdx + 1) u2 (by omega) hbi_r hu2_pc
            (by rw [hregs_s_2 .x2 (by decide), hx2]) (by rw [hregs_s_2 .x8 (by decide), hs0])
            (by rw [hregs_s_2 .x9 (by decide), hs1]) (by rw [hregs_s_2 .x18 (by decide), hs2])
            (by rw [hregs_s_2 .x19 (by decide), hs3]) (by rw [hregs_s_2 .x20 (by decide), hs4])
            (by rw [hu2_22, Nat.sub_add_cancel (by have hpos := Nat.two_pow_pos k; nlinarith)])
            (by rw [hregs_s_2 .x23 (by decide), hs7]) (by rw [hregs_s_2 .x26 (by decide), hs10])
            (by rw [hregs_s_2 .x27 (by decide), hs11]) (by rw [hregs_s_2 .x17 (by decide), ha7])
            (by rw [hlow_2 16#64 (by decide), hsk0]) (by rw [hlow_2 24#64 (by decide), hsk1]) hN_2
          refine (SimRun.steps_then hstPush
            (SimRun.bind (m₂ := 94)
              (P₂ := fun _ r _ t tr c =>
                (∃ ans, tr = .node ans l r) ∧
                t.pc = base + BitVec.ofNat 64 (4 * (159 + 13)) ∧
                t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
                t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
                t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
                t.getReg .x14 = nodeLo0 (merkleNodeOf tr.root) ∧
                t.getReg .x15 = nodeLo1 (merkleNodeOf tr.root) ∧
                t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf tr.root)) ∧
                HoutAt t tr.root ∧
                SubtreeCacheAt t (k + 1) baseIdx tr ∧
                RegsPreserved hbtBodyClob s t ∧
                HighMemEqOutside (htBuildL3CacheMem sp) s t ∧
                L3CacheEqExcept (L3CacheInSub (k + 1) baseIdx) s t ∧
                StackSavedPreserved sp s t ∧
                TStackPreservedFrom (k + 1) s t ∧
                c.steps ≤ 94 ∧ c.cycles ≤ 226)
              hright (fun u3 r c2 ⟨hu3_pc, hu3_22, hu3_24, hu3_25, hu3_14, hu3_15, hu3_16, _, hsubR, hregsR, hhighR, hcacheR, hstkR, htsR, _, _⟩ _ => by
                have hregs_s_3 : RegsPreserved hbtBodyClob s u3 := hregs_s_2.trans hregsR (fun _ h => h) (fun _ h => h)
                have hhigh_s_3 : HighMemEqOutside (htBuildL3CacheMem sp) s u3 := hhigh_s_2.trans hhighR
                have hcache_s_3 : L3CacheEqExcept (L3CacheInSub (k + 1) baseIdx) s u3 :=
                  hcache_s_2.trans hcacheR (fun _ _ h => h) (fun _ _ h => l3CacheInSub_right h)
                have hsubL_3 : SubtreeCacheAt u3 k (2 * baseIdx) l :=
                  SubtreeCacheAt.of_eqExcept (by omega) hbi_l hsubL_2 hcacheR
                    (fun _ _ h1 h2 => l3CacheInSub_left_right_disj h1 h2)
                -- 4. Merge left (TSTACK[k]) and right (`a4..a6`) -> `rel 152`
                have hmerge := hbtMerge_spec lay 3 0 9 k baseIdx
                  (merkleNodeOf l.root) (merkleNodeOf r.root) none
                  (by decide) (by decide) (by decide) (by omega) hbi_4096
                  (fun h => absurd rfl h) (fun _ _ h => nomatch h) (fun _ h => nomatch h)
                  u3 hu3_pc (by rw [hregs_s_3 .x9 (by decide), hs1])
                  (by rw [hregs_s_3 .x18 (by decide), hs2]) (by rw [hregs_s_3 .x19 (by decide), hs3])
                  (by rw [hregs_s_3 .x20 (by decide), hs4]) hu3_24 hu3_25 hu3_14 hu3_15 hu3_16
                  (by rw [(htsR k le_rfl (by omega)).1]; exact hu2_t0)
                  (by rw [(htsR k le_rfl (by omega)).2.1]; exact hu2_t8)
                  (by rw [(htsR k le_rfl (by omega)).2.2]; exact hu2_t16)
                refine (SimRun.bind (ideal₂ := fun ans => pure (MerkleTree.node ans l r)) (m₂ := 29)
                  (P₂ := fun _ ans _ t tr c =>
                    tr = MerkleTree.node ans l r ∧
                    t.pc = base + BitVec.ofNat 64 (4 * (159 + 13)) ∧
                    t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
                    t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
                    t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
                    t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
                    t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
                    t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
                    HoutAt t ans ∧
                    SubtreeCacheAt t (k + 1) baseIdx (.node ans l r) ∧
                    RegsPreserved hbtBodyClob s t ∧
                    HighMemEqOutside (htBuildL3CacheMem sp) s t ∧
                    L3CacheEqExcept (L3CacheInSub (k + 1) baseIdx) s t ∧
                    StackSavedPreserved sp s t ∧
                    TStackPreservedFrom (k + 1) s t ∧
                    c.steps ≤ 29 ∧ c.cycles ≤ 29)
                  hmerge (fun u4 ans c3 ⟨hu4_pc, hu4_14, hu4_15, hu4_16, hu4_hout, hu4_24, hu4_25, hregsM, hmemM, _, _⟩ _ => by
                    obtain ⟨kA, u5, hstA, hkA, hu5_pc, hregsA, hhighA0, htsA0, _, _⟩ :=
                      hbtAuthCheck_spec lay 9 (k + 1) baseIdx ab none (merkleNodeOf ans)
                        (by decide) (by decide) hk (by omega) (fun _ h => nomatch h)
                        u4 hu4_pc (by rw [hregsM .x8 (by decide), hregs_s_3 .x8 (by decide), hs0])
                        (by rw [hregsM .x19 (by decide), hregs_s_3 .x19 (by decide), hs3])
                        (by rw [hregsM .x20 (by decide), hregs_s_3 .x20 (by decide), hs4])
                        hu4_24 hu4_25 hu4_14 hu4_15 hu4_16 (fun _ h => nomatch h)
                    obtain ⟨t, hstC, ht_pc, hslot, hregsC, hmemC⟩ :=
                      hbtCacheWrite_spec lay (k + 1) baseIdx (merkleNodeOf ans) hk hbi u5 hu5_pc
                        (by rw [hregsA .x9 (by decide), hregsM .x9 (by decide), hregs_s_3 .x9 (by decide), hs1])
                        (by rw [hregsA .x24 (by decide), hu4_24])
                        (by rw [hregsA .x25 (by decide), hu4_25])
                        (by rw [hregsA .x14 (by decide), hu4_14])
                        (by rw [hregsA .x15 (by decide), hu4_15])
                        (by rw [hregsA .x16 (by decide), hu4_16])
                    have hregs_4_t : RegsPreserved [.x1, .x5, .x6, .x7, .x10] u4 t := hregsA.trans hregsC (by decide) (by decide)
                    have hregs_3_t : RegsPreserved hbtBodyClob u3 t := hregsM.trans hregs_4_t (by decide) (by decide)
                    have hhighM : HighMemEqOutside (htBuildL3CacheMem sp) u3 u4 :=
                      (HighMemEqOutside.of_memEqOutside hmemM).mono (fun r hr => by
                        simp at hr; rcases hr with rfl | rfl
                        · exact ⟨(0x1000, 0x11c0), by simp [htBuildL3CacheMem, htBuildTreeMem], le_rfl, by omega⟩
                        · exact ⟨(0x1200, 0x1220), by simp [htBuildL3CacheMem, htBuildTreeMem], le_rfl, le_rfl⟩)
                    have hhighA : HighMemEqOutside (htBuildL3CacheMem sp) u4 u5 :=
                      hhighA0.mono (fun _ h => nomatch h)
                    have hhighC : HighMemEqOutside (htBuildL3CacheMem sp) u5 t :=
                      (HighMemEqOutside.of_memEqOutside hmemC).mono (fun r hr => by
                        simp at hr; rw [hr]
                        have h2le : 2 ^ (8 - k) ≤ 512 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 8 - k ≤ 9 by omega)
                        have hbi' : baseIdx < 2 ^ (8 - k) := by simpa [show 9 - (k + 1) = 8 - k by omega] using hbi
                        exact ⟨(0x80000, 0x88000), by simp [htBuildL3CacheMem], by omega, by omega⟩)
                    have hcacheM : L3CacheEqExcept (fun h n => h = k + 1 ∧ n = baseIdx) u3 u4 :=
                      L3CacheEqExcept.of_memEqOutside hmemM (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> left <;> omega)
                    have hcacheA : L3CacheEqExcept (fun h n => h = k + 1 ∧ n = baseIdx) u4 u5 :=
                      L3CacheEqExcept.of_highMem_nil hhighA0
                    have hcacheC : L3CacheEqExcept (fun h n => h = k + 1 ∧ n = baseIdx) u5 t :=
                      L3CacheEqExcept.of_single_slot hk hbi ⟨rfl, rfl⟩ hmemC
                    have hcache_3_t : L3CacheEqExcept (fun h n => h = k + 1 ∧ n = baseIdx) u3 t :=
                      (hcacheM.trans hcacheA (fun _ _ h => h) (fun _ _ h => h)).trans hcacheC (fun _ _ h => h) (fun _ _ h => h)
                    have hsubL_t : SubtreeCacheAt t k (2 * baseIdx) l :=
                      SubtreeCacheAt.of_eqExcept (by omega) hbi_l hsubL_3 hcache_3_t (fun h _ h1 h2 => by have := h1.1; omega)
                    have hsubR_t : SubtreeCacheAt t k (2 * baseIdx + 1) r :=
                      SubtreeCacheAt.of_eqExcept (by omega) hbi_r hsubR hcache_3_t (fun h _ h1 h2 => by have := h1.1; omega)
                    have hstkM : StackSavedPreserved sp u3 u4 :=
                      StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemM) hsp_al hsp_lo' hsp_hi
                        (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> left <;> omega)
                    have hstkA : StackSavedPreserved sp u4 u5 :=
                      StackSavedPreserved.of_highMem hhighA0 hsp_al hsp_lo' hsp_hi (fun _ h => nomatch h)
                    have hstkC : StackSavedPreserved sp u5 t :=
                      StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemC) hsp_al hsp_lo' hsp_hi
                        (fun r hr => by
                          simp at hr; rw [hr]
                          have h2le : 2 ^ (8 - k) ≤ 512 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 8 - k ≤ 9 by omega)
                          have hbi' : baseIdx < 2 ^ (8 - k) := by simpa [show 9 - (k + 1) = 8 - k by omega] using hbi
                          left; omega)
                    have htsM : TStackPreservedFrom (k + 1) u3 u4 :=
                      TStackPreservedFrom.of_memEqOutside hmemM (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> left <;> omega)
                    have htsA : TStackPreservedFrom (k + 1) u4 u5 := htsA0.mono (by omega)
                    have htsC : TStackPreservedFrom (k + 1) u5 t :=
                      TStackPreservedFrom.of_memEqOutside hmemC (fun r hr => by simp at hr; rw [hr]; right; omega)
                    have hhout_t : HoutAt t ans :=
                      houtAt_of_memEqOutside (HoutAt.of_highMem_nil hu4_hout hhighA0) hmemC (fun r hr => by simp at hr; rw [hr]; right; omega)
                    have hleaf_eq : ((2 * baseIdx + 1) + 1) * 2 ^ k - 1 = (baseIdx + 1) * 2 ^ (k + 1) - 1 := by
                      rw [pow_succ]; ring_nf
                    refine (SimRun.of_steps_val (MerkleTree.node ans l r) (Steps.of_eq (hstA.trans hstC) rfl rfl)).conseq (m₂ := 29) (by omega) ?_
                    rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                    exact ⟨rfl, ht_pc,
                        by rw [hregs_4_t .x22 (by decide), hregsM .x22 (by decide), hu3_22, hleaf_eq],
                        by rw [hregs_4_t .x24 (by decide), hu4_24],
                        by rw [hregs_4_t .x25 (by decide), hu4_25],
                        by rw [hregs_4_t .x14 (by decide), hu4_14],
                        by rw [hregs_4_t .x15 (by decide), hu4_15],
                        by rw [hregs_4_t .x16 (by decide), hu4_16],
                        hhout_t, ⟨hslot, hsubL_t, hsubR_t⟩,
                        hregs_s_3.trans hregs_3_t (fun _ h => h) (fun _ h => h),
                        ((hhigh_s_3.trans hhighM).trans hhighA).trans hhighC,
                        hcache_s_3.trans hcache_3_t (fun _ _ h => h) (fun h n ⟨hh, hn⟩ => ⟨by omega, by subst hh; subst hn; simp⟩),
                        ((((hstkL.trans hstkPush).trans hstkR).trans hstkM).trans hstkA).trans hstkC,
                        ((((htsL.mono (by omega)).trans htsPush).trans (htsR.mono (by omega))).trans htsM).trans (htsA.trans htsC),
                        by simp; omega, by simp; omega⟩)).conseq
                  (m₂ := 94) (by omega) (by
                    rintro t tr c ⟨_, ans, c3, c4, ⟨_, _, _, _, _, _, _, _, _, hst3, hcy3⟩, _,
                      ⟨rfl, ht_pc, ht_22, ht_24, ht_25, ht_14, ht_15, ht_16, ht_hout, hsub, hregs, hhigh, hcache, hstk, hts, hst4, hcy4⟩, _, rfl⟩ _
                    exact ⟨⟨ans, rfl⟩, ht_pc, ht_22, ht_24, ht_25, ht_14, ht_15, ht_16, ht_hout, hsub,
                      hregs, hhigh, hcache, hstk, hts,
                      by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩)))).conseq
            (m₂ := 13 + subtreeMaxSteps k + 94) (by omega) (by
              rintro t tr c ⟨cR, ⟨_, r, c2, c3, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hstR, hcyR⟩, _,
                ⟨⟨ans, rfl⟩, ht_pc, ht_22, ht_24, ht_25, ht_14, ht_15, ht_16, ht_hout, hsub, hregs, hhigh, hcache, hstk, hts, hstM, hcyM⟩, _, rfl⟩, _, rfl⟩ _
              exact ⟨⟨r, ans, rfl⟩, ht_pc, ht_22, ht_24, ht_25, ht_14, ht_15, ht_16, ht_hout, hsub,
                hregs, hhigh, hcache, hstk, hts,
                by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩))).conseq
        (m₂ := subtreeMaxSteps (k + 1)) (by show subtreeMaxSteps k + (13 + subtreeMaxSteps k + 94) ≤ 2 * subtreeMaxSteps k + 120; omega) ?_
      rintro t tr c ⟨_, l, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
        ⟨_, ht_pc, ht_22, ht_24, ht_25, ht_14, ht_15, ht_16, ht_hout, hsub, hregs, hhigh, hcache, hstk, hts, hst2, hcy2⟩, _, rfl⟩ _
      exact ⟨ht_pc, ht_22, ht_24, ht_25, ht_14, ht_15, ht_16, ht_hout, hsub,
        hregs, hhigh, hcache, hstk, hts,
        by simp only [ExecCost.add, subtreeMaxSteps]; omega,
        by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩

/-- Post-order subtree induction for `signImage`'s `ht_build_tree` (`cs = 13`, `layer = 3`, `tree = 0`,
    `height = 9`, `targetLeaf = none`): lockstep-simulates `buildTreeCacheM skSeed 3 0 k baseIdx` and
    populates `SubtreeCacheAt t k baseIdx tr`, preserving all `L3_CACHE` slots outside `L3CacheInSub k baseIdx`.
    (Tail7: the instance of `hbtL3CacheSubtreeGen_spec` at `htBuildTreeLayout_sign`.) -/
theorem hbtL3CacheSubtree_spec
    (skSeed : BitVec 128) (ab : Nat) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x88000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES) :
    ∀ (k baseIdx : Nat) (s : MachineState),
      k ≤ 9 → baseIdx < 2 ^ (9 - k) →
      s.pc = AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 10) →
      s.getReg .x2 = sp - 48#64 →
      s.getReg .x8 = BitVec.ofNat 64 ab →
      s.getReg .x9 = 3#64 →
      s.getReg .x18 = 0#64 →
      s.getReg .x19 = 9#64 →
      s.getReg .x20 = targetLeafWord none →
      s.getReg .x22 = BitVec.ofNat 64 (baseIdx * 2 ^ k) →
      s.getReg .x23 = 512#64 →
      s.getReg .x26 = BitVec.ofNat 64 (htL 3) →
      s.getReg .x27 = BitVec.ofNat 64 (htW 3 - 1) →
      s.getReg .x17 = 1#64 →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      s.getMem (htNAddr 3) = BitVec.ofNat 64 (htN 3) →
      SimRun signImage s (buildTreeCacheM skSeed 3 0 k baseIdx) (subtreeMaxSteps k)
        (fun t tr cost =>
          t.pc = AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * (159 + 13)) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ k - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 k ∧
          t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf tr.root) ∧
          t.getReg .x15 = nodeLo1 (merkleNodeOf tr.root) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf tr.root)) ∧
          HoutAt t tr.root ∧
          SubtreeCacheAt t k baseIdx tr ∧
          RegsPreserved hbtBodyClob s t ∧
          HighMemEqOutside (htBuildL3CacheMem sp) s t ∧
          L3CacheEqExcept (L3CacheInSub k baseIdx) s t ∧
          StackSavedPreserved sp s t ∧
          TStackPreservedFrom k s t ∧
          cost.steps ≤ subtreeMaxSteps k ∧ cost.cycles ≤ subtreeMaxCycles k) :=
  hbtL3CacheSubtreeGen_spec htBuildTreeLayout_sign skSeed ab sp hsp_al hsp_lo hsp_hi

/-! ### 4. Top-level `htBuildL3CacheGen_spec` and its `signImage` instance `htBuildL3Cache_spec` -/

/-- Complete specification of an upfront call to `ht_build_tree` for Layer 3
    (`layer = 3, tree = 0, height = 9, targetLeaf = none`) at the entry `base` of any image carrying the
    cache-mode layout `lay` (Tail7: generic in the image): lockstep-simulates `buildL3CacheM skSeed`
    and populates `L3CacheAt t l3Cache` (`0x80000..0x88000`). -/
theorem htBuildL3CacheGen_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase 13)
    (skSeed : BitVec 128) (ab : Nat) (s : MachineState)
    (hpc : s.pc = base)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x88000 ≤ (s.getReg .x2).toNat - 48)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs1 : s.getReg .x9 = 3#64)
    (hs2 : s.getReg .x18 = 0#64)
    (hs3 : s.getReg .x19 = 9#64)
    (hs4 : s.getReg .x20 = targetLeafWord none)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL 3))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW 3 - 1))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hN : s.getMem (htNAddr 3) = BitVec.ofNat 64 (htN 3)) :
    SimRun image s (buildL3CacheM skSeed) (htBuildTreeMaxSteps 9)
      (fun t tr cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf tr.root) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf tr.root) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf tr.root)) ∧
        HoutAt t tr.root ∧
        L3CacheAt t tr ∧
        RegsPreserved htBuildTreeClob s t ∧
        HighMemEqOutside (htBuildL3CacheMem (s.getReg .x2)) s t ∧
        cost.steps ≤ htBuildTreeMaxSteps 9 ∧ cost.cycles ≤ htBuildTreeMaxCycles 9) := by
  set sp := s.getReg .x2 with hsp_def
  have hsp_lo' : 0x6000 ≤ sp.toNat - 48 := by omega
  obtain ⟨s1, hstPro, hpc1, hregsPro, hmemPro, hs1_stk, hs1_2, hs1_22, hs1_23, hs1_17⟩ :=
    hbtPrologue_spec lay 9 (by decide) (by decide) s hpc hsp_al hsp_lo' hsp_hi hs3
  have hhighPro : HighMemEqOutside (htBuildL3CacheMem sp) s s1 :=
    (HighMemEqOutside.of_memEqOutside hmemPro).mono (fun r hr => by
      simp at hr; rw [hr]; exact ⟨(sp.toNat - 48, sp.toNat), by simp [htBuildL3CacheMem, htBuildTreeMem], le_rfl, le_rfl⟩)
  have hlow1 : ∀ a : Word, a.toNat < 0x1000 → s1.getMem a = s.getMem a := fun a ha =>
    hmemPro a (fun r hr => by simp at hr; rw [hr, ← hsp_def]; left; omega)
  have hN1 : s1.getMem (htNAddr 3) = BitVec.ofNat 64 (htN 3) := by
    rw [← hN]; apply hmemPro; intro r hr; simp at hr; rw [hr, ← hsp_def]
    have : (htNAddr 3).toNat = 0x2c50 + 128 * 3 := htNAddr_toNat 3 (by decide); left; omega
  have hsub := hbtL3CacheSubtreeGen_spec lay skSeed ab sp hsp_al hsp_lo hsp_hi 9 0 s1 le_rfl (by decide)
    hpc1 hs1_2 (by rw [hregsPro .x8 (by decide), hs0]) (by rw [hregsPro .x9 (by decide), hs1])
    (by rw [hregsPro .x18 (by decide), hs2]) (by rw [hregsPro .x19 (by decide), hs3])
    (by rw [hregsPro .x20 (by decide), hs4]) (by simpa using hs1_22) (by simpa using hs1_23)
    (by rw [hregsPro .x26 (by decide), hs10]) (by rw [hregsPro .x27 (by decide), hs11]) hs1_17
    (by rw [hlow1 16#64 (by decide), hsk0]) (by rw [hlow1 24#64 (by decide), hsk1]) hN1
  have hsubNA0 := lay.seg6a_sub 0 1 (by decide)
  unfold buildL3CacheM
  rw [show htHeight 3 = 9 from rfl, ← bind_pure (buildTreeCacheM skSeed 3 0 9 0)]
  refine (SimRun.steps_then hstPro (SimRun.bind (ideal₂ := fun tr => pure tr) (m₂ := 8)
    (P₂ := fun _ tr _ t tr' c =>
      tr' = tr ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x2 = sp ∧
      t.getReg .x14 = nodeLo0 (merkleNodeOf tr.root) ∧
      t.getReg .x15 = nodeLo1 (merkleNodeOf tr.root) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf tr.root)) ∧
      HoutAt t tr.root ∧
      L3CacheAt t tr ∧
      RegsPreserved htBuildTreeClob s t ∧
      HighMemEqOutside (htBuildL3CacheMem sp) s t ∧
      c.steps = 8 ∧ c.cycles = 8)
    hsub (fun s2 tr cSub ⟨hs2_pc, _, hs2_24, _, hs2_14, hs2_15, hs2_16, hs2_hout, hcacheS, hregsS, hhighS, _, hstkS, _, _, _⟩ _ => by
      have hstNA0 := symRun_reloc hbtSymNoAuth0 hbtIndepNoAuth0 hsubNA0 s2 (by simpa using hs2_pc) trivial
      set s3 := hbtSymNoAuth0.res.st.toState s2
        (hbtSymNoAuth0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (159 + 13 + 0)) - 0x1000#64))
      have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * (233 + 13)) := by
        simp only [s3, SymState.toState_pc, hbtSymNoAuth0.res, E.eval, CmpOp.eval, hs2_24,
          hregsS .x19 (by decide), hregsPro .x19 (by decide), hs3, beq_self_eq_true, ↓reduceIte]
        simpa [show 159 + 13 + 0 + 74 = 233 + 13 by omega] using bv_reloc_idx base (159 + 13 + 0) 74
      have hregsNA0 : RegsPreserved [] s2 s3 := SymState.regsPreserved hbtPresNoAuth0 s2 _
      have hmemNA0 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hbtMemNilNoAuth0 s2 _
      obtain ⟨t, hstEpi, ht_pc, ht_1, ht_2, ht_22, ht_23, ht_24, ht_25, hregsEpi, hmemEpi⟩ :=
        hbtEpilogue_spec lay sp hsp_al hsp_lo' hsp_hi s3 hpc3
          (by rw [hregsNA0 .x2 (by decide), hregsS .x2 (by decide), hs1_2])
      have hmem_2_t : ∀ a, t.getMem a = s2.getMem a := fun a => (hmemEpi a).trans (hmemNA0 a)
      have hregs_2_t : RegsPreserved [.x1, .x2, .x22, .x23, .x24, .x25] s2 t :=
        hregsNA0.trans hregsEpi (by decide) (fun _ h => h)
      have hstk0 : s2.getMem (sp - 48#64) = s1.getMem (sp - 48#64) := by
        simpa [BitVec.add_zero] using hstkS 0#64 (by decide)
      refine (SimRun.of_steps_val tr (Steps.of_eq (hstNA0.trans hstEpi) rfl rfl)).conseq (m₂ := 8) le_rfl ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      refine ⟨rfl,
          by rw [ht_pc, hmemNA0, hstk0, hs1_stk.1],
          ht_2,
          by rw [hregs_2_t .x14 (by decide), hs2_14],
          by rw [hregs_2_t .x15 (by decide), hs2_15],
          by rw [hregs_2_t .x16 (by decide), hs2_16],
          hs2_hout.of_eq hmem_2_t,
          L3CacheAt.of_memEqOutside hcacheS (ranges := []) (fun a _ => hmem_2_t a) (fun _ h => nomatch h),
          ?_,
          hhighPro.trans (hhighS.trans (HighMemEqOutside.of_eq hmem_2_t)),
          rfl, rfl⟩
      intro r hr
      by_cases hr1 : r = .x1
      · subst hr1; rw [ht_1, hmemNA0, hstk0, hs1_stk.1]
      · by_cases hr2 : r = .x2
        · subst hr2; exact ht_2
        · by_cases hr22 : r = .x22
          · subst hr22; rw [ht_22, hmemNA0, hstkS 8#64 (by decide), hs1_stk.2.1]
          · by_cases hr23 : r = .x23
            · subst hr23; rw [ht_23, hmemNA0, hstkS 16#64 (by decide), hs1_stk.2.2.1]
            · by_cases hr24 : r = .x24
              · subst hr24; rw [ht_24, hmemNA0, hstkS 24#64 (by decide), hs1_stk.2.2.2.1]
              · by_cases hr25 : r = .x25
                · subst hr25; rw [ht_25, hmemNA0, hstkS 32#64 (by decide), hs1_stk.2.2.2.2]
                · have hr_epi : r ∉ ([.x1, .x2, .x22, .x23, .x24, .x25] : List Reg) := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                    exact ⟨hr1, hr2, hr22, hr23, hr24, hr25⟩
                  have hr_body : r ∉ hbtBodyClob := fun h => hr (by
                    cases r <;> simp_all [hbtBodyClob, htBuildTreeClob])
                  have hr_pro : r ∉ ([.x2, .x17, .x22, .x23] : List Reg) := fun h => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with rfl | rfl | rfl | rfl
                    · exact hr2 rfl
                    · exact hr (by decide)
                    · exact hr22 rfl
                    · exact hr23 rfl
                  rw [hregs_2_t r hr_epi, hregsS r hr_body, hregsPro r hr_pro]))).conseq
    (m₂ := htBuildTreeMaxSteps 9) (by unfold htBuildTreeMaxSteps; omega) (by
      rintro t tr c ⟨c1, ⟨_, tr0, cSub, cEpi, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hstS, hcyS⟩, _,
        ⟨rfl, ht_pc, ht_2, ht_14, ht_15, ht_16, ht_hout, hcache, hregs, hhigh, hstE, hcyE⟩, _, rfl⟩, _, rfl⟩ _
      exact ⟨ht_pc, ht_2, ht_14, ht_15, ht_16, ht_hout, hcache, hregs, hhigh,
        by simp only [ExecCost.add, htBuildTreeMaxSteps]; omega,
        by simp only [ExecCost.add, htBuildTreeMaxCycles]; omega⟩)

/-- Complete specification of `signImage`'s upfront call to `ht_build_tree` for Layer 3
    (`layer = 3, tree = 0, height = 9, targetLeaf = none`): lockstep-simulates `buildL3CacheM skSeed`
    and populates `L3CacheAt t l3Cache` (`0x80000..0x88000`).
    (Tail7: the instance of `htBuildL3CacheGen_spec` at `htBuildTreeLayout_sign`.) -/
theorem htBuildL3Cache_spec (skSeed : BitVec 128) (ab : Nat) (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_ht_build_tree)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x88000 ≤ (s.getReg .x2).toNat - 48)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs1 : s.getReg .x9 = 3#64)
    (hs2 : s.getReg .x18 = 0#64)
    (hs3 : s.getReg .x19 = 9#64)
    (hs4 : s.getReg .x20 = targetLeafWord none)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL 3))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW 3 - 1))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hN : s.getMem (htNAddr 3) = BitVec.ofNat 64 (htN 3)) :
    SimRun signImage s (buildL3CacheM skSeed) (htBuildTreeMaxSteps 9)
      (fun t tr cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf tr.root) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf tr.root) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf tr.root)) ∧
        HoutAt t tr.root ∧
        L3CacheAt t tr ∧
        RegsPreserved htBuildTreeClob s t ∧
        HighMemEqOutside (htBuildL3CacheMem (s.getReg .x2)) s t ∧
        cost.steps ≤ htBuildTreeMaxSteps 9 ∧ cost.cycles ≤ htBuildTreeMaxCycles 9) :=
  htBuildL3CacheGen_spec htBuildTreeLayout_sign skSeed ab s hpc hsp_al hsp_lo hsp_hi
    hs0 hs1 hs2 hs3 hs4 hs10 hs11 hsk0 hsk1 hN

end ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache
