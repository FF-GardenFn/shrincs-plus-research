import ShrincsGolfCandidate.Tail7.Machine.SearchStmt
import ShrincsGolfCandidate.Tail7.SchemeLemmas

/-!
# Tail7 `match_search`: pure lemmas (package M-search)

* `merkleNodeOf` values are below `2^128` (`ms_nodeHiBit_merkleNodeOf`), so every frame's `hiMask` is `0`;
* `ms_hashInput_wireH`: a one-block frame in memory is the query `wireH L t i h l r`;
* `msTest_eq_zero_iff`: the machine's test word (bits `24..31` of `y.w1 xor xL.lo1`) is zero iff
  `f7 (merkleNodeOf y) = f7 xL`;
* `ms_ult_iff`: the loop bound `bltu`;
* the L3-cache slot accessors and the cache-update lemma `ms_l3CacheAt_setSpine`.
-/

namespace ShrincsGolfCandidate.Tail7.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache
open ShrincsGolfCandidate.Tail7

/-! ### High bits and `hiMask` -/

theorem ms_merkleNodeOf_toNat_lt (a : BitVec 256) : (merkleNodeOf a).toNat < 2 ^ 128 := by
  rw [merkleNodeOf_toNat]
  have h1 := (a.extractLsb' 0 120).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 130 < 130 := Nat.mod_lt _ (by decide)
  omega

theorem ms_nodeHiBit_merkleNodeOf (a : BitVec 256) : nodeHiBit (merkleNodeOf a) = 0 := by
  rw [nodeHiBit_eq_div]
  exact Nat.div_eq_of_lt (ms_merkleNodeOf_toNat_lt a)

theorem ms_hiMaskOf_pair_zero {l r : Node} (hl : nodeHiBit l = 0) (hr : nodeHiBit r = 0) :
    hiMaskOf [l, r] = 0 := by
  simp [hiMaskOf, hl, hr]

/-! ### A one-block `wireH` frame in memory -/

theorem ms_hashInput_wireH {u : MachineState} {src : Word} (L t i h : Nat) (l r : Node)
    (h10 : u.getReg .x10 = src) (h11 : u.getReg .x11 = 64#64)
    (hal : src.toNat % 8 = 0) (hbd : src.toNat + 64 < 2 ^ 64)
    (w0 : u.getMem src = packHdr0 TAG_CIRCUIT KIND_H_HT L i h 0 (hiMaskOf [l, r]))
    (w1 : u.getMem (src + 8#64) = BitVec.ofNat 64 t)
    (w2 : u.getMem (src + 16#64) = nodeLo0 l) (w3 : u.getMem (src + 24#64) = nodeLo1 l)
    (w4 : u.getMem (src + 32#64) = nodeLo0 r) (w5 : u.getMem (src + 40#64) = nodeLo1 r)
    (w6 : u.getMem (src + 48#64) = 0#64) (w7 : u.getMem (src + 56#64) = 0#64) :
    hashInput u = wireH L t i h l r := by
  rw [hashInput_eq_mkQuery u src 1 le_rfl h10 (by rw [h11]) hal (by omega)]
  unfold wireH wireCircuit
  apply mkQuery_congr
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using w0
  · simpa using w1
  · simpa [nodesPayloadWord] using w2
  · simpa [nodesPayloadWord] using w3
  · simpa [nodesPayloadWord] using w4
  · simpa [nodesPayloadWord] using w5
  · simpa [nodesPayloadWord] using w6
  · simpa [nodesPayloadWord] using w7

/-! ### The `f7` test -/

/-- The `f7` test word of `match_search` (words `70..72`): bits `24..31` of `y.w1 xor xL.lo1`. -/
def msTestWord (w1 xl1 : Word) : Word := ((w1 ^^^ xl1) >>> 24) &&& 255#64

theorem msTestBit_255 (j : Nat) : Nat.testBit 255 j = decide (j < 8) := by
  have h : (255 : Nat) = 2 ^ 8 - 1 := by norm_num
  rw [h, Nat.testBit_two_pow_sub_one]

theorem msTest_getLsbD (y : BitVec 256) (xL : Node) (i : Nat) :
    (((y.extractLsb' 64 64 ^^^ xL.extractLsb' 64 64) >>> 24) &&& 255#64).getLsbD i =
      (decide (i < 8) && (y.getLsbD (88 + i) ^^ xL.getLsbD (88 + i))) := by
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, msTestBit_255]
  by_cases hi : i < 8
  · have h1 : 24 + i < 64 := by omega
    have h2 : 64 + (24 + i) = 88 + i := by omega
    have h3 : i < 64 := by omega
    simp [hi, h1, h2, h3]
  · simp [hi]

theorem msTest_eq_zero_iff (y : BitVec 256) (xL : Node) :
    msTestWord (y.extractLsb' 64 64) (nodeLo1 xL) = 0#64 ↔ f7 (merkleNodeOf y) = f7 xL := by
  rw [f7_merkleNodeOf]
  unfold msTestWord f7 nodeLo1
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb := msTest_getLsbD y xL i
    rw [h, BitVec.getLsbD_zero] at hb
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and] at hb ⊢
    revert hb
    cases y.getLsbD (88 + i) <;> cases xL.getLsbD (88 + i) <;> simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [msTest_getLsbD, BitVec.getLsbD_zero]
    by_cases h7 : i < 8
    · have hb := congrArg (fun v : BitVec 8 => v.getLsbD i) h
      simp only [BitVec.getLsbD_extractLsb', h7, decide_true, Bool.true_and] at hb
      simp [h7, hb]
    · simp [h7]

/-! ### The loop bound -/

theorem ms_ult_iff (c : Nat) (hc : c < 28672) :
    BitVec.ult (BitVec.ofNat 64 c + 1#64) 28672#64 = true ↔ c + 1 < 28672 := by
  have he : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := bv_ofNat_add c 1
  rw [he, BitVec.ult, bv_ofNat_toNat_of_lt (by omega)]
  simp

/-! ### Cache slots -/

/-- Read the two low dwords of a slot. -/
theorem ms_slot_read {s : MachineState} {hh idx : Nat} {nd : Node} (A A8 : Word)
    (hA : ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - hh) + idx)) = A) (hA8 : A + 8#64 = A8)
    (h : L3CacheSlot s hh idx nd) : s.getMem A = nodeLo0 nd ∧ s.getMem A8 = nodeLo1 nd := by
  simp only [L3CacheSlot] at h
  rw [hA, hA8] at h
  exact ⟨h.1, h.2.1⟩

/-- A slot whose two low dwords were rewritten with a node whose high bit (like the old one's) is `0`. -/
theorem ms_slot_written {s t : MachineState} {hh idx : Nat} {old nd : Node} (A : Word)
    (hA : ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - hh) + idx)) = A)
    (hold : L3CacheSlot s hh idx old) (hold0 : nodeHiBit old = 0) (hnd0 : nodeHiBit nd = 0)
    (h0 : t.getMem A = nodeLo0 nd) (h8 : t.getMem (A + 8#64) = nodeLo1 nd)
    (h16 : t.getMem (A + 16#64) = s.getMem (A + 16#64)) : L3CacheSlot t hh idx nd := by
  simp only [L3CacheSlot] at hold ⊢
  rw [hA] at hold ⊢
  refine ⟨h0, h8, ?_⟩
  rw [h16, hold.2.2, hold0, hnd0]

/-- The three slots `match_search` writes. -/
def msP (h idx : Nat) : Prop := (h = 8 ∧ idx = 1) ∨ (h = 7 ∧ idx = 3) ∨ (h = 6 ∧ idx = 7)

theorem ms_l3SlotAddrNat_8_1 : l3SlotAddrNat 8 1 = 0x80060 := by decide
theorem ms_l3SlotAddrNat_7_3 : l3SlotAddrNat 7 3 = 0x800e0 := by decide
theorem ms_l3SlotAddrNat_6_7 : l3SlotAddrNat 6 7 = 0x801e0 := by decide

theorem msEqExcept {s t : MachineState} (hm : MemEqOutside matchSearchMem s t) :
    L3CacheEqExcept msP s t := by
  intro h idx hh hidx hnp off hoff
  have hoff16 : off ≤ 16 := by simp at hoff; rcases hoff with rfl | rfl | rfl <;> omega
  apply hm
  intro r hr
  rw [l3SlotAddr_toNat hh hidx hoff16]
  have hin := l3SlotAddr_in_cache hh hidx hoff16
  unfold msP at hnp
  simp only [matchSearchMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · right; show 0x10c0 ≤ _; omega
  · right; show 0x1220 ≤ _; omega
  · have hd := l3Slot_disjoint_range hh hidx (show 8 ≤ 9 by decide) (show 1 < 2 ^ (9 - 8) by decide)
      (by omega) hoff16
    rw [ms_l3SlotAddrNat_8_1] at hd
    show _ < 0x80060 ∨ 0x80070 ≤ _
    omega
  · have hd := l3Slot_disjoint_range hh hidx (show 7 ≤ 9 by decide) (show 3 < 2 ^ (9 - 7) by decide)
      (by omega) hoff16
    rw [ms_l3SlotAddrNat_7_3] at hd
    show _ < 0x800e0 ∨ 0x800f0 ≤ _
    omega
  · have hd := l3Slot_disjoint_range hh hidx (show 6 ≤ 9 by decide) (show 7 < 2 ^ (9 - 6) by decide)
      (by omega) hoff16
    rw [ms_l3SlotAddrNat_6_7] at hd
    show _ < 0x801e0 ∨ 0x801f0 ≤ _
    omega

/-- The cache-update lemma: from the cache of `tr` and the six written dwords, the cache of the tree whose
    spine values are `a`, `b`, `y` (the shape of `setSpine a b y tr`). -/
theorem ms_l3CacheAt_setSpine {s t : MachineState} {v yv bv av : BitVec 256} {L R0 R10 K0 K1 : MerkleTree}
    (hc : L3CacheAt s (.node v L (.node yv R0 (.node bv R10 (.node av K0 K1)))))
    (hm : MemEqOutside matchSearchMem s t) (a b y : BitVec 256)
    (ha0 : t.getMem 0x801e0#64 = nodeLo0 (merkleNodeOf a))
    (ha1 : t.getMem 0x801e8#64 = nodeLo1 (merkleNodeOf a))
    (hb0 : t.getMem 0x800e0#64 = nodeLo0 (merkleNodeOf b))
    (hb1 : t.getMem 0x800e8#64 = nodeLo1 (merkleNodeOf b))
    (hy0 : t.getMem 0x80060#64 = nodeLo0 (merkleNodeOf y))
    (hy1 : t.getMem 0x80068#64 = nodeLo1 (merkleNodeOf y)) :
    L3CacheAt t (.node v L (.node y R0 (.node b R10 (.node a K0 K1)))) := by
  obtain ⟨h90, hL, hR⟩ := hc
  obtain ⟨h81, hR0, hR1⟩ := hR
  obtain ⟨h73, hR10, hR11⟩ := hR1
  obtain ⟨h67, hK0, hK1⟩ := hR11
  have heq := msEqExcept hm
  have hout : ∀ A : Word, (A.toNat < 0x1000 ∨ 0x10c0 ≤ A.toNat) → (A.toNat < 0x1200 ∨ 0x1220 ≤ A.toNat) →
      (A.toNat < 0x80060 ∨ 0x80070 ≤ A.toNat) → (A.toNat < 0x800e0 ∨ 0x800f0 ≤ A.toNat) →
      (A.toNat < 0x801e0 ∨ 0x801f0 ≤ A.toNat) → t.getMem A = s.getMem A := by
    intro A h1 h2 h3 h4 h5
    apply hm
    intro r hr
    simp only [matchSearchMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨h90.of_memEq (heq 9 0 (by decide) (by decide) (by unfold msP; omega)),
    SubtreeCacheAt.of_eqExcept (by decide) (by decide) hL heq ?_, ?_, ?_⟩
  · intro h idx ⟨hh, hd⟩ hp
    unfold msP at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hh hd <;> decide
  · exact ms_slot_written (old := merkleNodeOf yv) 0x80060#64 (by decide) h81 (ms_nodeHiBit_merkleNodeOf yv)
      (ms_nodeHiBit_merkleNodeOf y) hy0 (by simpa using hy1)
      (hout _ (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨SubtreeCacheAt.of_eqExcept (by decide) (by decide) hR0 heq ?_, ?_, ?_⟩
  · intro h idx ⟨hh, hd⟩ hp
    unfold msP at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hh hd <;> decide
  · exact ms_slot_written (old := merkleNodeOf bv) 0x800e0#64 (by decide) h73 (ms_nodeHiBit_merkleNodeOf bv)
      (ms_nodeHiBit_merkleNodeOf b) hb0 (by simpa using hb1)
      (hout _ (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨SubtreeCacheAt.of_eqExcept (by decide) (by decide) hR10 heq ?_, ?_, ?_⟩
  · intro h idx ⟨hh, hd⟩ hp
    unfold msP at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hh hd <;> decide
  · exact ms_slot_written (old := merkleNodeOf av) 0x801e0#64 (by decide) h67 (ms_nodeHiBit_merkleNodeOf av)
      (ms_nodeHiBit_merkleNodeOf a) ha0 (by simpa using ha1)
      (hout _ (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨SubtreeCacheAt.of_eqExcept (by decide) (by decide) hK0 heq ?_,
    SubtreeCacheAt.of_eqExcept (by decide) (by decide) hK1 heq ?_⟩
  · intro h idx ⟨hh, hd⟩ hp
    unfold msP at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hh hd <;> decide
  · intro h idx ⟨hh, hd⟩ hp
    unfold msP at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hh hd <;> decide

end ShrincsGolfCandidate.Tail7.Machine
