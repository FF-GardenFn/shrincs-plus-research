import ShrincsGolfCandidate.M167_2832.Machine.L3HeapProof
import ShrincsGolfCandidate.M167_2832.Machine.SVSignCode

/-! The two-join top search. The generic spec stops before either image-specific exit jump.
    Its continuation receives exactly the witness whose three labels were committed. -/
namespace ShrincsGolfCandidate.M167_2832.Machine.SVTopSearch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. Common code words and symbolic blocks -/

open ShrincsGolfCandidate.M167_2832.Machine.SVSignCode

def CODE_srchPre := (topCode.drop 1).take 5
def CODE_srchRight := (topCode.drop 7).take 3
def CODE_srchInit := (topCode.drop 12).take 2
def CODE_trialA := (topCode.drop 14).take 7
def CODE_trialB := (topCode.drop 23).take 7
def CODE_trialNext := (topCode.drop 34).take 3
def CODE_commit := (topCode.drop 38).take 6
def CODE_mod161 := (topCode.drop 45).take 8
private def modBody := CODE_mod161.take 7
shrincs_block srchPreSym := symRun {} CODE_srchPre 0x1000#64 8
shrincs_block srchRightSym := symRun {} CODE_srchRight 0x1000#64 6
shrincs_block modSym := symRun {} modBody 0x1000#64 9
shrincs_block srchInitSym  := symRun {} CODE_srchInit  0x1000#64 5
shrincs_block trialASym    := symRun {} CODE_trialA    0x1000#64 10
shrincs_block trialBSym    := symRun {} CODE_trialB    0x1000#64 10
shrincs_block trialNextSym := symRun {} CODE_trialNext 0x1000#64 6
shrincs_block commitSym    := symRun {} CODE_commit    0x1000#64 9

private theorem indepPre   : allPcIndep CODE_srchPre   = true := rfl
private theorem indepInit  : allPcIndep CODE_srchInit  = true := rfl
private theorem indepA     : allPcIndep CODE_trialA    = true := rfl
private theorem indepB     : allPcIndep CODE_trialB    = true := rfl
private theorem indepNext  : allPcIndep CODE_trialNext = true := rfl
private theorem indepCommit : allPcIndep CODE_commit   = true := rfl

private theorem presInit : regFilePreserved [.x29, .x30] srchInitSym.res.st.regs = true := rfl
private theorem presA    : regFilePreserved [.x10, .x11, .x12, .x13, .x15, .x16] trialASym.res.st.regs = true := rfl
private theorem presB    : regFilePreserved [.x10, .x11, .x12, .x13, .x15, .x16] trialBSym.res.st.regs = true := rfl
private theorem presNext : regFilePreserved [.x5, .x29] trialNextSym.res.st.regs = true := rfl
private theorem presCommit : regFilePreserved [.x30] commitSym.res.st.regs = true := rfl

private theorem memPre  : srchPreSym.res.st.mem = [] := rfl
private theorem memInit : srchInitSym.res.st.mem = [] := rfl
private theorem memA    : trialASym.res.st.mem = [] := rfl
private theorem memB    : trialBSym.res.st.mem = [] := rfl
private theorem memNext : trialNextSym.res.st.mem = [] := rfl

private theorem presPre : regFilePreserved [.x10,.x11,.x14,.x17,.x28] srchPreSym.res.st.regs = true := rfl
private theorem presRight : regFilePreserved [.x10,.x11,.x31] srchRightSym.res.st.regs = true := rfl
private theorem memRight : srchRightSym.res.st.mem = [] := rfl

private theorem srchRight_pc (s : MachineState) :
    srchRightSym.res.pc.eval s = 0x1000#64 + 12#64 := by
  change (0x100c#64 : Word) = 0x1000#64 + 12#64
  decide

/-! ### 2. Pure helpers -/

theorem CodeAt.congr' {image : Image} {pc pc' : Word} {code code' : List (BitVec 32)}
    (h : CodeAt image pc code) (hpc : pc = pc') (hcode : code = code') : CodeAt image pc' code' :=
  hpc ▸ hcode ▸ h

theorem ExecCost.add_mk (a b c d a' b' c' d' : Nat) :
    (ExecCost.mk a b c d).add (ExecCost.mk a' b' c' d') = ExecCost.mk (a + a') (b + b') (c + c') (d + d') :=
  rfl

theorem ExecCost.mk_eq_mk {a b c d a' b' c' d' : Nat} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : ExecCost.mk a b c d = ExecCost.mk a' b' c' d' := by
  subst h1 h2 h3 h4; rfl

theorem oracle_cycles : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl

theorem node_lo0_xor (d : Node) (t : Nat) :
    nodeLo0 (d ^^^ BitVec.ofNat 129 t) = nodeLo0 d ^^^ BitVec.ofNat 64 t := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
  simp [hi, show i < 129 by omega]

theorem node_lo1_xor (d : Node) (t : Nat) (ht : t < 2 ^ 64) :
    nodeLo1 (d ^^^ BitVec.ofNat 129 t) = nodeLo1 d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt : t < 2 ^ (64 + i) := lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega))
  have htb : t.testBit (64 + i) = false := Nat.testBit_lt_two_pow hlt
  simp only [nodeLo1, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, htb]
  simp

theorem ofNat64_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
  · intro h; rw [h]

theorem srl15_lt (n : Nat) (hn : n < 32768) :
    BitVec.ofNat 64 n >>> ((15#64 : Word).toNat % 64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]
  show n / 32768 = 0
  omega

theorem srl15_lt' (n : Nat) (hn : n < 32768) : BitVec.ofNat 64 n >>> 15 = 0#64 := srl15_lt n hn

theorem srl15_top : BitVec.ofNat 64 32768 >>> ((15#64 : Word).toNat % 64) = 1#64 := by decide
theorem srl15_top' : BitVec.ofNat 64 32768 >>> 15 = 1#64 := by decide

theorem nodeAt_slot {s : MachineState} {hp : L3Heap} (h : L3HeapInMem s hp) (k j : Nat) (hk : k < 9)
    (hj : j < 2 ^ (9 - k)) (a : Word) (ha : ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j)) = a) :
    NodeAt s a ((hp.level k).getD j 0) :=
  ha ▸ (h.2 k hk).2 j hj

theorem nodeAt_hiBit_zero {s : MachineState} {a : Word} {nd : Node} (h : NodeAt s a nd) (hm : InMerkle nd) :
    s.getMem (a + 16#64) = 0#64 := by
  rw [h.2.2, merkle_hiBit_zero hm]

theorem slot_ne (k j : Nat) (hk : k < 9) (hj : j < 2 ^ (9 - k))
    (h67 : ¬(k = 6 ∧ j = 7)) (h73 : ¬(k = 7 ∧ j = 3)) (h81 : ¬(k = 8 ∧ j = 1)) :
    2 ^ (9 - k) + j ≠ 3 ∧ 2 ^ (9 - k) + j ≠ 7 ∧ 2 ^ (9 - k) + j ≠ 15 := by
  interval_cases k <;> simp only [Nat.reduceSub, Nat.reducePow] at hj ⊢ <;> omega

/-- Heap-preservation through a frame that touches only the hash buffer. -/
theorem l3HeapInMem_of_memEq {rs : List (Nat × Nat)} {s t : MachineState} {l3 : L3Heap}
    (h : L3HeapInMem s l3) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0x58000 ≤ r.1 ∨ r.2 ≤ 0x50000) : L3HeapInMem t l3 := by
  refine ⟨h.1, fun k hk => ⟨(h.2 k hk).1, fun j hj => ?_⟩⟩
  have hpow : 2 ^ (9 - k) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hpow512 : 2 ^ (9 - k) ≤ 512 := hpow
  have h0 : (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j))).toNat = 0x50000 + 32 * (2 ^ (9 - k) + j) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
  have h8 : (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j)) + 8#64).toNat = 0x50000 + 32 * (2 ^ (9 - k) + j) + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
  have h16 : (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j)) + 16#64).toNat = 0x50000 + 32 * (2 ^ (9 - k) + j) + 16 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
  exact ((h.2 k hk).2 j hj).of_memEqOutside hm
    (fun r hr => by rcases hdisj r hr with ha | hb; left; rw [h0]; omega; right; rw [h0]; omega)
    (fun r hr => by rcases hdisj r hr with ha | hb; left; rw [h8]; omega; right; rw [h8]; omega)
    (fun r hr => by rcases hdisj r hr with ha | hb; left; rw [h16]; omega; right; rw [h16]; omega)

def searchRange : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x50060, 0x50070), (0x500e0, 0x500f0), (0x501e0, 0x501e8)]

/-- The frozen heap is in memory once its three spine labels are, everything else unchanged. -/
theorem l3HeapInMem_freeze {s u : MachineState} {hp : L3Heap} (hmem : L3HeapInMem s hp) (w : PadSpine 3)
    (hframe : MemEqOutside searchRange s u)
    (h15 : NodeAt u 0x501e0#64 (w.path 0)) (h7 : NodeAt u 0x500e0#64 (w.path 1))
    (h3 : NodeAt u 0x50060#64 (w.path 2)) :
    L3HeapInMem u (hp.freeze w) := by
  refine ⟨by rw [L3Heap.freeze_levels_length]; exact hmem.1, fun k hk => ?_⟩
  obtain ⟨hlen, hnd⟩ := hmem.2 k hk
  refine ⟨by rw [L3Heap.freeze_level_length]; exact hlen, fun j hj => ?_⟩
  rw [L3Heap.freeze_getD_eq hp w k j (by rw [hlen]; exact hj)]
  by_cases h67 : k = 6 ∧ j = 7
  · obtain ⟨rfl, rfl⟩ := h67
    rw [if_pos (⟨rfl, rfl⟩ : (6 : Nat) = 6 ∧ (7 : Nat) = 7),
      show (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 6) + 7)) : Word) = 0x501e0#64 from by decide]
    exact h15
  by_cases h73 : k = 7 ∧ j = 3
  · obtain ⟨rfl, rfl⟩ := h73
    rw [if_neg (by decide : ¬((7 : Nat) = 6 ∧ (3 : Nat) = 7)),
      if_pos (⟨rfl, rfl⟩ : (7 : Nat) = 7 ∧ (3 : Nat) = 3),
      show (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 7) + 3)) : Word) = 0x500e0#64 from by decide]
    exact h7
  by_cases h81 : k = 8 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h81
    rw [if_neg (by decide : ¬((8 : Nat) = 6 ∧ (1 : Nat) = 7)),
      if_neg (by decide : ¬((8 : Nat) = 7 ∧ (1 : Nat) = 3)),
      if_pos (⟨rfl, rfl⟩ : (8 : Nat) = 8 ∧ (1 : Nat) = 1),
      show (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 8) + 1)) : Word) = 0x50060#64 from by decide]
    exact h3
  rw [if_neg h67, if_neg h73, if_neg h81]
  have hpow : 2 ^ (9 - k) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hpow512 : 2 ^ (9 - k) ≤ 512 := hpow
  have hpos : 2 ≤ 2 ^ (9 - k) := by
    have : 2 ^ 1 ≤ 2 ^ (9 - k) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  obtain ⟨hn3, hn7, hn15⟩ := slot_ne k j hk hj h67 h73 h81
  have h0 : (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j))).toNat = 0x50000 + 32 * (2 ^ (9 - k) + j) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
  have h8 : (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j)) + 8#64).toNat = 0x50000 + 32 * (2 ^ (9 - k) + j) + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
  have h16 : (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j)) + 16#64).toNat = 0x50000 + 32 * (2 ^ (9 - k) + j) + 16 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
  exact (hnd j hj).of_memEqOutside hframe
    (fun r hr => by
      simp only [searchRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only; rw [h0]; omega))
    (fun r hr => by
      simp only [searchRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only; rw [h8]; omega))
    (fun r hr => by
      simp only [searchRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only; rw [h16]; omega))

/-! ### 3. The code bundle -/


def reduceClob : List Reg := [.x1,.x5,.x6,.x7,.x13]

theorem residue161 (n : Node) (hn : InMerkle n) :
    rv64_remu (rv64_remu (nodeLo0 n) 161#64 + rv64_remu (nodeLo1 n) 161#64 * 121#64) 161#64 =
      BitVec.ofNat 64 (n.toNat % 161) := by
  have hn' := inMerkle_lt128 hn
  have limbs : (nodeLo0 n).toNat + (nodeLo1 n).toNat * 2^64 = n.toNat := by
    rw [nodeLo0,nodeLo1,BitVec.extractLsb'_toNat,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,
      Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega : n.toNat / 2^64 < 2^64)]
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [rv64_remu_toNat _ _ (by decide : 161#64 ≠ 0#64), BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_ofNat]
  change ((((nodeLo0 n).toNat % 161 + ((nodeLo1 n).toNat % 161 * 121) % 2^64) % 2^64) % 161) =
    (n.toNat % 161) % 2^64
  rw [Nat.mod_eq_of_lt (by omega : (nodeLo1 n).toNat % 161 * 121 < 2^64),
    Nat.mod_eq_of_lt (by omega : (nodeLo0 n).toNat % 161 + (nodeLo1 n).toNat % 161 * 121 < 2^64),
    Nat.mod_eq_of_lt (by omega : n.toNat % 161 < 2^64), ← limbs]
  conv_rhs => rw [Nat.add_mod, Nat.mul_mod, show (2^64 : Nat) % 161 = 121 by decide]
  exact (Nat.add_mod_mod _ _ _).symm

theorem mod161_spec {image : Image} {base : Word} (hc : CodeAt image base CODE_mod161)
    (n : Node) (hn : InMerkle n) (s : MachineState) (hpc : s.pc = base)
    (hlo : s.getReg .x10 = nodeLo0 n) (hhi : s.getReg .x11 = nodeLo1 n) :
    ∃ t, Steps image s 8 20 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x5 = BitVec.ofNat 64 (n.toNat % 161) ∧
      RegsPreserved [.x5,.x6,.x7,.x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsub : CodeAt image base modBody := by simpa [modBody] using CodeAt.sub hc 0 7 (by decide)
  have hst := symRun_reloc modSym rfl hsub s hpc (by trivial)
  let u := modSym.res.st.toState s (modSym.res.pc.eval s + (base - 0x1000#64))
  have hupc : u.pc = base + 28#64 := by
    change modSym.res.pc.eval s + _ = _
    exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hc 7 rfl u hupc
  have hr : RegsPreserved [.x5,.x6,.x7,.x13] s u :=
    SymState.regsPreserved (show regFilePreserved [.x5,.x6,.x7,.x13] modSym.res.st.regs = true from rfl) s _
  refine ⟨_,Steps.of_eq (hst.trans hret) rfl rfl,?_,?_,?_,?_⟩
  · change u.getReg .x1 &&& _ = _; rw [hr .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    change rv64_remu (rv64_remu (s.getReg .x10) 161#64 + rv64_remu (s.getReg .x11) 161#64 * 121#64) 161#64 = _
    rw [hlo,hhi]; exact residue161 n hn
  · intro r h; rw [MachineState.getReg_setPC]; exact hr r h
  · intro a; rw [MachineState.getMem_setPC]
    exact SymState.memEq_of_nil (show modSym.res.st.mem = [] from rfl) s _ a

def ReduceAt (image : Image) (pc next : Word) : Prop :=
  ∀ n : Node, InMerkle n → ∀ s : MachineState, s.pc = pc → s.getReg .x10 = nodeLo0 n →
    s.getReg .x11 = nodeLo1 n → ∃ t, Steps image s 9 21 t ∧ t.pc = next ∧
      t.getReg .x5 = BitVec.ofNat 64 (n.toNat % 161) ∧ RegsPreserved reduceClob s t ∧
      ∀ a, t.getMem a = s.getMem a

theorem reduceAt_of_call {image : Image} {pc next modPC : Word}
    (hc : CodeAt image modPC CODE_mod161) (halign : next &&& ~~~1#64 = next)
    (call : ∀ s : MachineState, s.pc = pc → ∃ u, Steps image s 1 1 u ∧ u.pc = modPC ∧
      u.getReg .x1 = next ∧ RegsPreserved [.x1] s u ∧ ∀ a, u.getMem a = s.getMem a) :
    ReduceAt image pc next := by
  intro n hn s hpc hlo hhi
  obtain ⟨u,hj,hup,hra,hr,hm⟩ := call s hpc
  obtain ⟨v,hd,hvp,hv5,vr,vm⟩ := mod161_spec hc n hn u hup ((hr _ (by decide)).trans hlo)
    ((hr _ (by decide)).trans hhi)
  exact ⟨v,Steps.of_eq (hj.trans hd) rfl rfl,hvp.trans (by rw [hra,halign]),hv5,
    RegsPreserved.trans hr vr (by decide) (by decide),fun a => (vm a).trans (hm a)⟩

structure SearchCode (image : Image) (sPC hmmPC hnmPC comPC : Word) : Prop where
  hmm  : CodeAt image hmmPC CODE_hash_merge_m
  hnm  : CodeAt image hnmPC CODE_hout_nodem
  pre  : CodeAt image sPC CODE_srchPre
  right : CodeAt image (sPC + 24#64) CODE_srchRight
  reduceL : ReduceAt image (sPC + 20#64) (sPC + 24#64)
  reduceR : ReduceAt image (sPC + 36#64) (sPC + 40#64)
  reduceY : ReduceAt image (sPC + 124#64) (sPC + 128#64)
  init : CodeAt image (sPC + 44#64) CODE_srchInit
  trA  : CodeAt image (sPC + 52#64) CODE_trialA
  trB  : CodeAt image (sPC + 88#64) CODE_trialB
  nxt  : CodeAt image (sPC + 132#64) CODE_trialNext
  com  : CodeAt image comPC CODE_commit
  selBr : ∀ s : MachineState, s.pc = sPC + 40#64 → ∃ t, Steps image s 1 1 t ∧
    t.pc = (if s.getReg .x5 = s.getReg .x31 then comPC + 24#64 else sPC + 44#64) ∧
    RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a
  comBr : ∀ s : MachineState, s.pc = sPC + 128#64 → ∃ t, Steps image s 1 1 t ∧
    t.pc = (if s.getReg .x5 = s.getReg .x31 then comPC else sPC + 132#64) ∧
    RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a
  call1 : ∀ s : MachineState, s.pc = sPC + 80#64 → ∃ t, Steps image s 1 1 t ∧ t.pc = hmmPC ∧
    t.getReg .x1 = sPC + 84#64 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a
  call2 : ∀ s : MachineState, s.pc = sPC + 84#64 → ∃ t, Steps image s 1 1 t ∧ t.pc = hnmPC ∧
    t.getReg .x1 = sPC + 88#64 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a
  call3 : ∀ s : MachineState, s.pc = sPC + 116#64 → ∃ t, Steps image s 1 1 t ∧ t.pc = hmmPC ∧
    t.getReg .x1 = sPC + 120#64 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a
  call4 : ∀ s : MachineState, s.pc = sPC + 120#64 → ∃ t, Steps image s 1 1 t ∧ t.pc = hnmPC ∧
    t.getReg .x1 = sPC + 124#64 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a

/-! ### 4. One `hash_merge_m` + `hout_nodem` call pair -/

def pairClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12]

private theorem callPair_spec {image : Image} {hmmPC hnmPC X Y Z : Word}
    (hmm : CodeAt image hmmPC CODE_hash_merge_m) (hnm : CodeAt image hnmPC CODE_hout_nodem)
    (hY : Y &&& ~~~1#64 = Y) (hZ : Z &&& ~~~1#64 = Z)
    (c1 : ∀ s : MachineState, s.pc = X → ∃ t, Steps image s 1 1 t ∧ t.pc = hmmPC ∧
      t.getReg .x1 = Y ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a)
    (c2 : ∀ s : MachineState, s.pc = Y → ∃ t, Steps image s 1 1 t ∧ t.pc = hnmPC ∧
      t.getReg .x1 = Z ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a)
    (idx1 idx2 : Nat) (l r : Node) (s : MachineState) (hpc : s.pc = X)
    (ha0 : s.getReg .x10 = packHdr0 0 KIND_H_HT 3 idx1 idx2 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 0)
    (ha2 : s.getReg .x12 = nodeLo0 l) (ha3 : s.getReg .x13 = nodeLo1 l)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r) (ha6 : s.getReg .x16 = nodeLo1 r)
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    SimRun image s (hQuery (wireH 3 0 idx1 idx2 l r)) 35
      (fun u ans c =>
        u.pc = Z ∧
        u.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
        u.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
        RegsPreserved pairClob s u ∧
        MemEqOutside hashBufRange s u ∧
        c = ⟨35, 37 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  obtain ⟨u1, hst1, hu1pc, hu1ra, hu1reg, hu1mem⟩ := c1 s hpc
  have hmerge := hashMergeM_spec hmm u1 hu1pc KIND_H_HT 3 0 idx1 idx2 l r
    (by rw [hu1reg .x10 (by decide), ha0]) (by rw [hu1reg .x11 (by decide), ha1])
    (by rw [hu1reg .x12 (by decide), ha2]) (by rw [hu1reg .x13 (by decide), ha3])
    (by rw [hu1reg .x14 (by decide), ha4]) (by rw [hu1reg .x15 (by decide), ha5])
    (by rw [hu1reg .x16 (by decide), ha6]) (by rw [hu1reg .x17 (by decide), ha7])
  have hrunM := SimRun.steps_then hst1 hmerge
  have hfin := SimRun.then_exists_steps hrunM (k := 14)
    (Q := fun u ans c =>
      u.pc = Z ∧
      u.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      u.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      RegsPreserved pairClob s u ∧
      MemEqOutside hashBufRange s u ∧
      c = ⟨35, 37 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩)
    (fun u2 ans c hP _ => by
      obtain ⟨c', ⟨hu2pc, ho0, ho8, ho16, _, hregM, hmemM, rfl⟩, _, rfl⟩ := hP
      have hu2pc' : u2.pc = Y := by rw [hu2pc, hu1ra, hY]
      obtain ⟨u3, hst3, hu3pc, hu3ra, hu3reg, hu3mem⟩ := c2 u2 hu2pc'
      obtain ⟨u4, hst4, hu4pc, hu4_10, hu4_11, _, hreg4, hmem4⟩ := houtNodeM_spec hnm u3 hu3pc ans
        (by rw [hu3mem]; exact ho0) (by rw [hu3mem]; exact ho8) (by rw [hu3mem]; exact ho16)
      refine ⟨u4, 14, 17, le_rfl, Steps.of_eq (hst3.trans hst4) rfl rfl, ?_, hu4_10, hu4_11, ?_, ?_, ?_⟩
      · rw [hu4pc, hu3ra, hZ]
      · intro r hr
        have hrN : r ∉ houtNodeC1Clob := fun h => hr (by
          simp only [houtNodeC1Clob, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have hrM : r ∉ hashMergeMClob := fun h => hr (by
          simp only [hashMergeMClob, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have hr1 : r ∉ [Reg.x1] := fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide)
        rw [hreg4 r hrN, hu3reg r hr1, hregM r hrM, hu1reg r hr1]
      · intro a ha
        rw [hmem4, hu3mem, hmemM a ha, hu1mem]
      · simp only [ExecCost.add_mk]
        try exact ExecCost.mk_eq_mk (by omega) (by omega) (by omega) (by omega))
  exact hfin.conseq (by decide) (fun _ _ _ h _ => h)

/-! ### 5. One nonzero trial (`top_trial`, 94 steps / 370 cycles up to the hit/miss branch) -/
/-- Loop invariant at `trial`: heap base in `t3`, `a4 = a7 = 0`, `t4 = t`, `t5 = D.lo`,
    `t6 = L mod 161`, and the three heap labels the trial loads. -/
def LoopInv (d l6 l7 : Node) (wanted t : Nat) (s : MachineState) : Prop :=
  s.getReg .x14 = 0#64 ∧ s.getReg .x17 = 0#64 ∧ s.getReg .x28 = 0x50000#64 ∧
  s.getReg .x29 = BitVec.ofNat 64 t ∧ s.getReg .x30 = nodeLo0 d ∧ s.getReg .x31 = BitVec.ofNat 64 wanted ∧
  NodeAt s 0x501c0#64 l6 ∧ s.getMem 0x501e8#64 = nodeLo1 d ∧ NodeAt s 0x500c0#64 l7

def trialClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16]

private theorem trial_spec {image : Image} {sPC hmmPC hnmPC comPC : Word}
    (hc : SearchCode image sPC hmmPC hnmPC comPC)
    (d l6 l7 : Node) (hd : InMerkle d) (h6 : InMerkle l6) (h7 : InMerkle l7)
    (wanted t : Nat) (hw : wanted < 161) (ht : t < 32768)
    (s : MachineState) (hpc : s.pc = sPC + 52#64) (hinv : LoopInv d l6 l7 wanted t s) :
    SimRun image s (trialPairM d l6 l7 t) 94
      (fun u p c =>
        u.pc = (if (merkleNodeOf p.2).toNat % 161 = wanted then comPC else sPC + 132#64) ∧
        u.getReg .x10 = nodeLo0 (merkleNodeOf p.2) ∧ u.getReg .x11 = nodeLo1 (merkleNodeOf p.2) ∧
        u.getReg .x15 = nodeLo0 (merkleNodeOf p.1) ∧ u.getReg .x16 = nodeLo1 (merkleNodeOf p.1) ∧
        RegsPreserved trialClob s u ∧ MemEqOutside hashBufRange s u ∧
        c = ⟨94, 370, 2, 2⟩) := by
  obtain ⟨h14, h17, h28, h29, h30, h31, hm6, hmd, hm7⟩ := hinv
  have hm6b : s.getMem 0x501c8#64 = nodeLo1 l6 := by
    have h := hm6.2.1; rwa [show (0x501c0#64 + 8#64 : Word) = 0x501c8#64 from by decide] at h
  have hm7b : s.getMem 0x500c8#64 = nodeLo1 l7 := by
    have h := hm7.2.1; rwa [show (0x500c0#64 + 8#64 : Word) = 0x500c8#64 from by decide] at h
  have hint : InMerkle (d ^^^ BitVec.ofNat 129 t) := inMerkle_xor_small hd (by omega)
  -- 1. `trialA` (7 words): header, tree word, slot 14, slot 15 XOR t
  have hoblA : trialASym.res.obligs s := by
    dsimp only [Result.obligs, trialASym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    rw [h28]; decide
  have hstA := symRun_reloc trialASym indepA hc.trA s hpc hoblA
  set u0 := trialASym.res.st.toState s (trialASym.res.pc.eval s + ((sPC + 52#64) - 0x1000#64)) with hu0
  have hu0pc : u0.pc = sPC + 80#64 := by
    rw [hu0, SymState.toState_pc]; dsimp only [trialASym.res, E.eval]
    exact bv_reloc_off sPC 52#64 _ 80#64 (by decide)
  have hregA : RegsPreserved [.x10, .x11, .x12, .x13, .x15, .x16] s u0 := SymState.regsPreserved presA s _
  have hmemA : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil memA s _
  have hu0_10 : u0.getReg .x10 = packHdr0 0 KIND_H_HT 3 3 6 0 0 := by
    rw [hu0, SymState.toState_getReg]; dsimp only [trialASym.res, RegFile.get, E.eval]; decide
  have hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 0 := by
    rw [hu0, SymState.toState_getReg]; rfl
  have hu0_12 : u0.getReg .x12 = nodeLo0 l6 := by
    rw [hu0, SymState.toState_getReg]; dsimp only [trialASym.res, RegFile.get, E.eval, BinOp.eval]
    simp only [h28, BitVec.reduceAdd]; exact hm6.1
  have hu0_13 : u0.getReg .x13 = nodeLo1 l6 := by
    rw [hu0, SymState.toState_getReg]; dsimp only [trialASym.res, RegFile.get, E.eval, BinOp.eval]
    simp only [h28, BitVec.reduceAdd]; exact hm6b
  have hu0_14 : u0.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l6) :=
    (hregA .x14 (by decide)).trans (h14.trans (by rw [merkle_hiBit_zero h6]))
  have hu0_15 : u0.getReg .x15 = nodeLo0 (d ^^^ BitVec.ofNat 129 t) := by
    rw [hu0, SymState.toState_getReg]; dsimp only [trialASym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h30, h29, node_lo0_xor d t]
  have hu0_16 : u0.getReg .x16 = nodeLo1 (d ^^^ BitVec.ofNat 129 t) := by
    rw [hu0, SymState.toState_getReg]; dsimp only [trialASym.res, RegFile.get, E.eval, BinOp.eval]
    rw [node_lo1_xor d t (by omega)]
    simp only [h28, BitVec.reduceAdd]; exact hmd
  have hu0_17 : u0.getReg .x17 = BitVec.ofNat 64 (nodeHiBit (d ^^^ BitVec.ofNat 129 t)) :=
    (hregA .x17 (by decide)).trans (h17.trans (by rw [merkle_hiBit_zero hint]))
  -- 2. first call pair: `P = merkleNodeOf (wireH 3 0 3 6 l6 (D ^^^ t))`
  have hY1 : (sPC + 84#64) &&& ~~~1#64 = sPC + 84#64 := bv_ret_align hc.pre 21
  have hZ1 : (sPC + 88#64) &&& ~~~1#64 = sPC + 88#64 := bv_ret_align hc.pre 22
  have hp1 := callPair_spec hc.hmm hc.hnm hY1 hZ1 hc.call1 hc.call2 3 6 l6 (d ^^^ BitVec.ofNat 129 t)
    u0 hu0pc hu0_10 hu0_11 hu0_12 hu0_13 hu0_14 hu0_15 hu0_16 hu0_17
  have hrun1 := SimRun.steps_then (Steps.of_eq (k' := 7) (c' := 7) hstA rfl rfl) hp1
  unfold trialPairM
  have hb1 := hrun1.bind
    (ideal₂ := fun a1 => hQuery (wireH 3 0 1 7 l7 (merkleNodeOf a1)) >>= fun a2 => pure (a1, a2))
    (m₂ := 52)
    (P₂ := fun _ a1 _ u p c2 =>
      u.pc = (if (merkleNodeOf p.2).toNat % 161 = wanted then comPC else sPC + 132#64) ∧ p.1 = a1 ∧
      u.getReg .x10 = nodeLo0 (merkleNodeOf p.2) ∧ u.getReg .x11 = nodeLo1 (merkleNodeOf p.2) ∧
      u.getReg .x15 = nodeLo0 (merkleNodeOf a1) ∧ u.getReg .x16 = nodeLo1 (merkleNodeOf a1) ∧
      RegsPreserved trialClob s u ∧ MemEqOutside hashBufRange s u ∧
      c2 = ⟨52, 66 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩)
    (fun u1 a1 c1 hP1 _ => by
      obtain ⟨c1', ⟨hu1pc, hu1_10, hu1_11, hreg1, hmem1, rfl⟩, _, rfl⟩ := hP1
      have hreg01 : RegsPreserved trialClob s u1 :=
        RegsPreserved.trans hregA hreg1 (by decide) (by decide)
      have hmem01 : MemEqOutside hashBufRange s u1 := fun a ha => (hmem1 a ha).trans (hmemA a)
      have hnb : ∀ a : Word, 0x1060 ≤ a.toNat → ∀ rng ∈ hashBufRange, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat :=
        fun a ha rng hr => by
          simp only [hashBufRange, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; right; exact ha
      have hu1_28 : u1.getReg .x28 = 0x50000#64 := by rw [hreg01 .x28 (by decide), h28]
      -- 3. `trialB` (7 words): keep P in a5/a6, header, tree word, slot 6
      have hoblB : trialBSym.res.obligs u1 := by
        dsimp only [Result.obligs, trialBSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
        rw [hu1_28]; decide
      have hstB := symRun_reloc trialBSym indepB hc.trB u1 hu1pc hoblB
      set u2 := trialBSym.res.st.toState u1 (trialBSym.res.pc.eval u1 + ((sPC + 88#64) - 0x1000#64)) with hu2
      have hu2pc : u2.pc = sPC + 116#64 := by
        rw [hu2, SymState.toState_pc]; dsimp only [trialBSym.res, E.eval]
        exact bv_reloc_off sPC 88#64 _ 116#64 (by decide)
      have hregB : RegsPreserved [.x10, .x11, .x12, .x13, .x15, .x16] u1 u2 := SymState.regsPreserved presB u1 _
      have hmemB : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil memB u1 _
      have hmP : InMerkle (merkleNodeOf a1) := SgIdealInv.inMerkle_merkleNodeOf a1
      have hu2_10 : u2.getReg .x10 = packHdr0 0 KIND_H_HT 3 1 7 0 0 := by
        rw [hu2, SymState.toState_getReg]; dsimp only [trialBSym.res, RegFile.get, E.eval]; decide
      have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 0 := by
        rw [hu2, SymState.toState_getReg]; rfl
      have hu2_12 : u2.getReg .x12 = nodeLo0 l7 := by
        rw [hu2, SymState.toState_getReg]; dsimp only [trialBSym.res, RegFile.get, E.eval, BinOp.eval]
        simp only [hu1_28, BitVec.reduceAdd]
        rw [hmem01 _ (hnb _ (by decide))]; exact hm7.1
      have hu2_13 : u2.getReg .x13 = nodeLo1 l7 := by
        rw [hu2, SymState.toState_getReg]; dsimp only [trialBSym.res, RegFile.get, E.eval, BinOp.eval]
        simp only [hu1_28, BitVec.reduceAdd]
        rw [hmem01 _ (hnb _ (by decide))]; exact hm7b
      have hu2_14 : u2.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l7) :=
        (hregB .x14 (by decide)).trans ((hreg01 .x14 (by decide)).trans (h14.trans (by rw [merkle_hiBit_zero h7])))
      have hu2_15 : u2.getReg .x15 = nodeLo0 (merkleNodeOf a1) := by
        rw [hu2, SymState.toState_getReg]; dsimp only [trialBSym.res, RegFile.get, E.eval, BinOp.eval]
        first | exact hu1_10 | (simp only [BitVec.add_zero]; exact hu1_10)
      have hu2_16 : u2.getReg .x16 = nodeLo1 (merkleNodeOf a1) := by
        rw [hu2, SymState.toState_getReg]; dsimp only [trialBSym.res, RegFile.get, E.eval, BinOp.eval]
        first | exact hu1_11 | (simp only [BitVec.add_zero]; exact hu1_11)
      have hu2_17 : u2.getReg .x17 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf a1)) :=
        (hregB .x17 (by decide)).trans ((hreg01 .x17 (by decide)).trans (h17.trans (by rw [merkle_hiBit_zero hmP])))
      -- 4. second call pair: `Y = merkleNodeOf (wireH 3 0 1 7 l7 P)`
      have hY2 : (sPC + 120#64) &&& ~~~1#64 = sPC + 120#64 := bv_ret_align hc.pre 30
      have hZ2 : (sPC + 124#64) &&& ~~~1#64 = sPC + 124#64 := bv_ret_align hc.pre 31
      have hp2 := callPair_spec hc.hmm hc.hnm hY2 hZ2 hc.call3 hc.call4 1 7 l7 (merkleNodeOf a1)
        u2 hu2pc hu2_10 hu2_11 hu2_12 hu2_13 hu2_14 hu2_15 hu2_16 hu2_17
      have hrun2 := SimRun.steps_then (Steps.of_eq (k' := 7) (c' := 7) hstB rfl rfl) hp2
      have hb2 := hrun2.bind (ideal₂ := fun a2 => pure (a1, a2)) (m₂ := 10)
        (P₂ := fun v a2 _ u p c3 =>
          u.pc = (if (merkleNodeOf a2).toNat % 161 = wanted then comPC else sPC + 132#64) ∧
          p = (a1, a2) ∧
          u.getReg .x10 = v.getReg .x10 ∧ u.getReg .x11 = v.getReg .x11 ∧
          RegsPreserved reduceClob v u ∧ (∀ a, u.getMem a = v.getMem a) ∧
          c3 = ⟨10, 22, 0, 0⟩)
        (fun u3 a2 c2 hP2 _ => by
          obtain ⟨c2', ⟨hu3pc, hu3_10, hu3_11, hreg3, hmem3, rfl⟩, _, rfl⟩ := hP2
          obtain ⟨u4,hstC,hu4pc,hu4_5,hregC,hmemC⟩ :=
            hc.reduceY (merkleNodeOf a2) (SgIdealInv.inMerkle_merkleNodeOf a2) u3 hu3pc hu3_10 hu3_11
          have hu4_31 : u4.getReg .x31 = BitVec.ofNat 64 wanted := by
            rw [hregC .x31 (by decide), hreg3 .x31 (by decide), hregB .x31 (by decide),
              hreg01 .x31 (by decide), h31]
          obtain ⟨u5, hbr, hu5pc, hreg5, hmem5⟩ := hc.comBr u4 hu4pc
          have hcmp : (u4.getReg .x5 = u4.getReg .x31) ↔ (merkleNodeOf a2).toNat % 161 = wanted := by
            rw [hu4_5, hu4_31]; exact ofNat64_eq_iff (by omega) (by omega)
          refine (SimRun.of_steps_val (a1, a2)
            (Steps.of_eq (k' := 10) (c' := 22) (hstC.trans hbr) rfl rfl)).conseq le_rfl ?_
          rintro v p c3 ⟨rfl, rfl, rfl⟩ _
          refine ⟨?_, rfl, ?_, ?_, ?_, ?_, rfl⟩
          · rw [hu5pc]
            by_cases hh : (merkleNodeOf a2).toNat % 161 = wanted
            · rw [if_pos (hcmp.mpr hh), if_pos hh]
            · rw [if_neg (fun h => hh (hcmp.mp h)), if_neg hh]
          · rw [hreg5 .x10 (by decide), hregC .x10 (by decide)]
          · rw [hreg5 .x11 (by decide), hregC .x11 (by decide)]
          · exact RegsPreserved.trans hregC hreg5 (by decide) (by decide)
          · intro a; rw [hmem5, hmemC])
      refine hb2.conseq (by decide) ?_
      rintro u p c2 ⟨u3, a2, c2a, c3, ⟨c2', ⟨_, hu3_10, hu3_11, hreg3, hmem3, rfl⟩, _, rfl⟩, _,
        ⟨hupc, rfl, hu10, hu11, hreg4, hmem4, rfl⟩, _, rfl⟩ _
      refine ⟨hupc, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hu10, hu3_10]
      · rw [hu11, hu3_11]
      · rw [hreg4 .x15 (by decide), hreg3 .x15 (by decide), hu2_15]
      · rw [hreg4 .x16 (by decide), hreg3 .x16 (by decide), hu2_16]
      · have hreg13 : RegsPreserved trialClob u1 u3 := RegsPreserved.trans hregB hreg3 (by decide) (by decide)
        have hreg03 : RegsPreserved trialClob s u3 := RegsPreserved.trans hreg01 hreg13 (by decide) (by decide)
        exact RegsPreserved.trans hreg03 hreg4 (by decide) (by decide)
      · intro a ha; rw [hmem4, hmem3 a ha, hmemB, hmem01 a ha]
      · simp only [ExecCost.add_mk]
        try exact ExecCost.mk_eq_mk (by omega) (by omega) (by omega) (by omega))
  refine hb1.conseq (by decide) ?_
  rintro u p c ⟨u1, a1, c1, c2, ⟨c1', ⟨_, _, _, _, _, rfl⟩, _, rfl⟩, _,
    ⟨hupc, hp1, hu10, hu11, hu15, hu16, hreg, hmem, rfl⟩, _, rfl⟩ _
  subst hp1
  refine ⟨hupc, hu10, hu11, hu15, hu16, hreg, hmem, ?_⟩
  have hO := oracle_cycles
  simp only [ExecCost.add_mk]
  try exact ExecCost.mk_eq_mk (by omega) (by omega) (by omega) (by omega)

theorem searchNonzero_succ (d l6 l7 : Node) (wanted rem t : Nat) :
    topTrials d l6 l7 wanted (rem + 1) t =
      trialPairM d l6 l7 t >>= fun p =>
        if (merkleNodeOf p.2).toNat % 161 = wanted then
          pure (PadResult.found (topWitness t (d ^^^ BitVec.ofNat 129 t) (merkleNodeOf p.1) (merkleNodeOf p.2)))
        else topTrials d l6 l7 wanted rem (t + 1) :=
  topTrials_succ d l6 l7 wanted rem t

def loopClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x29]

/-- Loop postcondition for `n` remaining trials starting at tweak `t`. -/
abbrev LoopPost (sPC comPC : Word) (d : Node) (wanted t n : Nat) (s u : MachineState)
    (res : PadResult (PadSpine 3)) (c : ExecCost) : Prop :=
  RegsPreserved loopClob s u ∧ MemEqOutside hashBufRange s u ∧
  (res = .exhausted → u.pc = sPC + 144#64 ∧ u.getReg .x5 = 1#64 ∧
      c = ⟨97 * n, 373 * n, 2 * n, 2 * n⟩) ∧
  (∀ w, res = .found w → u.pc = comPC ∧ t ≤ w.tweak ∧ w.tweak < t + n ∧
      (w.path 0) = d ^^^ BitVec.ofNat 129 w.tweak ∧ InMerkle (w.path 1) ∧ InMerkle (w.path 2) ∧
      (w.path 2).toNat % 161 = wanted ∧ u.getReg .x29 = BitVec.ofNat 64 w.tweak ∧
      u.getReg .x15 = nodeLo0 (w.path 1) ∧ u.getReg .x16 = nodeLo1 (w.path 1) ∧
      u.getReg .x10 = nodeLo0 (w.path 2) ∧ u.getReg .x11 = nodeLo1 (w.path 2) ∧
      c = ⟨97 * (w.tweak - t) + 94, 373 * (w.tweak - t) + 370, 2 * (w.tweak - t) + 2,
           2 * (w.tweak - t) + 2⟩)

private theorem step_spec {image : Image} {sPC hmmPC hnmPC comPC : Word}
    (hc : SearchCode image sPC hmmPC hnmPC comPC)
    {d l6 l7 : Node} (hd : InMerkle d) (h6 : InMerkle l6) (h7 : InMerkle l7)
    {wanted : Nat} (hw : wanted < 161) (rem t : Nat) (htr : t + rem + 1 = 32768)
    (hcont : ∀ u : MachineState, u.pc = (if t + 1 < 32768 then sPC + 52#64 else sPC + 144#64) →
        u.getReg .x5 = (if t + 1 < 32768 then 0#64 else 1#64) →
        LoopInv d l6 l7 wanted (t + 1) u →
        SimRun image u (topTrials d l6 l7 wanted rem (t + 1)) (97 * rem)
          (LoopPost sPC comPC d wanted (t + 1) rem u))
    (s : MachineState) (hpc : s.pc = sPC + 52#64) (hinv : LoopInv d l6 l7 wanted t s) :
    SimRun image s (topTrials d l6 l7 wanted (rem + 1) t) (97 * (rem + 1))
      (LoopPost sPC comPC d wanted t (rem + 1) s) := by
  rw [searchNonzero_succ]
  have htrial := trial_spec hc d l6 l7 hd h6 h7 wanted t hw (by omega) s hpc hinv
  obtain ⟨h14, h17, h28, h29, h30, h31, hm6, hmd, hm7⟩ := hinv
  have hb := htrial.bind
    (ideal₂ := fun p => if (merkleNodeOf p.2).toNat % 161 = wanted then
        pure (PadResult.found (topWitness t (d ^^^ BitVec.ofNat 129 t) (merkleNodeOf p.1) (merkleNodeOf p.2)))
      else topTrials d l6 l7 wanted rem (t + 1))
    (m₂ := 3 + 97 * rem)
    (P₂ := fun _ _ c1 u res c2 => LoopPost sPC comPC d wanted t (rem + 1) s u res (c1.add c2))
    (fun u0 p c1 hP1 _ => by
      obtain ⟨hu0pc, hu0_10, hu0_11, hu0_15, hu0_16, hreg0, hmem0, rfl⟩ := hP1
      have hu0_29 : u0.getReg .x29 = BitVec.ofNat 64 t :=
        (hreg0 .x29 (by decide)).trans h29
      show SimRun image u0 (if (merkleNodeOf p.2).toNat % 161 = wanted then _ else _) _ _
      by_cases hhit : (merkleNodeOf p.2).toNat % 161 = wanted
      · -- hit: `found` at this tweak, already at `commit`
        rw [if_pos hhit] at hu0pc ⊢
        refine (SimRun.of_steps_val (PadResult.found (topWitness t (d ^^^ BitVec.ofNat 129 t)
          (merkleNodeOf p.1) (merkleNodeOf p.2))) (Steps.refl u0)).conseq (by omega) ?_
        rintro v res c2 ⟨rfl, rfl, rfl⟩ _
        refine ⟨RegsPreserved.mono hreg0 (by decide), hmem0, (fun h => by cases h), ?_⟩
        intro w hwf
        have htweak : w.tweak = t := by cases hwf; rfl
        rw [htweak]
        cases hwf
        refine ⟨hu0pc, le_rfl, by omega, rfl, SgIdealInv.inMerkle_merkleNodeOf _,
          SgIdealInv.inMerkle_merkleNodeOf _, hhit, hu0_29, hu0_15, hu0_16, hu0_10, hu0_11, ?_⟩
        simp only [ExecCost.add_mk, Nat.add_zero, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
      · -- miss: `addi t4`, `srli t0, t4, 15`, `beq t0, zero, trial`
        rw [if_neg hhit] at hu0pc ⊢
        have hstN := symRun_reloc trialNextSym indepNext hc.nxt u0 hu0pc (by trivial)
        set u1 := trialNextSym.res.st.toState u0 (trialNextSym.res.pc.eval u0 + ((sPC + 132#64) - 0x1000#64)) with hu1
        have hregN : RegsPreserved [.x5, .x29] u0 u1 := SymState.regsPreserved presNext u0 _
        have hmemN : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil memNext u0 _
        have hadd : BitVec.ofNat 64 t + 1#64 = BitVec.ofNat 64 (t + 1) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
        have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 (t + 1) := by
          rw [hu1, SymState.toState_getReg]; dsimp only [trialNextSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hu0_29, hadd]
        have hu1_5 : u1.getReg .x5 = (if t + 1 < 32768 then 0#64 else 1#64) := by
          rw [hu1, SymState.toState_getReg]; dsimp only [trialNextSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hu0_29, hadd]
          by_cases hlt : t + 1 < 32768
          · rw [if_pos hlt]; exact srl15_lt (t + 1) hlt
          · rw [if_neg hlt, show t + 1 = 32768 by omega]; exact srl15_top
        have hu1pc : u1.pc = (if t + 1 < 32768 then sPC + 52#64 else sPC + 144#64) := by
          rw [hu1, SymState.toState_pc]; dsimp only [trialNextSym.res, E.eval, CmpOp.eval, BinOp.eval]
          by_cases hlt : t + 1 < 32768
          · simp only [hu0_29, hadd, hlt, ↓reduceIte, srl15_lt (t + 1) hlt, srl15_lt' (t + 1) hlt,
              beq_self_eq_true]
            exact bv_reloc_off sPC 132#64 _ 52#64 (by decide)
          · have h32 : t + 1 = 32768 := by omega
            simp only [hu0_29, hadd, hlt, ↓reduceIte, h32, srl15_top, srl15_top',
              show (1#64 == 0#64) = false from rfl, Bool.false_eq_true]
            exact bv_reloc_off sPC 132#64 _ 144#64 (by decide)
        have hout : ∀ a : Word, 0x1060 ≤ a.toNat → ∀ rng ∈ hashBufRange, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat :=
          fun a ha rng hr => by
            simp only [hashBufRange, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; right; exact ha
        have hinv1 : LoopInv d l6 l7 wanted (t + 1) u1 := by
          refine ⟨?_, ?_, ?_, hu1_29, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hregN .x14 (by decide), hreg0 .x14 (by decide), h14]
          · rw [hregN .x17 (by decide), hreg0 .x17 (by decide), h17]
          · rw [hregN .x28 (by decide), hreg0 .x28 (by decide), h28]
          · rw [hregN .x30 (by decide), hreg0 .x30 (by decide), h30]
          · rw [hregN .x31 (by decide), hreg0 .x31 (by decide), h31]
          · exact ⟨(hmemN _).trans ((hmem0 _ (hout _ (by decide))).trans hm6.1),
              (hmemN _).trans ((hmem0 _ (hout _ (by decide))).trans hm6.2.1),
              (hmemN _).trans ((hmem0 _ (hout _ (by decide))).trans hm6.2.2)⟩
          · exact (hmemN _).trans ((hmem0 _ (hout _ (by decide))).trans hmd)
          · exact ⟨(hmemN _).trans ((hmem0 _ (hout _ (by decide))).trans hm7.1),
              (hmemN _).trans ((hmem0 _ (hout _ (by decide))).trans hm7.2.1),
              (hmemN _).trans ((hmem0 _ (hout _ (by decide))).trans hm7.2.2)⟩
        have hrest := SimRun.steps_then (Steps.of_eq (k' := 3) (c' := 3) hstN rfl rfl) (hcont u1 hu1pc hu1_5 hinv1)
        refine hrest.conseq (by omega) ?_
        rintro v res c2 ⟨c', ⟨hreg', hmem', hex, hfd⟩, _, rfl⟩ _
        have hreg01 : RegsPreserved loopClob s u1 :=
          RegsPreserved.trans hreg0 hregN (by decide) (by decide)
        refine ⟨RegsPreserved.trans hreg01 hreg' (fun r h => h) (fun r h => h),
          fun a ha => (hmem' a ha).trans ((hmemN a).trans (hmem0 a ha)), ?_, ?_⟩
        · intro hres
          obtain ⟨hvpc, hv5, hc'⟩ := hex hres
          refine ⟨hvpc, hv5, ?_⟩
          subst hc'
          simp only [ExecCost.add_mk]
          try exact ExecCost.mk_eq_mk (by omega) (by omega) (by omega) (by omega)
        · intro w hres
          obtain ⟨hvpc, hle, hlt, hint, hpm, hrm, hagree, hv29, hv15, hv16, hv10, hv11, hc'⟩ := hfd w hres
          refine ⟨hvpc, by omega, by omega, hint, hpm, hrm, hagree, hv29, hv15, hv16, hv10, hv11, ?_⟩
          subst hc'
          simp only [ExecCost.add_mk]
          try exact ExecCost.mk_eq_mk (by omega) (by omega) (by omega) (by omega))
  refine hb.conseq (by omega) ?_
  rintro u res c ⟨u0, p, c1, c2, _, _, hpost, _, rfl⟩ _
  exact hpost

private theorem loop_spec {image : Image} {sPC hmmPC hnmPC comPC : Word}
    (hc : SearchCode image sPC hmmPC hnmPC comPC)
    {d l6 l7 : Node} (hd : InMerkle d) (h6 : InMerkle l6) (h7 : InMerkle l7)
    {wanted : Nat} (hw : wanted < 161) :
    ∀ (rem t : Nat) (s : MachineState), t + rem + 1 = 32768 →
      s.pc = sPC + 52#64 → LoopInv d l6 l7 wanted t s →
      SimRun image s (topTrials d l6 l7 wanted (rem + 1) t) (97 * (rem + 1))
        (LoopPost sPC comPC d wanted t (rem + 1) s) := by
  intro rem
  induction rem with
  | zero =>
    intro t s htr hpc hinv
    refine step_spec hc hd h6 h7 hw 0 t htr (fun u hpcu hx5 _ => ?_) s hpc hinv
    have hlt : ¬ (t + 1 < 32768) := by omega
    rw [if_neg hlt] at hpcu hx5
    rw [topTrials_zero]
    refine (SimRun.of_steps_val PadResult.exhausted (Steps.refl u)).conseq (by omega) ?_
    rintro v res c ⟨rfl, rfl, rfl⟩ _
    exact ⟨RegsPreserved.refl _ _, MemEqOutside.refl _ _, fun _ => ⟨hpcu, hx5, rfl⟩,
      fun w h => by cases h⟩
  | succ rem ih =>
    intro t s htr hpc hinv
    refine step_spec hc hd h6 h7 hw (rem + 1) t htr (fun u hpcu _ hinvu => ?_) s hpc hinv
    have hlt : t + 1 < 32768 := by omega
    rw [if_pos hlt] at hpcu
    exact ih (t + 1) u (by omega) hpcu hinvu

/-! ### 7. The whole search: `search_spec` -/

/-- What `search` leaves behind: `exhausted` at `sPC + 144` with `t0 = 1` and the ordinary heap,
    or `selected` at `comPC + 24` with the frozen heap; exact stopped costs. -/
abbrev SearchPost (sPC comPC : Word) (hp : L3Heap) (s u : MachineState) (res : PadResult (PadSpine 3))
    (c : ExecCost) : Prop :=
  RegsPreserved callerClob s u ∧ u.getReg .x14 = 0#64 ∧ u.getReg .x17 = 0#64 ∧
  u.getReg .x28 = 0x50000#64 ∧ MemEqOutside searchRange s u ∧
  (res = .exhausted → u.pc = sPC + 144#64 ∧ u.getReg .x5 = 1#64 ∧ L3HeapInMem u hp ∧
      MemEqOutside hashBufRange s u ∧ c = ⟨29 + 97 * 32767, 53 + 373 * 32767, 2 * 32767, 2 * 32767⟩) ∧
  (∀ w, res = .found w → u.pc = comPC + 24#64 ∧ L3HeapInMem u (hp.freeze w) ∧
      L3HeapInMerkle (hp.freeze w) ∧ w.tweak < 32768 ∧
      (w.path 2).toNat % 161 = hp.topLeft.toNat % 161 ∧
      (w.tweak = 0 → ∀ a, u.getMem a = s.getMem a) ∧
      c = ⟨if w.tweak = 0 then 27 else 97 * w.tweak + 32, if w.tweak = 0 then 51 else 373 * w.tweak + 56,
           2 * w.tweak, 2 * w.tweak⟩)

def SEARCH_MAX_STEPS : Nat := 29 + 97 * 32767 + 6

theorem search_spec {image : Image} {sPC hmmPC hnmPC comPC : Word}
    (laws : TopEquations) (hc : SearchCode image sPC hmmPC hnmPC comPC)
    (hp : L3Heap) (hpM : L3HeapInMerkle hp) (s : MachineState) (hpc : s.pc = sPC)
    (hmem : L3HeapInMem s hp) :
    SimRun image s (searchPadM 3 0 (topInputs hp)) SEARCH_MAX_STEPS (SearchPost sPC comPC hp s) := by
  -- heap labels read by the search
  have hLm : NodeAt s 0x50040#64 hp.topLeft := nodeAt_slot hmem 8 0 (by decide) (by decide) _ (by decide)
  have hYm : NodeAt s 0x50060#64 hp.topRight := nodeAt_slot hmem 8 1 (by decide) (by decide) _ (by decide)
  have hDm : NodeAt s 0x501e0#64 ((hp.level 6).getD 7 0) := nodeAt_slot hmem 6 7 (by decide) (by decide) _ (by decide)
  have h6m : NodeAt s 0x501c0#64 ((hp.level 6).getD 6 0) := nodeAt_slot hmem 6 6 (by decide) (by decide) _ (by decide)
  have hPm : NodeAt s 0x500e0#64 ((hp.level 7).getD 3 0) := nodeAt_slot hmem 7 3 (by decide) (by decide) _ (by decide)
  have h7m : NodeAt s 0x500c0#64 ((hp.level 7).getD 2 0) := nodeAt_slot hmem 7 2 (by decide) (by decide) _ (by decide)
  have hdM : InMerkle ((hp.level 6).getD 7 0) := (hpM.2 6 (by decide)).2 7 (by decide)
  have h6M : InMerkle ((hp.level 6).getD 6 0) := (hpM.2 6 (by decide)).2 6 (by decide)
  have hPM : InMerkle ((hp.level 7).getD 3 0) := (hpM.2 7 (by decide)).2 3 (by decide)
  have h7M : InMerkle ((hp.level 7).getD 2 0) := (hpM.2 7 (by decide)).2 2 (by decide)
  -- Baseline residues come from the two reduced 128-bit halves; neither call writes memory.
  have stA := symRun_reloc srchPreSym indepPre hc.pre s hpc (by trivial)
  let a := srchPreSym.res.st.toState s (srchPreSym.res.pc.eval s + (sPC - 0x1000#64))
  have ap : a.pc = sPC + 20#64 := bv_reloc_eq sPC _ _ rfl
  have ar : RegsPreserved [.x10,.x11,.x14,.x17,.x28] s a := SymState.regsPreserved presPre s _
  have am : ∀ k, a.getMem k = s.getMem k := SymState.memEq_of_nil memPre s _
  obtain ⟨b,stB,bp,b5,br,bm⟩ := hc.reduceL hp.topLeft hpM.topLeft_inMerkle a ap
    (by exact hLm.1) (by exact hLm.2.1)
  have b28 : b.getReg .x28 = 0x50000#64 := by rw [br .x28 (by decide)]; rfl
  have bmem : ∀ k, b.getMem k = s.getMem k := fun k => (bm k).trans (am k)
  have stE := symRun_reloc srchRightSym rfl hc.right b bp (by
    dsimp only [Result.obligs,srchRightSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    rw [b28]; decide)
  let e := srchRightSym.res.st.toState b (srchRightSym.res.pc.eval b + ((sPC + 24#64) - 0x1000#64))
  have ep : e.pc = sPC + 36#64 := by
    change srchRightSym.res.pc.eval b + ((sPC + 24#64) - 0x1000#64) = sPC + 36#64
    rw [srchRight_pc b]
    exact bv_reloc_pc sPC 24#64 12#64
  have er : RegsPreserved [.x10,.x11,.x31] b e := SymState.regsPreserved presRight b _
  have em : ∀ k, e.getMem k = b.getMem k := SymState.memEq_of_nil memRight b _
  obtain ⟨u0,stR,hu0pc,hu0_5,rr,rm⟩ := hc.reduceR hp.topRight hpM.topRight_inMerkle e ep
    (by change b.getMem (b.getReg .x28 + 96#64) = _; rw [b28,bmem]; exact hYm.1)
    (by change b.getMem (b.getReg .x28 + 104#64) = _; rw [b28,bmem]; exact hYm.2.1)
  have hstP : Steps image s 26 50 u0 := Steps.of_eq (((stA.trans stB).trans stE).trans stR) rfl rfl
  have arbr : RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x13,.x14,.x17,.x28,.x31] s b := RegsPreserved.trans ar br (by decide) (by decide)
  have errr : RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x13,.x14,.x17,.x28,.x31] b u0 := RegsPreserved.trans er rr (by decide) (by decide)
  have hregP := RegsPreserved.trans arbr errr (fun _ h => h) (fun _ h => h)
  have hmemP : ∀ k, u0.getMem k = s.getMem k := fun k => (rm k).trans ((em k).trans (bmem k))
  have hu0_31 : u0.getReg .x31 = BitVec.ofNat 64 (hp.topLeft.toNat % 161) := by
    rw [rr .x31 (by decide)]; exact b5
  have hu0_14 : u0.getReg .x14 = 0#64 := by
    rw [rr _ (by decide),er _ (by decide),br _ (by decide)]; rfl
  have hu0_17 : u0.getReg .x17 = 0#64 := by
    rw [rr _ (by decide),er _ (by decide),br _ (by decide)]; rfl
  have hu0_28 : u0.getReg .x28 = 0x50000#64 := by rw [rr _ (by decide),er _ (by decide),b28]
  have hcmp : (u0.getReg .x5 = u0.getReg .x31) ↔ hp.topRight.toNat % 161 = hp.topLeft.toNat % 161 := by
    rw [hu0_5,hu0_31]; exact ofNat64_eq_iff (by omega) (by omega)
  obtain ⟨u1, hbr, hu1pc, hreg1, hmem1⟩ := hc.selBr u0 hu0pc
  have hmem01 : ∀ a, u1.getMem a = s.getMem a := fun a => (hmem1 a).trans (hmemP a)
  have hreg01 : RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x13,.x14,.x17,.x28,.x31] s u1 :=
    RegsPreserved.trans hregP hreg1 (fun r h => h) (by decide)
  by_cases hz : hp.topRight.toNat % 161 = hp.topLeft.toNat % 161
  · -- zero hit: the ordinary halves already agree; no query, no write
    have hid : searchPadM 3 0 (topInputs hp) =
        pure (PadResult.found (topWitness 0 ((hp.level 6).getD 7 0) ((hp.level 7).getD 3 0) hp.topRight)) := by
      rw [laws.baseline, if_pos hz]
    rw [hid]
    rw [if_pos (hcmp.mpr hz)] at hu1pc
    refine (SimRun.of_steps_val _ (Steps.of_eq (k' := 27) (c' := 51) (hstP.trans hbr) rfl rfl)).conseq
      (by unfold SEARCH_MAX_STEPS; omega) ?_
    rintro u res c ⟨hu, hres, hcost⟩ _
    subst u res c
    refine ⟨RegsPreserved.mono hreg01 (by decide), by rw [hreg1 .x14 (by decide), hu0_14],
      by rw [hreg1 .x17 (by decide), hu0_17], by rw [hreg1 .x28 (by decide), hu0_28],
      fun a _ => hmem01 a, (fun h => by cases h), ?_⟩
    intro w hw
    cases hw
    have hframe : MemEqOutside searchRange s u1 := fun a _ => hmem01 a
    refine ⟨hu1pc, l3HeapInMem_freeze hmem _ hframe ?_ ?_ ?_,
      hpM.freeze _ hdM hPM hpM.topRight_inMerkle, by show (0 : Nat) < 32768; decide, hz, fun _ => hmem01, ?_⟩
    · exact ⟨(hmem01 _).trans hDm.1, (hmem01 _).trans hDm.2.1, (hmem01 _).trans hDm.2.2⟩
    · exact ⟨(hmem01 _).trans hPm.1, (hmem01 _).trans hPm.2.1, (hmem01 _).trans hPm.2.2⟩
    · exact ⟨(hmem01 _).trans hYm.1, (hmem01 _).trans hYm.2.1, (hmem01 _).trans hYm.2.2⟩
    · simp [topWitness]
  · -- nonzero search
    have hid : searchPadM 3 0 (topInputs hp) =
        topTrials ((hp.level 6).getD 7 0) ((hp.level 6).getD 6 0) ((hp.level 7).getD 2 0)
          (hp.topLeft.toNat % 161) (32766 + 1) 1 := by
      have htrials := topTrials_eq laws (topInputs hp) (PAD_TRIALS - 1) 1
      exact (laws.baseline hp).trans ((if_neg hz).trans htrials)
    rw [hid]
    rw [if_neg (fun h => hz (hcmp.mp h))] at hu1pc
    -- 2. `ld t5, 480(t3)`, `addi t4, zero, 1`
    have hu1_28 : u1.getReg .x28 = 0x50000#64 := by rw [hreg1 .x28 (by decide), hu0_28]
    have hoblI : srchInitSym.res.obligs u1 := by
      dsimp only [Result.obligs, srchInitSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      rw [hu1_28]; decide
    have hstI := symRun_reloc srchInitSym indepInit hc.init u1 hu1pc hoblI
    set u2 := srchInitSym.res.st.toState u1 (srchInitSym.res.pc.eval u1 + ((sPC + 44#64) - 0x1000#64)) with hu2
    have hu2pc : u2.pc = sPC + 52#64 := by
      rw [hu2, SymState.toState_pc]; dsimp only [srchInitSym.res, E.eval]
      exact bv_reloc_off sPC 44#64 _ 52#64 (by decide)
    have hregI : RegsPreserved [.x29, .x30] u1 u2 := SymState.regsPreserved presInit u1 _
    have hmemI : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil memInit u1 _
    have hmem02 : ∀ a, u2.getMem a = s.getMem a := fun a => (hmemI a).trans (hmem01 a)
    have hreg02 : RegsPreserved callerClob s u2 :=
      RegsPreserved.trans hreg01 hregI (by decide) (by decide)
    have hinv : LoopInv ((hp.level 6).getD 7 0) ((hp.level 6).getD 6 0) ((hp.level 7).getD 2 0)
        (hp.topLeft.toNat % 161) 1 u2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hregI .x14 (by decide), hreg1 .x14 (by decide), hu0_14]
      · rw [hregI .x17 (by decide), hreg1 .x17 (by decide), hu0_17]
      · rw [hregI .x28 (by decide), hu1_28]
      · rw [hu2, SymState.toState_getReg]; rfl
      · rw [hu2, SymState.toState_getReg]; dsimp only [srchInitSym.res, RegFile.get, E.eval, BinOp.eval]
        simp only [hu1_28, BitVec.reduceAdd]; rw [hmem01]; exact hDm.1
      · rw [hregI .x31 (by decide), hreg1 .x31 (by decide), hu0_31]
      · exact ⟨(hmem02 _).trans h6m.1, (hmem02 _).trans h6m.2.1, (hmem02 _).trans h6m.2.2⟩
      · rw [hmem02]
        have h := hDm.2.1; rwa [show (0x501e0#64 + 8#64 : Word) = 0x501e8#64 from by decide] at h
      · exact ⟨(hmem02 _).trans h7m.1, (hmem02 _).trans h7m.2.1, (hmem02 _).trans h7m.2.2⟩
    have hloop := loop_spec hc hdM h6M h7M (wanted := hp.topLeft.toNat % 161) (by omega)
      32766 1 u2 (by decide) hu2pc hinv
    have hrunL := SimRun.steps_then (Steps.of_eq (k' := 29) (c' := 53) ((hstP.trans hbr).trans hstI) rfl rfl) hloop
    -- 3. exhausted: stop; found: `commit` (6 words) then fall through to `selected`
    have hfin := SimRun.then_exists_steps hrunL (k := 6) (Q := SearchPost sPC comPC hp s)
      (fun v res c hP _ => by
        obtain ⟨c', ⟨hregL, hmemL, hex, hfd⟩, _, rfl⟩ := hP
        have hmem0v : MemEqOutside hashBufRange s v := fun a ha => (hmemL a ha).trans (hmem02 a)
        have hregv : RegsPreserved callerClob s v :=
          RegsPreserved.trans hreg02 hregL (by decide) (by decide)
        have hv14 : v.getReg .x14 = 0#64 := by rw [hregL .x14 (by decide)]; exact hinv.1
        have hv17 : v.getReg .x17 = 0#64 := by rw [hregL .x17 (by decide)]; exact hinv.2.1
        have hv28 : v.getReg .x28 = 0x50000#64 := by rw [hregL .x28 (by decide)]; exact hinv.2.2.1
        have hv30 : v.getReg .x30 = nodeLo0 ((hp.level 6).getD 7 0) := by
          rw [hregL .x30 (by decide)]; exact hinv.2.2.2.2.1
        cases res with
        | exhausted =>
          obtain ⟨hvpc, hv5, hc'⟩ := hex rfl
          refine ⟨v, 0, 0, Nat.zero_le _, Steps.refl v, hregv, hv14, hv17, hv28,
            fun a ha => hmem0v a (fun rng hr => ha rng (by
              simp only [hashBufRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              subst hr; simp [searchRange])), ?_, fun w h => by cases h⟩
          intro _
          refine ⟨hvpc, hv5, l3HeapInMem_of_memEq hmem hmem0v (by
            intro r hr; simp only [hashBufRange, List.mem_cons, List.not_mem_nil, or_false] at hr
            subst hr; right; decide), hmem0v, ?_⟩
          subst hc'
          simp only [ExecCost.add_mk]
          try exact ExecCost.mk_eq_mk (by omega) (by omega) (by omega) (by omega)
        | found w =>
          obtain ⟨hvpc, hle, hlt, hwi, hwp, hwr, hagree, hv29, hv15, hv16, hv10, hv11, hc'⟩ := hfd w rfl
          have hoblC : commitSym.res.obligs v := by
            dsimp only [Result.obligs, commitSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
            rw [hv28]; decide
          have hstC := symRun_reloc commitSym indepCommit hc.com v hvpc hoblC
          set u := commitSym.res.st.toState v (commitSym.res.pc.eval v + (comPC - 0x1000#64)) with hu
          have hupc : u.pc = comPC + 24#64 := by
            rw [hu, SymState.toState_pc]; dsimp only [commitSym.res, E.eval]
            exact bv_reloc_eq comPC _ 24#64 (by decide)
          have hregC : RegsPreserved [.x30] v u := SymState.regsPreserved presCommit v _
          have hmemC : MemEqOutside [(0x50060, 0x50070), (0x500e0, 0x500f0), (0x501e0, 0x501e8)] v u := by
            apply SymState.memEqOutside
            intro kv hkv a ha
            dsimp only [commitSym.res] at hkv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
            have h1 := ha (0x50060, 0x50070) (by simp)
            have h2 := ha (0x500e0, 0x500f0) (by simp)
            have h3 := ha (0x501e0, 0x501e8) (by simp)
            rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
              (dsimp only [Addr.eval, E.eval]; rw [hv28]; intro heq; subst heq; simp at h1 h2 h3)
          have hcm : ∀ a : Word, u.getMem a = memEval v commitSym.res.st.mem a := fun a => by
            rw [hu, SymState.toState_getMem]
          have hu_e0 : u.getMem 0x501e0#64 = nodeLo0 (w.path 0) := by
            rw [hcm]
            simp only [commitSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hv28, BitVec.reduceAdd,
              BitVec.reduceEq, ↓reduceIte]
            rw [hv30, hv29, hwi, node_lo0_xor]
          have hu_e0_8 : u.getMem 0x501e8#64 = nodeLo1 (w.path 0) := by
            rw [hmemC 0x501e8#64 (by decide), hmem0v 0x501e8#64 (by decide), hwi,
              node_lo1_xor _ _ (by omega)]
            have h := hDm.2.1; rwa [show (0x501e0#64 + 8#64 : Word) = 0x501e8#64 from by decide] at h
          have hint : InMerkle (w.path 0) := by rw [hwi]; exact inMerkle_xor_small hdM (by omega)
          have hNode15 : NodeAt u 0x501e0#64 (w.path 0) := by
            refine ⟨hu_e0, by rw [show (0x501e0#64 + 8#64 : Word) = 0x501e8#64 from by decide]; exact hu_e0_8, ?_⟩
            rw [hmemC (0x501e0#64 + 16#64) (by decide), hmem0v (0x501e0#64 + 16#64) (by decide),
              nodeAt_hiBit_zero hDm hdM, merkle_hiBit_zero hint]
          have hNode7 : NodeAt u 0x500e0#64 (w.path 1) := by
            refine ⟨?_, ?_, ?_⟩
            · rw [hcm]
              simp only [commitSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hv28, BitVec.reduceAdd,
                BitVec.reduceEq, ↓reduceIte]
              exact hv15
            · rw [hcm]
              simp only [commitSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hv28, BitVec.reduceAdd,
                BitVec.reduceEq, ↓reduceIte]
              exact hv16
            · rw [hmemC (0x500e0#64 + 16#64) (by decide), hmem0v (0x500e0#64 + 16#64) (by decide),
                nodeAt_hiBit_zero hPm hPM, merkle_hiBit_zero hwp]
          have hNode3 : NodeAt u 0x50060#64 (w.path 2) := by
            refine ⟨?_, ?_, ?_⟩
            · rw [hcm]
              simp only [commitSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hv28, BitVec.reduceAdd,
                BitVec.reduceEq, ↓reduceIte]
              exact hv10
            · rw [hcm]
              simp only [commitSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hv28, BitVec.reduceAdd,
                BitVec.reduceEq, ↓reduceIte]
              exact hv11
            · rw [hmemC (0x50060#64 + 16#64) (by decide), hmem0v (0x50060#64 + 16#64) (by decide),
                nodeAt_hiBit_zero hYm hpM.topRight_inMerkle, merkle_hiBit_zero hwr]
          have hframe : MemEqOutside searchRange s u := fun a ha =>
            (hmemC a (fun rng hr => ha rng (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              simp only [searchRange, List.mem_cons, List.not_mem_nil, or_false]
              rcases hr with rfl | rfl | rfl <;> simp))).trans
            (hmem0v a (fun rng hr => ha rng (by
              simp only [hashBufRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              subst hr; simp [searchRange])))
          refine ⟨u, 6, 6, le_rfl, Steps.of_eq hstC rfl rfl, ?_, ?_, ?_, ?_, hframe, (fun h => by cases h), ?_⟩
          · exact RegsPreserved.trans hregv hregC (fun r h => h) (by decide)
          · rw [hregC .x14 (by decide), hv14]
          · rw [hregC .x17 (by decide), hv17]
          · rw [hregC .x28 (by decide), hv28]
          · intro w' hw'
            cases hw'
            have hpos : w.tweak ≠ 0 := by omega
            refine ⟨hupc, l3HeapInMem_freeze hmem w hframe hNode15 hNode7 hNode3,
              hpM.freeze w hint hwp hwr, by omega, hagree, fun hz => (hpos hz).elim, ?_⟩
            subst hc'
            simp only [ExecCost.add_mk, if_neg hpos]
            try exact ExecCost.mk_eq_mk (by omega) (by omega) (by omega) (by omega))
    exact hfin.conseq (by unfold SEARCH_MAX_STEPS; omega) (fun _ _ _ h _ => h)

theorem call_step {image : Image} {base pc target ra : Word} {code : List (BitVec 32)} (idx : Nat)
    (hcode : CodeAt image base code) (w : BitVec 32) (off : BitVec 21) (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (hpc : base + BitVec.ofNat 64 (4 * idx) = pc) (htarget : pc + signExtend21 off = target)
    (hra : pc + 4#64 = ra) :
    ∀ s : MachineState, s.pc = pc → ∃ t, Steps image s 1 1 t ∧ t.pc = target ∧
      t.getReg .x1 = ra ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  SVSignCode.call_at idx hcode w off hw hdec hpc htarget hra

theorem beq_step {image : Image} {pc taken next : Word} {w : BitVec 32} {r : Result}
    (hrun : symRun {} [w] 0x1000#64 2 = some r) (hindep : allPcIndep [w] = true)
    (hcode : CodeAt image pc [w]) (hobl : ∀ s, r.obligs s)
    (hpres : regFilePreserved [] r.st.regs = true) (hmemnil : r.st.mem = [])
    (hsteps : r.steps = 1) (hcyc : r.cycles = 1)
    (hpcE : ∀ s : MachineState, r.pc.eval s + (pc - 0x1000#64) =
      if s.getReg .x5 = s.getReg .x31 then taken else next) :
    ∀ s : MachineState, s.pc = pc → ∃ t, Steps image s 1 1 t ∧
      t.pc = (if s.getReg .x5 = s.getReg .x31 then taken else next) ∧
      RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro s hs
  have hst := symRun_reloc hrun hindep hcode s hs (hobl s)
  exact ⟨_, Steps.of_eq hst hsteps hcyc, by rw [SymState.toState_pc]; exact hpcE s,
    SymState.regsPreserved hpres s _, SymState.memEq_of_nil hmemnil s _⟩
shrincs_block sgSelSym := symRun {} [0x09f28263#32] 0x1000#64 2
shrincs_block sgComSym := symRun {} [0x01f28a63#32] 0x1000#64 2

private theorem linkedTopCode : CodeAt signImage 0x34b8#64 topCode :=
  onLinkedImage codeAt_topCode

theorem searchCode_SG : SearchCode signImage 0x34bc#64 0x133c#64 0x1308#64 0x3550#64 where
  hmm := CodeAt.congr' htLeafCode_SG.hmm (by decide) rfl
  hnm := htLeafCode_SG.hnm
  pre := CodeAt.congr' (CodeAt.sub linkedTopCode 1 5 (by decide)) (by decide) rfl
  right := CodeAt.congr' (CodeAt.sub linkedTopCode 7 3 (by decide)) (by decide) rfl
  init := CodeAt.congr' (CodeAt.sub linkedTopCode 12 2 (by decide)) (by decide) rfl
  trA := CodeAt.congr' (CodeAt.sub linkedTopCode 14 7 (by decide)) (by decide) rfl
  trB := CodeAt.congr' (CodeAt.sub linkedTopCode 23 7 (by decide)) (by decide) rfl
  nxt := CodeAt.congr' (CodeAt.sub linkedTopCode 34 3 (by decide)) (by decide) rfl
  com := CodeAt.congr' (CodeAt.sub linkedTopCode 38 6 (by decide)) (by decide) rfl
  reduceL := reduceAt_of_call (modPC := 0x356c#64)
    (CodeAt.congr' (CodeAt.sub linkedTopCode 45 8 (by decide)) (by decide) rfl) (by decide)
    (call_step 6 linkedTopCode 0x09c000ef#32 0x9c#21 rfl rfl (by decide) (by decide) (by decide))
  reduceR := reduceAt_of_call (modPC := 0x356c#64)
    (CodeAt.congr' (CodeAt.sub linkedTopCode 45 8 (by decide)) (by decide) rfl) (by decide)
    (call_step 10 linkedTopCode 0x08c000ef#32 0x8c#21 rfl rfl (by decide) (by decide) (by decide))
  reduceY := reduceAt_of_call (modPC := 0x356c#64)
    (CodeAt.congr' (CodeAt.sub linkedTopCode 45 8 (by decide)) (by decide) rfl) (by decide)
    (call_step 32 linkedTopCode 0x034000ef#32 0x34#21 rfl rfl (by decide) (by decide) (by decide))
  selBr := beq_step sgSelSym rfl
    (CodeAt.congr' (CodeAt.sub linkedTopCode 11 1 (by decide)) (by decide) rfl)
    (fun _ => trivial) rfl rfl rfl rfl (fun s => by
      dsimp only [sgSelSym.res, E.eval, CmpOp.eval]
      by_cases h : s.getReg .x5 = s.getReg .x31 <;> simp [h])
  comBr := beq_step sgComSym rfl
    (CodeAt.congr' (CodeAt.sub linkedTopCode 33 1 (by decide)) (by decide) rfl)
    (fun _ => trivial) rfl rfl rfl rfl (fun s => by
      dsimp only [sgComSym.res, E.eval, CmpOp.eval]
      by_cases h : s.getReg .x5 = s.getReg .x31 <;> simp [h])
  call1 := call_step 21 linkedTopCode 0xe31fd0ef#32 0x1fde30#21 rfl rfl (by decide) (by decide) (by decide)
  call2 := call_step 22 linkedTopCode 0xdf9fd0ef#32 0x1fddf8#21 rfl rfl (by decide) (by decide) (by decide)
  call3 := call_step 30 linkedTopCode 0xe0dfd0ef#32 0x1fde0c#21 rfl rfl (by decide) (by decide) (by decide)
  call4 := call_step 31 linkedTopCode 0xdd5fd0ef#32 0x1fddd4#21 rfl rfl (by decide) (by decide) (by decide)

end ShrincsGolfCandidate.M167_2832.Machine.SVTopSearch
