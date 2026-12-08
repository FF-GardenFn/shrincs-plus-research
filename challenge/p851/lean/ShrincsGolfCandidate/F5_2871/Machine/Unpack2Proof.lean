import ShrincsGolfCandidate.F5_2871.Machine.Unpack2Tail

/-!
# F5_2871 `unpack_sig2` Phase 3 & Full Specification (`Unpack2Proof.lean`, 2851-byte wire, radix 155)

Proves:
- the Merkle byte/bit offset schedule (`u2ByteOff`, `u2BitOff`, `u2CarryP`) and the node decoders of
  `Wire.decodeSig` restated per node (`u2_chain_node`, `u2_merkle_uncarried`, `u2_merkle_carried`);
- `u2_chain_loop` (`[144..162]`, 135 chain nodes, top 5 hi bits left clear), `u2_merkle_dispatch`
  (`[165..179]`) and `u2_merkle_loop` (`[165..227]`, 42 Merkle nodes, uncarried and carried branches);
- `u2_sym_loop` (`[231..244]`): radix-155 symbol `t` → quint `t % 5` and the top 5 hi bits `t / 5`;
- `unpackSig2_spec`: full RV64IM refinement of `VF_CODE_unpack_sig2` (`sp = DATA_BASE`),
  `a0 = 0 ↔ (decodeSig raw).validTail` and `SigInMem t (decodeSig raw)`, `≤ 52000` steps, `≤ 67000` cycles.

Derived from submission 5e052658's file of the same name (Apache 2.0). Changed for the dense layer labels: the four
`auth[l][0]` slots carry `P = 15` (`u2CarryP` 5/15/25/34; middle field 9 bits each; slot 41's gate carry is
unchanged), so the Merkle middle offsets (`u2BitOff`) follow the 340-bit Merkle middle and `u2BitOff_le` bounds by
475 (was 486); `allMid` is `mid3 ++ midLo472`. `unpackSig2_spec` keeps its statement and bounds.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Top39
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ### Merkle Offset Schedule (`j ∈ 0..42`) -/

def u2CarryP (j : Nat) : Nat :=
  if j = 5 then 15
  else if j = 15 then 15
  else if j = 25 then 15
  else if j = 34 then 15
  else if j = 41 then 16
  else 0

def u2ByteOff (j : Nat) : Nat :=
  if j ≤ 5 then 2025 + 14 * j
  else if j ≤ 15 then 2107 + 14 * (j - 6)
  else if j ≤ 25 then 2245 + 14 * (j - 16)
  else if j ≤ 34 then 2383 + 14 * (j - 26)
  else if j ≤ 41 then 2507 + 14 * (j - 35)
  else 2603

def u2BitOff (j : Nat) : Nat :=
  if j ≤ 5 then 135 + 8 * j
  else if j ≤ 15 then 184 + 8 * (j - 6)
  else if j ≤ 25 then 265 + 8 * (j - 16)
  else if j ≤ 34 then 346 + 8 * (j - 26)
  else 419 + 8 * (j - 35)

theorem u2ByteOff_succ (j : Nat) (hj : j < 42) :
    u2ByteOff (j + 1) = u2ByteOff j + (if u2CarryP j = 0 then 14 else 12) := by
  interval_cases j <;> decide

theorem u2BitOff_succ (j : Nat) (hj : j < 42) :
    u2BitOff (j + 1) = u2BitOff j + (if u2CarryP j = 0 then 8 else 24 - u2CarryP j) := by
  interval_cases j <;> decide

theorem u2ByteOff_le (j : Nat) (hj : j < 42) :
    u2ByteOff j + (if u2CarryP j = 0 then 14 else 12) ≤ 2603 := by
  interval_cases j <;> decide

theorem u2BitOff_le (j : Nat) (hj : j < 42) :
    u2BitOff j + (if u2CarryP j = 0 then 8 else 24 - u2CarryP j) ≤ 475 := by
  interval_cases j <;> decide

theorem u2CarryP_rng (j : Nat) (h : u2CarryP j ≠ 0) : 11 ≤ u2CarryP j ∧ u2CarryP j ≤ 16 := by
  unfold u2CarryP at *; split_ifs at h ⊢ <;> omega

/-! ### `bit_get` on the 112-byte `ADDR_MIDBUF` window -/

theorem u2_bitGet112 (s : MachineState) (hpc : s.pc = 0x1628#64) (M : BitVec 475)
    (hmid : MidBuf112Holds s M) (pos n : Nat) (hpos : pos / 8 + 4 ≤ 112) (hn1 : 1 ≤ n) (hn2 : n ≤ 24)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 pos) (h11 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t,
      Steps verifyImage s 21 21 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (M.extractLsb' pos n).zeroExtend 64 ∧
      RegsPreserved bitGetClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have haddr : ∀ i : Nat, i < 192 → BitVec.ofNat 64 (ADDR_MIDBUF.toNat + i) = ADDR_MIDBUF + BitVec.ofNat 64 i := by
    intro i hi; apply BitVec.eq_of_toNat_eq; simp [ADDR_MIDBUF, BitVec.toNat_add]
  have hmid' : MidBufHolds s (readBuffer s ADDR_MIDBUF.toNat 192) := fun i hi => by
    rw [readBuffer_extractByte s _ 192 i hi, haddr i hi]
  obtain ⟨t, h1, h2, h3, h4, h5⟩ :=
    bitGet_spec codeAt_VF_bit_get s hpc _ hmid' pos n (by omega) hn1 hn2 h10 h11
  refine ⟨t, h1, h2, ?_, h4, h5⟩
  rw [h3]; apply congrArg (BitVec.zeroExtend 64)
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hb, decide_true, Bool.true_and]
  have hlt : pos + b < 8 * 112 := by omega
  rw [readBuffer_getLsbD s _ 192 (pos + b) (by omega), haddr _ (by omega), hmid _ (by omega),
    BitVec.getLsbD_extractLsb']
  simp only [show (pos + b) % 8 < 8 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and,
    show 8 * ((pos + b) / 8) + (pos + b) % 8 = pos + b by omega, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    show pos + b < 896 by omega, decide_true, Bool.true_and]

/-! ### Per-Node Restatement of `Wire.decodeSig` -/

theorem u2_allMid_eq (raw : Bytes SIG_BYTES) :
    u2AllMid raw = (BitVec.ofNat TOP_BITS (u2TailNat raw / 155 ^ 177 / 106964)).extractLsb' 201 3 ++
      raw.extractLsb' 20824 472 := rfl

/-- The radix-155 symbol of node `k` decoded from the tail. -/
def u2Sym (raw : Bytes SIG_BYTES) (k : Nat) : Fin 155 :=
  ⟨(u2TailNat raw % 155 ^ 177 / 155 ^ k) % 155, Nat.mod_lt _ (by decide)⟩

theorem u2Sym_val (raw : Bytes SIG_BYTES) (k : Nat) (hk : k < 177) :
    (u2Sym raw k).val = (u2TailNat raw / 155 ^ k) % 155 := by
  unfold u2Sym; dsimp only
  exact u2_mod_digit _ (155 ^ 177) 155 k (155 ^ (177 - k - 1)) (by decide) (by rw [← pow_add]; congr 1; omega)

private theorem u2_decodeSig_eq (raw : Bytes SIG_BYTES) :
    decodeSig raw = sigFromNodes
      (fun i => mkNodeC' ((raw.extractLsb' 0 16200).extractLsb' (120 * i.val) 120)
        (((u2AllMid raw).extractLsb' 0 135).extractLsb' (1 * i.val) 1) (u2Sym raw i.val))
      (decodeMerkleNode (raw.extractLsb' 16200 4624) ((u2AllMid raw).extractLsb' 135 340)
        (fun k => u2Sym raw (N_CHAIN + k.val)))
      ((BitVec.ofNat TOP_BITS (u2TailNat raw / 155 ^ 177 / 106964)).extractLsb' 0 129)
      (BitVec.ofNat 23 (((BitVec.ofNat TOP_BITS (u2TailNat raw / 155 ^ 177 / 106964)).extractLsb' 129 18).toNat +
        2 ^ 18 * ((u2TailNat raw / 155 ^ 177) % 106964 % 22)))
      (BitVec.ofNat 23 (((BitVec.ofNat TOP_BITS (u2TailNat raw / 155 ^ 177 / 106964)).extractLsb' 147 18).toNat +
        2 ^ 18 * ((u2TailNat raw / 155 ^ 177) % 106964 / 22 % 22)))
      (BitVec.ofNat 23 (((BitVec.ofNat TOP_BITS (u2TailNat raw / 155 ^ 177 / 106964)).extractLsb' 165 18).toNat +
        2 ^ 18 * ((u2TailNat raw / 155 ^ 177) % 106964 / 484 % 17)))
      (BitVec.ofNat 22 (((BitVec.ofNat TOP_BITS (u2TailNat raw / 155 ^ 177 / 106964)).extractLsb' 183 18).toNat +
        2 ^ 18 * ((u2TailNat raw / 155 ^ 177) % 106964 / 8228)))
      (decide (u2TailNat raw < TAIL_LIMIT)) := rfl

theorem u2_chain_node (raw : Bytes SIG_BYTES) (i : Fin N_CHAIN) :
    sigChainNode (decodeSig raw) i =
      mkNodeC' ((raw.extractLsb' 0 16200).extractLsb' (120 * i.val) 120)
        (((u2AllMid raw).extractLsb' 0 135).extractLsb' (1 * i.val) 1) (u2Sym raw i.val) := by
  rw [u2_decodeSig_eq]; exact sigChainNode_sigFromNodes _ _ _ _ _ _ _ _ i

theorem u2_merkle_node (raw : Bytes SIG_BYTES) (j : Fin N_MERKLE) :
    sigMerkleNode (decodeSig raw) j =
      decodeMerkleNode (raw.extractLsb' 16200 4624) ((u2AllMid raw).extractLsb' 135 340)
        (fun k => u2Sym raw (N_CHAIN + k.val)) j := by
  rw [u2_decodeSig_eq]; exact sigMerkleNode_sigFromNodes _ _ _ _ _ _ _ _ j

theorem u2_decodeMerkleNode_q (mL : BitVec 4624) (mM : BitVec 340) (q : Fin N_MERKLE → Fin 155)
    (j : Fin N_MERKLE) :
    (decodeMerkleNode mL mM q j).2.2 = qOf (q j) ∧ topM (decodeMerkleNode mL mM q j) = (q j).val := by
  unfold decodeMerkleNode
  split_ifs
  all_goals first
    | exact ⟨rfl, topM_mkNodeM' _ _ _⟩
    | exact ⟨rfl, topM_mkCarried' _ (by decide) _ _ _⟩

theorem u2_chain_hi_reconstruct (lo56 : BitVec 56) (mid3 : BitVec 1) :
    BitVec.ofNat 64 lo56.toNat ||| ((mid3.zeroExtend 64) <<< 56) = (mid3 ++ lo56).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hb, decide_true, Bool.true_and,
    BitVec.testBit_toNat]
  by_cases h56 : b < 56
  · simp [h56, show b < 57 by omega]
  · have hf : lo56.getLsbD b = false := BitVec.getLsbD_of_ge _ _ (by omega)
    by_cases h59 : b < 57
    · simp [h56, h59, hf, show b - 56 < 64 by omega]
    · have hmf : mid3.getLsbD (b - 56) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [h56, h59, hf, hmf]

theorem u2_merkle_hi_reconstruct (lo48 : BitVec 48) (mid10 : BitVec 8) :
    BitVec.ofNat 64 lo48.toNat ||| ((mid10.zeroExtend 64) <<< 48) = (mid10 ++ lo48).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hb, decide_true, Bool.true_and,
    BitVec.testBit_toNat]
  by_cases h48 : b < 48
  · simp [h48, show b < 56 by omega]
  · have hf : lo48.getLsbD b = false := BitVec.getLsbD_of_ge _ _ (by omega)
    by_cases h58 : b < 56
    · simp [h48, h58, hf, show b - 48 < 64 by omega]
    · have hmf : mid10.getLsbD (b - 48) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [h48, h58, hf, hmf]

/-- Fixing the top five hi bits: `pre ||| (t / 5) << W` with `pre` the low `W` bits. -/
theorem u2_hi_fix (W : Nat) (hW : W + 5 ≤ 64) (h : BitVec (W + 5)) (t : Nat) (ht : h.toNat / 2 ^ W = t / 5) :
    (h.extractLsb' 0 W).zeroExtend 64 ||| (BitVec.ofNat 64 (t / 5) <<< W) = h.zeroExtend 64 := by
  have hlt : h.toNat < 2 ^ (W + 5) := h.isLt
  have hq : t / 5 < 2 ^ 5 := by
    rw [← ht]; apply Nat.div_lt_of_lt_mul
    have h2 : 2 ^ W * 2 ^ 5 = 2 ^ (W + 5) := (pow_add 2 W 5).symm
    rw [h2]; exact hlt
  have hpre : ((h.extractLsb' 0 W).zeroExtend 64).toNat = h.toNat % 2 ^ W := by
    rw [u2_zext_toNat _ (by omega), BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [bv_or_shift_eq_add_bv _ _ W (by rw [hpre]; exact Nat.mod_lt _ (by positivity)) (by omega)
    (by
      rw [bv_ofNat_toNat_of_lt (lt_trans hq (by decide))]
      have : t / 5 * 2 ^ W < 2 ^ 5 * 2 ^ W := Nat.mul_lt_mul_of_pos_right hq (by positivity)
      rw [← pow_add] at this; exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hdm : h.toNat % 2 ^ W + h.toNat / 2 ^ W * 2 ^ W = h.toNat := by
    rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have h64 : h.toNat < 2 ^ 64 := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hW)
  apply BitVec.eq_of_toNat_eq
  rw [hpre, bv_ofNat_toNat_of_lt (lt_trans hq (by decide)), u2_zext_toNat _ hW, ← ht, hdm,
    bv_ofNat_toNat_of_lt h64]

theorem u2_topC_split (n : NodeC) (t : Fin 155) (ht : topC n = t.val) :
    n.2.1.toNat / 2 ^ 57 = t.val / 5 ∧ n.2.2.val = t.val % 5 := by
  unfold topC at ht; have := n.2.2.isLt; omega

theorem u2_topM_split (n : NodeM) (t : Fin 155) (ht : topM n = t.val) :
    n.2.1.toNat / 2 ^ 56 = t.val / 5 ∧ n.2.2.val = t.val % 5 := by
  unfold topM at ht; have := n.2.2.isLt; omega

/-- Chain node `i` of `decodeSig raw`: low word and the low `57` hi bits. -/
theorem u2_chain_parts (raw : Bytes SIG_BYTES) (i : Fin N_CHAIN) :
    (sigChainNode (decodeSig raw) i).1 = raw.extractLsb' (120 * i.val) 64 ∧
    (sigChainNode (decodeSig raw) i).2.1.extractLsb' 0 57 =
      (u2AllMid raw).extractLsb' i.val 1 ++ raw.extractLsb' (120 * i.val + 64) 56 ∧
    topC (sigChainNode (decodeSig raw) i) = (u2Sym raw i.val).val ∧
    (sigChainNode (decodeSig raw) i).2.2 = qOf (u2Sym raw i.val) := by
  have hi := i.isLt; unfold N_CHAIN at hi
  rw [u2_chain_node]
  refine ⟨?_, ?_, topC_mkNodeC' _ _ _, rfl⟩
  · unfold mkNodeC' mkNodeC; apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [BitVec.getLsbD_extractLsb', hb, show b < 120 by omega, show 120 * i.val + b < 16200 by omega]
  · unfold mkNodeC' mkNodeC hiOf; apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h56 : b < 56
    · simp [h56, BitVec.getLsbD_extractLsb', show 64 + b < 120 by omega, show 120 * i.val + (64 + b) < 16200 by omega,
        show 120 * i.val + 64 + b = 120 * i.val + (64 + b) by omega]
    · simp [h56, BitVec.getLsbD_extractLsb', show b - 56 < 1 by omega, show i.val + (b - 56) < 135 by omega]

/-! ### Phase 3 Symbolic Blocks -/

private def u2BlkC1 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 144).take 2
private def u2BlkC2 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 147).take 3
private def u2BlkC3 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 151).take 3
private def u2BlkC4 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 155).take 8
private def u2BlkMInit : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 163).take 2
private def u2BlkChk0 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 165).take 3
private def u2BlkChk1 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 168).take 3
private def u2BlkChk2 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 171).take 3
private def u2BlkChk3 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 174).take 3
private def u2BlkChk4 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 177).take 3
private def u2BlkMU1 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 180).take 2
private def u2BlkMU2 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 183).take 3
private def u2BlkMU3 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 187).take 3
private def u2BlkMU4 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 191).take 6
private def u2BlkMC1 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 197).take 2
private def u2BlkMC2 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 200).take 3
private def u2BlkMC3 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 204).take 4
private def u2BlkMC4 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 209).take 16
private def u2BlkMNext : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 225).take 3
private def u2BlkSInit : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 228).take 3
private def u2BlkSLoop : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 231).take 14
private def u2BlkValidDone : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 245).take 2
private def u2BlkInvalidDone : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 247).take 1

shrincs_block u2SymC1 := symRun {} u2BlkC1 0x1000#64 4
shrincs_block u2SymC2 := symRun {} u2BlkC2 0x1000#64 5
shrincs_block u2SymC3 := symRun {} u2BlkC3 0x1000#64 5
shrincs_block u2SymC4 := symRun {} u2BlkC4 0x1000#64 10
shrincs_block u2SymMInit := symRun {} u2BlkMInit 0x1000#64 4
shrincs_block u2SymChk0 := symRun {} u2BlkChk0 0x1000#64 5
shrincs_block u2SymChk1 := symRun {} u2BlkChk1 0x1000#64 5
shrincs_block u2SymChk2 := symRun {} u2BlkChk2 0x1000#64 5
shrincs_block u2SymChk3 := symRun {} u2BlkChk3 0x1000#64 5
shrincs_block u2SymChk4 := symRun {} u2BlkChk4 0x1000#64 5
shrincs_block u2SymMU1 := symRun {} u2BlkMU1 0x1000#64 4
shrincs_block u2SymMU2 := symRun {} u2BlkMU2 0x1000#64 5
shrincs_block u2SymMU3 := symRun {} u2BlkMU3 0x1000#64 5
shrincs_block u2SymMU4 := symRun {} u2BlkMU4 0x1000#64 8
shrincs_block u2SymMC1 := symRun {} u2BlkMC1 0x1000#64 4
shrincs_block u2SymMC2 := symRun {} u2BlkMC2 0x1000#64 5
shrincs_block u2SymMC3 := symRun {} u2BlkMC3 0x1000#64 6
shrincs_block u2SymMC4 := symRun {} u2BlkMC4 0x1000#64 20
shrincs_block u2SymMNext := symRun {} u2BlkMNext 0x1000#64 5
shrincs_block u2SymSInit := symRun {} u2BlkSInit 0x1000#64 5
shrincs_block u2SymSLoop := symRun {} u2BlkSLoop 0x1000#64 16
shrincs_block u2SymValidDone := symRun {} u2BlkValidDone 0x1000#64 4
shrincs_block u2SymInvalidDone := symRun {} u2BlkInvalidDone 0x1000#64 3

private theorem u2IndepC1 : allPcIndep u2BlkC1 = true := by decide
private theorem u2IndepC2 : allPcIndep u2BlkC2 = true := by decide
private theorem u2IndepC3 : allPcIndep u2BlkC3 = true := by decide
private theorem u2IndepC4 : allPcIndep u2BlkC4 = true := by decide
private theorem u2IndepMInit : allPcIndep u2BlkMInit = true := by decide
private theorem u2IndepChk0 : allPcIndep u2BlkChk0 = true := by decide
private theorem u2IndepChk1 : allPcIndep u2BlkChk1 = true := by decide
private theorem u2IndepChk2 : allPcIndep u2BlkChk2 = true := by decide
private theorem u2IndepChk3 : allPcIndep u2BlkChk3 = true := by decide
private theorem u2IndepChk4 : allPcIndep u2BlkChk4 = true := by decide
private theorem u2IndepMU1 : allPcIndep u2BlkMU1 = true := by decide
private theorem u2IndepMU2 : allPcIndep u2BlkMU2 = true := by decide
private theorem u2IndepMU3 : allPcIndep u2BlkMU3 = true := by decide
private theorem u2IndepMU4 : allPcIndep u2BlkMU4 = true := by decide
private theorem u2IndepMC1 : allPcIndep u2BlkMC1 = true := by decide
private theorem u2IndepMC2 : allPcIndep u2BlkMC2 = true := by decide
private theorem u2IndepMC3 : allPcIndep u2BlkMC3 = true := by decide
private theorem u2IndepMC4 : allPcIndep u2BlkMC4 = true := by decide
private theorem u2IndepMNext : allPcIndep u2BlkMNext = true := by decide
private theorem u2IndepSInit : allPcIndep u2BlkSInit = true := by decide
private theorem u2IndepSLoop : allPcIndep u2BlkSLoop = true := by decide
private theorem u2IndepValidDone : allPcIndep u2BlkValidDone = true := by decide
private theorem u2IndepInvalidDone : allPcIndep u2BlkInvalidDone = true := by decide

private theorem u2MemNilC1 : u2SymC1.res.st.mem = [] := rfl
private theorem u2MemNilC3 : u2SymC3.res.st.mem = [] := rfl
private theorem u2MemNilMInit : u2SymMInit.res.st.mem = [] := rfl
private theorem u2MemNilChk0 : u2SymChk0.res.st.mem = [] := rfl
private theorem u2MemNilChk1 : u2SymChk1.res.st.mem = [] := rfl
private theorem u2MemNilChk2 : u2SymChk2.res.st.mem = [] := rfl
private theorem u2MemNilChk3 : u2SymChk3.res.st.mem = [] := rfl
private theorem u2MemNilChk4 : u2SymChk4.res.st.mem = [] := rfl
private theorem u2MemNilMU1 : u2SymMU1.res.st.mem = [] := rfl
private theorem u2MemNilMU3 : u2SymMU3.res.st.mem = [] := rfl
private theorem u2MemNilMC1 : u2SymMC1.res.st.mem = [] := rfl
private theorem u2MemNilMNext : u2SymMNext.res.st.mem = [] := rfl
private theorem u2MemNilSInit : u2SymSInit.res.st.mem = [] := rfl
private theorem u2MemNilValidDone : u2SymValidDone.res.st.mem = [] := rfl
private theorem u2MemNilInvalidDone : u2SymInvalidDone.res.st.mem = [] := rfl

/-! ### `u2_chain_loop` (`[144..162]`, 135 chain nodes; hi slot without the top 5 bits) -/

private theorem u2_chain_loop (raw : Bytes SIG_BYTES) :
    ∀ (rem i : Nat) (_hi : i + rem = N_CHAIN) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 144) →
      readBuffer s 80 SIG_BYTES = raw →
      MidBuf112Holds s (u2AllMid raw) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) →
      s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = BitVec.ofNat 64 N_CHAIN →
      s.getReg .x20 = BitVec.ofNat 64 i →
      ∃ t,
        Steps verifyImage s (155 * rem) (155 * rem) t ∧
        t.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 163) ∧
        t.getReg .x8 = BitVec.ofNat 64 (80 + 2025) ∧
        t.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * N_CHAIN) ∧
        t.getReg .x20 = 135#64 ∧
        (∀ k : Fin N_CHAIN, i ≤ k.val →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val)) = (sigChainNode (decodeSig raw) k).1 ∧
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 8)) =
            ((sigChainNode (decodeSig raw) k).2.1.extractLsb' 0 57).zeroExtend 64) ∧
        (∀ k : Fin N_NODES,
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
            s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16))) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29] s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * N_CHAIN)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hraw hmid h8 h9 h18 h19 h20
    have hi_lt : i < N_CHAIN := by omega
    have hi136 : i < 135 := hi_lt
    -- [144..145] + `jal load_le_bytes(8)` [141]
    have hst1 := symRun_reloc u2SymC1 u2IndepC1 (u2Sub 144 2 u2BlkC1 rfl (by decide)) s hpc
      (by simp [Result.obligs, u2SymC1.res, Oblig.all])
    set s1 := u2SymC1.res.st.toState s (u2SymC1.res.pc.eval s + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 144)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 146) := by
      rw [hs1, SymState.toState_pc]; simp only [u2SymC1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x10, .x11] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil u2MemNilC1 s _
    have hfJ1 : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3756)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 146 0x954ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ1 := Steps.of_jal_ra hfJ1
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3756))) with hs2
    have hs2_pc : s2.pc = 0x167c#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_U2_BASE + BitVec.ofNat 64 (4 * 147) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s3, hstL1, hs3_pc, hs3_10, hregL1, hmemL1⟩ :=
      loadLeBytes_spec codeAt_VF_load_le_bytes s2 hs2_pc (BitVec.ofNat 64 (80 + 15 * i)) 8
        (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp only [u2SymC1.res, RegFile.get, E.eval, h8])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp only [u2SymC1.res, RegFile.get, E.eval])
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 147) := by rw [hs3_pc]; decide
    have hmem03 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hmemL1, hs2, jal_getMem, hmem1]
    have hs3_lo : s3.getReg .x10 = raw.extractLsb' (120 * i) 64 := by
      rw [hs3_10]
      have hrb : readBuffer s2 (BitVec.ofNat 64 (80 + 15 * i)).toNat 8 = readBuffer s (80 + 15 * i) 8 := by
        rw [bv_ofNat_toNat_of_lt (by omega)]
        apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold MachineState.getByte; rw [hs2, jal_getMem, hmem1]
      rw [hrb, u2_readBuffer_slice_eq s 80 (15 * i) 8 SIG_BYTES (by unfold SIG_BYTES; omega), hraw]
      have hex : raw.extractLsb' (8 * (15 * i)) (8 * 8) = raw.extractLsb' (120 * i) 64 := by
        exact congrArg (raw.extractLsb' · 64) (by omega)
      rw [hex]; apply BitVec.eq_of_toNat_eq; simp
    -- [147..149] + `jal load_le_bytes(7)` [145]
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) := by
      rw [hregL1 .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x8 (by decide), h8]
    have hs3_9 : s3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * i) := by
      rw [hregL1 .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x9 (by decide), h9]
    have hobl2 : u2SymC2.res.obligs s3 := by
      simp only [Result.obligs, u2SymC2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_9, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst2 := symRun_reloc u2SymC2 u2IndepC2 (u2Sub 147 3 u2BlkC2 rfl (by decide)) s3 hs3_pc' hobl2
    set s4 := u2SymC2.res.st.toState s3 (u2SymC2.res.pc.eval s3 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 147)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 150) := by
      rw [hs4, SymState.toState_pc]; simp only [u2SymC2.res, E.eval]; decide
    have hreg2 : RegsPreserved [.x10, .x11] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmem2 : MemEqOutside [(ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * i + 8)] s3 s4 := by
      rw [hs4]; apply SymState.memEqOutside s3 _
      intro kv hkv a ha
      have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * i + 8) (by simp)
      simp only [u2SymC2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hs3_9, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs4_lo : s4.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i)) = raw.extractLsb' (120 * i) 64 := by
      rw [hs4, SymState.toState_getMem]; simp only [u2SymC2.res, memEval, Addr.eval, E.eval, hs3_9, BitVec.add_zero, ↓reduceIte, hs3_lo]
    have hfJ2 : fetch verifyImage s4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3772)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 150 0x944ff0ef#32 rfl s4 hs4_pc]; rfl
    have hstJ2 := Steps.of_jal_ra hfJ2
    set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3772))) with hs5
    have hs5_pc : s5.pc = 0x167c#64 := by change s4.pc + _ = _; rw [hs4_pc]; decide
    have hs5_ra : s5.getReg .x1 = VF_U2_BASE + BitVec.ofNat 64 (4 * 151) := by rw [hs5, jal_getReg_x1, hs4_pc]; decide
    obtain ⟨s6, hstL2, hs6_pc, hs6_10, hregL2, hmemL2⟩ :=
      loadLeBytes_spec codeAt_VF_load_le_bytes s5 hs5_pc (BitVec.ofNat 64 (80 + 15 * i + 8)) 7
        (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
            simp only [u2SymC2.res, RegFile.get, E.eval, BinOp.eval, hs3_8]
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
            simp only [u2SymC2.res, RegFile.get, E.eval])
    rw [hs5_ra] at hs6_pc
    have hs6_pc' : s6.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 151) := by rw [hs6_pc]; decide
    have hs6_hi56 : s6.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (120 * i + 64) 56).toNat := by
      rw [hs6_10]
      have hrb : readBuffer s5 (BitVec.ofNat 64 (80 + 15 * i + 8)).toNat 7 = readBuffer s (80 + (15 * i + 8)) 7 := by
        rw [bv_ofNat_toNat_of_lt (by omega), show 80 + 15 * i + 8 = 80 + (15 * i + 8) by omega]
        apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        have hb : s5.getByte (BitVec.ofNat 64 (80 + (15 * i + 8) + k)) = s.getByte (BitVec.ofNat 64 (80 + (15 * i + 8) + k)) := by
          have h1 : s5.getByte (BitVec.ofNat 64 (80 + (15 * i + 8) + k)) = s4.getByte (BitVec.ofNat 64 (80 + (15 * i + 8) + k)) := by
            unfold MachineState.getByte; rw [hs5, jal_getMem]
          rw [h1, hmem2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
            (BitVec.ofNat 64 (80 + (15 * i + 8) + k)) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)]
          unfold MachineState.getByte; rw [hmem03]
        rw [hb]
      rw [hrb, u2_readBuffer_slice_eq s 80 (15 * i + 8) 7 SIG_BYTES (by unfold SIG_BYTES; omega), hraw]
      exact congrArg (fun x => BitVec.ofNat 64 (raw.extractLsb' x 56).toNat) (by omega : 8 * (15 * i + 8) = 120 * i + 64)
    -- [151..153] + `jal bit_get(1)` [149]
    have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 i := by
      rw [hregL2 .x20 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x20 (by decide),
        hregL1 .x20 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x20 (by decide), h20]
    have hst3 := symRun_reloc u2SymC3 u2IndepC3 (u2Sub 151 3 u2BlkC3 rfl (by decide)) s6 hs6_pc'
      (by simp [Result.obligs, u2SymC3.res, Oblig.all])
    set s7 := u2SymC3.res.st.toState s6 (u2SymC3.res.pc.eval s6 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 151)) - 0x1000#64)) with hs7
    have hs7_pc : s7.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 154) := by
      rw [hs7, SymState.toState_pc]; simp only [u2SymC3.res, E.eval]; decide
    have hreg3 : RegsPreserved [.x10, .x11, .x21] s6 s7 := SymState.regsPreserved (by decide) s6 _
    have hmem3 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil u2MemNilC3 s6 _
    have hfJ3 : fetch verifyImage s7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3872)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 154 0x8e0ff0ef#32 rfl s7 hs7_pc]; rfl
    have hstJ3 := Steps.of_jal_ra hfJ3
    set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3872))) with hs8
    have hs8_pc : s8.pc = 0x1628#64 := by change s7.pc + _ = _; rw [hs7_pc]; decide
    have hs8_ra : s8.getReg .x1 = VF_U2_BASE + BitVec.ofNat 64 (4 * 155) := by rw [hs8, jal_getReg_x1, hs7_pc]; decide
    have hmid8 : MidBuf112Holds s8 (u2AllMid raw) := fun k hk => by
      have h1 : s8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s4.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hs8, jal_getMem, hmem3, hmemL2, hs5, jal_getMem]
      rw [h1, hmem2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
        (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          simp only [ADDR_MIDBUF, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      have h2 : s3.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hmem03]
      rw [h2]; exact hmid k hk
    obtain ⟨s9, hstBG, hs9_pc, hs9_10, hregBG, hmemBG⟩ :=
      u2_bitGet112 s8 hs8_pc (u2AllMid raw) hmid8 i 1 (by omega) (by decide) (by decide)
        (by rw [hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
            simp only [u2SymC3.res, RegFile.get, E.eval, hs6_20])
        (by rw [hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
            simp only [u2SymC3.res, RegFile.get, E.eval])
    rw [hs8_ra] at hs9_pc
    have hs9_pc' : s9.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 155) := by rw [hs9_pc]; decide
    -- [155..162]: combine hi, store `8(s1)`, bump pointers & branch
    have hs9_8 : s9.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) := by
      rw [hregBG .x8 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hreg3 .x8 (by decide),
        hregL2 .x8 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x8 (by decide), hs3_8]
    have hs9_9 : s9.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * i) := by
      rw [hregBG .x9 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hreg3 .x9 (by decide),
        hregL2 .x9 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x9 (by decide), hs3_9]
    have hs9_18 : s9.getReg .x18 = BitVec.ofNat 64 i := by
      rw [hregBG .x18 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hreg3 .x18 (by decide),
        hregL2 .x18 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x18 (by decide),
        hregL1 .x18 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x18 (by decide), h18]
    have hs9_19 : s9.getReg .x19 = BitVec.ofNat 64 N_CHAIN := by
      rw [hregBG .x19 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hreg3 .x19 (by decide),
        hregL2 .x19 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x19 (by decide),
        hregL1 .x19 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x19 (by decide), h19]
    have hs9_20 : s9.getReg .x20 = BitVec.ofNat 64 i := by
      rw [hregBG .x20 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hreg3 .x20 (by decide), hs6_20]
    have hs9_21 : s9.getReg .x21 = BitVec.ofNat 64 (raw.extractLsb' (120 * i + 64) 56).toNat := by
      rw [hregBG .x21 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
      simp only [u2SymC3.res, RegFile.get, E.eval, hs6_hi56]
    have hobl4 : u2SymC4.res.obligs s9 := by
      simp only [Result.obligs, u2SymC4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9_9]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst4 := symRun_reloc u2SymC4 u2IndepC4 (u2Sub 155 8 u2BlkC4 rfl (by decide)) s9 hs9_pc' hobl4
    set s10 := u2SymC4.res.st.toState s9 (u2SymC4.res.pc.eval s9 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 155)) - 0x1000#64)) with hs10
    have hreg4 : RegsPreserved [.x8, .x9, .x10, .x18, .x20, .x21] s9 s10 := SymState.regsPreserved (by decide) s9 _
    have hmem4 : MemEqOutside [(ADDR_NARR.toNat + 32 * i + 8, ADDR_NARR.toNat + 32 * i + 16)] s9 s10 := by
      rw [hs10]; apply SymState.memEqOutside s9 _
      intro kv hkv a ha
      have h0 := ha (ADDR_NARR.toNat + 32 * i + 8, ADDR_NARR.toNat + 32 * i + 16) (by simp)
      simp only [u2SymC4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hs9_9] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hmem010 : MemEqOutside [(ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * i + 16)] s s10 := fun a ha => by
      have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * i + 16) (by simp)
      rw [hmem4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
        hmemBG, hs8, jal_getMem, hmem3, hmemL2, hs5, jal_getMem,
        hmem2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmem03]
    have hq_pres : ∀ k : Fin N_NODES,
        s10.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
          s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) := fun k =>
      hmem010 _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng
        have := k.isLt; unfold N_NODES at this
        simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hreg010 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29] s s10 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hreg4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregBG r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs8, jal_getReg_ne _ _ _ hr1,
        hreg3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs5, jal_getReg_ne _ _ _ hr1,
        hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs2, jal_getReg_ne _ _ _ hr1,
        hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    obtain ⟨hcp_lo, hcp_hi, -, -⟩ := u2_chain_parts raw ⟨i, hi_lt⟩
    have hs10_node :
        s10.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i)) = (sigChainNode (decodeSig raw) ⟨i, hi_lt⟩).1 ∧
        s10.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i + 8)) =
          ((sigChainNode (decodeSig raw) ⟨i, hi_lt⟩).2.1.extractLsb' 0 57).zeroExtend 64 := by
      constructor
      · rw [hmem4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega),
          hmemBG, hs8, jal_getMem, hmem3, hmemL2, hs5, jal_getMem, hs4_lo, hcp_lo]
      · rw [hs10, SymState.toState_getMem]
        simp only [u2SymC4.res, memEval, Addr.eval, E.eval, BinOp.eval, hs9_9, hs9_21, hs9_10,
          show (56#64 : Word).toNat % 64 = 56 from rfl]
        have ha : ADDR_NARR + BitVec.ofNat 64 (32 * i + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * i) + 8#64 := by
          apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
        rw [ha, if_pos rfl, u2_chain_hi_reconstruct, hcp_hi]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 N_CHAIN) = decide (i + 1 < N_CHAIN) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by decide)]
    have hst010 : Steps verifyImage s 155 155 s10 :=
      Steps.of_eq (((((((((hst1.trans hstJ1).trans hstL1).trans hst2).trans hstJ2).trans hstL2).trans hst3).trans hstJ3).trans hstBG).trans hst4)
        (by simp only [u2SymC1.res, u2SymC2.res, u2SymC3.res, u2SymC4.res])
        (by simp only [u2SymC1.res, u2SymC2.res, u2SymC3.res, u2SymC4.res])
    have hs10_8 : s10.getReg .x8 = BitVec.ofNat 64 (80 + 15 * (i + 1)) := by
      rw [hs10, SymState.toState_getReg]; simp only [u2SymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_8]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hs10_9 : s10.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (i + 1)) := by
      rw [hs10, SymState.toState_getReg]; simp only [u2SymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_9]
      apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
    have hs10_20 : s10.getReg .x20 = BitVec.ofNat 64 (i + 1) := by
      rw [hs10, SymState.toState_getReg]; simp only [u2SymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_20]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    cases m with
    | zero =>
      have hi1 : i + 1 = N_CHAIN := by omega
      have hs10_pc : s10.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 163) := by
        rw [hs10, SymState.toState_pc]; simp only [u2SymC4.res, E.eval, BinOp.eval, CmpOp.eval,
          hs9_18, hs9_19, hcmp, show ¬ (i + 1 < N_CHAIN) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s10, by simpa using hst010, hs10_pc,
        by rw [hs10_8, hi1]; rfl, by rw [hs10_9, hi1], by rw [hs10_20, hi1], ?_, hq_pres, hreg010, ?_⟩
      · intro k hk
        have hkeq : k = ⟨i, hi_lt⟩ := Fin.ext (by have := k.isLt; unfold N_CHAIN at this hi; dsimp; omega)
        subst hkeq; exact hs10_node
      · exact hmem010.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * N_CHAIN) (by simp); omega)
    | succ m' =>
      have hs10_pc : s10.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 144) := by
        rw [hs10, SymState.toState_pc]; simp only [u2SymC4.res, E.eval, BinOp.eval, CmpOp.eval,
          hs9_18, hs9_19, hcmp, show i + 1 < N_CHAIN by omega, decide_true, ↓reduceIte]
        decide
      have hraw10 : readBuffer s10 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [hmem010.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
          (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
            simp only [ADDR_NARR, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)]
      have hmid10 : MidBuf112Holds s10 (u2AllMid raw) := fun k hk => by
        rw [hmem010.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
          (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            simp only [ADDR_MIDBUF, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
        exact hmid k hk
      obtain ⟨t, hstT, htpc, ht8, ht9, ht20, htnodes, htq, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s10 hs10_pc hraw10 hmid10 hs10_8 hs10_9
          (by rw [hs10, SymState.toState_getReg]; simp only [u2SymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_18, bv_ofNat_add])
          (by rw [hreg4 .x19 (by decide), hs9_19]) hs10_20
      refine ⟨t, Steps.of_eq (hst010.trans hstT) (by omega) (by omega), htpc, ht8, ht9, ht20, ?_,
        fun k => (htq k).trans (hq_pres k), hreg010.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        by_cases hgt : i + 1 ≤ k.val
        · exact htnodes k hgt
        · have hkeq : k = ⟨i, hi_lt⟩ := Fin.ext (by dsimp; omega)
          subst hkeq
          constructor
          · rw [hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega)]
            exact hs10_node.1
          · rw [hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega)]
            exact hs10_node.2
      · refine (hmem010.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * N_CHAIN) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * N_CHAIN) (by simp); omega

/-! ### Merkle Node Restatements -/

private theorem u2_nest {n : Nat} (v : BitVec n) (a b c d : Nat) (h : c + d ≤ b) :
    (v.extractLsb' a b).extractLsb' c d = v.extractLsb' (a + c) d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', hi, show c + i < b by omega, Nat.add_assoc]

theorem u2_merkle_uncarried (raw : Bytes SIG_BYTES) (j : Fin N_MERKLE) (hcp : u2CarryP j.val = 0) :
    (sigMerkleNode (decodeSig raw) j).1 = raw.extractLsb' (8 * u2ByteOff j.val) 64 ∧
    (sigMerkleNode (decodeSig raw) j).2.1.extractLsb' 0 56 =
      (u2AllMid raw).extractLsb' (u2BitOff j.val) 8 ++ raw.extractLsb' (8 * (u2ByteOff j.val + 8)) 48 := by
  have hj := j.isLt; unfold N_MERKLE at hj
  have hneq : j.val ≠ 5 ∧ j.val ≠ 15 ∧ j.val ≠ 25 ∧ j.val ≠ 34 ∧ j.val ≠ 41 := by
    unfold u2CarryP at hcp; split_ifs at hcp <;> omega
  have hmk : ∀ (loBase midBase bOff mOff : Nat) (t : Fin 155),
      loBase + 112 ≤ 4624 → midBase + 8 ≤ 340 →
      16200 + loBase = 8 * bOff → 135 + midBase = mOff →
      (mkNodeM' ((raw.extractLsb' 16200 4624).extractLsb' loBase 112)
               (((u2AllMid raw).extractLsb' 135 340).extractLsb' midBase 8) t).1 =
        raw.extractLsb' (8 * bOff) 64 ∧
      (mkNodeM' ((raw.extractLsb' 16200 4624).extractLsb' loBase 112)
               (((u2AllMid raw).extractLsb' 135 340).extractLsb' midBase 8) t).2.1.extractLsb' 0 56 =
        (u2AllMid raw).extractLsb' mOff 8 ++ raw.extractLsb' (8 * (bOff + 8)) 48 := by
    intro loBase midBase bOff mOff t hlo hmid hloEq hmidEq
    unfold mkNodeM' mkNodeM hiOf; dsimp only
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.getLsbD_extractLsb', hb, show b < 112 by omega, show loBase + b < 4624 by omega,
        show 16200 + (loBase + b) = 8 * bOff + b by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and, Nat.zero_add]
      by_cases h48 : b < 48
      · simp [h48, BitVec.getLsbD_extractLsb', show 64 + b < 112 by omega, show loBase + (64 + b) < 4624 by omega,
          show 16200 + (loBase + (64 + b)) = 8 * (bOff + 8) + b by omega]
      · simp [h48, BitVec.getLsbD_extractLsb', show b - 48 < 8 by omega, show midBase + (b - 48) < 340 by omega,
          show 135 + (midBase + (b - 48)) = mOff + (b - 48) by omega]
  rw [u2_merkle_node]; unfold decodeMerkleNode u2ByteOff u2BitOff
  by_cases h0 : j.val < 5
  · simp only [h0, ↓reduceDIte]
    rw [u2_nest _ 0 560 _ 112 (by omega), u2_nest _ 0 40 _ 8 (by omega), Nat.zero_add, Nat.zero_add]
    exact hmk _ _ _ _ _ (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
  · by_cases h2 : j.val < 15
    · simp only [h0, hneq.1, h2, ↓reduceDIte]
      rw [u2_nest _ 656 1008 _ 112 (by omega), u2_nest _ 49 72 _ 8 (by omega)]
      exact hmk _ _ _ _ _ (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    · by_cases h4 : j.val < 25
      · simp only [h0, hneq.1, h2, hneq.2.1, h4, ↓reduceDIte]
        rw [u2_nest _ 1760 1008 _ 112 (by omega), u2_nest _ 130 72 _ 8 (by omega)]
        exact hmk _ _ _ _ _ (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      · by_cases h6 : j.val < 34
        · simp only [h0, hneq.1, h2, hneq.2.1, h4, hneq.2.2.1, h6, ↓reduceDIte]
          rw [u2_nest _ 2864 896 _ 112 (by omega), u2_nest _ 211 64 _ 8 (by omega)]
          exact hmk _ _ _ _ _ (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
        · simp only [h0, hneq.1, h2, hneq.2.1, h4, hneq.2.2.1, h6, hneq.2.2.2.1, show j.val < 41 by omega, ↓reduceDIte]
          rw [u2_nest _ 3856 672 _ 112 (by omega), u2_nest _ 284 48 _ 8 (by omega)]
          exact hmk _ _ _ _ _ (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)

theorem u2_merkle_carried (raw : Bytes SIG_BYTES) (j : Fin N_MERKLE) (hcp : u2CarryP j.val ≠ 0) :
    sigMerkleNode (decodeSig raw) j =
      mkCarried' (u2CarryP j.val) (raw.extractLsb' (8 * u2ByteOff j.val) 96)
        ((u2AllMid raw).extractLsb' (u2BitOff j.val) (24 - u2CarryP j.val)) (u2Sym raw (N_CHAIN + j.val)) := by
  have hcases : j.val = 5 ∨ j.val = 15 ∨ j.val = 25 ∨ j.val = 34 ∨ j.val = 41 := by
    unfold u2CarryP at hcp; split_ifs at hcp <;> omega
  rw [u2_merkle_node]
  rcases hcases with h5 | h15 | h25 | h34 | h41
  · have hj : j = ⟨5, by decide⟩ := Fin.ext h5; subst hj
    unfold decodeMerkleNode
    simp only [show ¬ (5 < 5) by decide, ↓reduceDIte]
    rw [u2_nest _ 16200 4624 560 96 (by decide), u2_nest _ 135 340 40 9 (by decide)]; rfl
  · have hj : j = ⟨15, by decide⟩ := Fin.ext h15; subst hj
    unfold decodeMerkleNode
    simp only [show ¬ (15 < 5) by decide, show ¬ (15 = 5) by decide, show ¬ (15 < 15) by decide, ↓reduceDIte]
    rw [u2_nest _ 16200 4624 1664 96 (by decide), u2_nest _ 135 340 121 9 (by decide)]; rfl
  · have hj : j = ⟨25, by decide⟩ := Fin.ext h25; subst hj
    unfold decodeMerkleNode
    simp only [show ¬ (25 < 5) by decide, show ¬ (25 = 5) by decide, show ¬ (25 < 15) by decide,
      show ¬ (25 = 15) by decide, show ¬ (25 < 25) by decide, ↓reduceDIte]
    rw [u2_nest _ 16200 4624 2768 96 (by decide), u2_nest _ 135 340 202 9 (by decide)]; rfl
  · have hj : j = ⟨34, by decide⟩ := Fin.ext h34; subst hj
    unfold decodeMerkleNode
    simp only [show ¬ (34 < 5) by decide, show ¬ (34 = 5) by decide, show ¬ (34 < 15) by decide,
      show ¬ (34 = 15) by decide, show ¬ (34 < 25) by decide, show ¬ (34 = 25) by decide,
      show ¬ (34 < 34) by decide, ↓reduceDIte]
    rw [u2_nest _ 16200 4624 3760 96 (by decide), u2_nest _ 135 340 275 9 (by decide)]; rfl
  · have hj : j = ⟨41, by decide⟩ := Fin.ext h41; subst hj
    unfold decodeMerkleNode
    simp only [show ¬ (41 < 5) by decide, show ¬ (41 = 5) by decide, show ¬ (41 < 15) by decide,
      show ¬ (41 = 15) by decide, show ¬ (41 < 25) by decide, show ¬ (41 = 25) by decide,
      show ¬ (41 < 34) by decide, show ¬ (41 = 34) by decide, show ¬ (41 < 41) by decide, ↓reduceDIte]
    rw [u2_nest _ 16200 4624 4528 96 (by decide), u2_nest _ 135 340 332 8 (by decide)]; rfl

theorem u2_merkle_top (raw : Bytes SIG_BYTES) (j : Fin N_MERKLE) :
    topM (sigMerkleNode (decodeSig raw) j) = (u2Sym raw (N_CHAIN + j.val)).val ∧
    (sigMerkleNode (decodeSig raw) j).2.2 = qOf (u2Sym raw (N_CHAIN + j.val)) := by
  rw [u2_merkle_node]
  obtain ⟨h1, h2⟩ := u2_decodeMerkleNode_q (raw.extractLsb' 16200 4624) ((u2AllMid raw).extractLsb' 135 340)
    (fun k => u2Sym raw (N_CHAIN + k.val)) j
  exact ⟨h2, h1⟩

theorem u2_carried_shift_lo (P : Nat) (hP1 : 1 ≤ P) (hP2 : P ≤ 16)
    (lo96 : BitVec 96) (full : BitVec (5 + (24 - P))) (q : Fin 5) :
    (lo96.extractLsb' 0 64) <<< P = (mkCarriedNodeM P lo96 full q).1 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold mkCarriedNodeM
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    hb, decide_true, Bool.true_and, Nat.zero_add, show b < 125 by omega, Nat.testBit_mul_two_pow,
    BitVec.testBit_toNat, BitVec.getLsbD_append]
  by_cases hlt : b < P
  · simp [hlt, show ¬ (P ≤ b) by omega]
  · simp [hlt, show P ≤ b by omega, show b - P < 64 by omega, show b - P < 96 by omega]

theorem u2_carried_shift_hi (P : Nat) (hP1 : 1 ≤ P) (hP2 : P ≤ 16)
    (lo96 : BitVec 96) (mid : BitVec (24 - P)) (t : Fin 155) (q : Fin 5) :
    ((lo96.extractLsb' 0 64 >>> (64 - P)) |||
      ((BitVec.ofNat 64 (lo96.extractLsb' 64 32).toNat ||| ((mid.zeroExtend 64) <<< 32)) <<< P)) =
      ((mkCarriedNodeM P lo96 (hiOf (24 - P) mid t) q).2.1.extractLsb' 0 56).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold mkCarriedNodeM hiOf
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    hb, decide_true, Bool.true_and, Nat.testBit_mul_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_append, Nat.zero_add]
  by_cases hlt : b < P
  · simp [hlt, show 64 - P + b < 64 by omega, show b < 56 by omega, show b < 61 by omega,
      show 64 + b < 125 by omega, show P ≤ 64 + b by omega, show 64 + b - P < 96 by omega,
      show 64 - P + b = 64 + b - P by omega] <;> (intro _; omega)
  · by_cases h58 : b < 56
    · by_cases h32 : b - P < 32
      · simp [hlt, h58, show ¬ (64 - P + b < 64) by omega, show b < 61 by omega,
          show 64 + b < 125 by omega, show P ≤ 64 + b by omega, show 64 + b - P < 96 by omega,
          show b - P < 64 by omega, h32, show 64 + (b - P) = 64 + b - P by omega]
      · simp [hlt, h58, show ¬ (64 - P + b < 64) by omega, show b < 61 by omega,
          show 64 + b < 125 by omega, show P ≤ 64 + b by omega, show ¬ (64 + b - P < 96) by omega,
          show b - P < 64 by omega, h32, show b - P - 32 < 64 by omega,
          show 64 + b - P - 96 < 24 - P by omega, show b - P - 32 = 64 + b - P - 96 by omega] <;> (intro _; omega)
    · have hmf : mid.getLsbD (b - P - 32) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hlt, h58, show ¬ (64 - P + b < 64) by omega, show ¬ (b - P < 32) by omega,
        show b - P < 64 by omega, show b - P - 32 < 64 by omega, hmf]

/-! ### `u2_merkle_dispatch` (`[165..179]`) and `u2_merkle_loop` (`[165..227]`) -/

private theorem u2_chk0 (u : MachineState) (hpc : u.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 165))
    (j : Nat) (hj : j < 42) (h18 : u.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ v, Steps verifyImage u 3 3 v ∧
      v.pc = (if j = 5 then VF_U2_BASE + BitVec.ofNat 64 (4 * 197) else VF_U2_BASE + BitVec.ofNat 64 (4 * 168)) ∧
      v.getReg .x21 = BitVec.ofNat 64 15 ∧
      RegsPreserved [.x5, .x21] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc u2SymChk0 u2IndepChk0 (u2Sub 165 3 u2BlkChk0 rfl (by decide)) u hpc
    (by simp [Result.obligs, u2SymChk0.res, Oblig.all])
  set v := u2SymChk0.res.st.toState u (u2SymChk0.res.pc.eval u + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 165)) - 0x1000#64)) with hv
  have heq : (BitVec.ofNat 64 j == (BitVec.ofNat 64 5 : Word)) = decide (j = 5) := by
    by_cases h : j = 5
    · subst h; simp
    · have hb : BitVec.ofNat 64 j ≠ (BitVec.ofNat 64 5 : Word) := fun he => h (by
        have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
      simp [h, hb]
  refine ⟨v, Steps.of_eq hst (by simp [u2SymChk0.res]) (by simp [u2SymChk0.res]), ?_, ?_,
    SymState.regsPreserved (by decide) u _, SymState.memEq_of_nil u2MemNilChk0 u _⟩
  · rw [hv, SymState.toState_pc]; simp only [u2SymChk0.res, E.eval, CmpOp.eval, h18]
    rw [show (5#64 : Word) = BitVec.ofNat 64 5 from rfl, heq]
    by_cases h : j = 5
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · rw [hv, SymState.toState_getReg]; simp [u2SymChk0.res, RegFile.get, E.eval]

private theorem u2_chk1 (u : MachineState) (hpc : u.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 168))
    (j : Nat) (hj : j < 42) (h18 : u.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ v, Steps verifyImage u 3 3 v ∧
      v.pc = (if j = 15 then VF_U2_BASE + BitVec.ofNat 64 (4 * 197) else VF_U2_BASE + BitVec.ofNat 64 (4 * 171)) ∧
      v.getReg .x21 = BitVec.ofNat 64 15 ∧
      RegsPreserved [.x5, .x21] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc u2SymChk1 u2IndepChk1 (u2Sub 168 3 u2BlkChk1 rfl (by decide)) u hpc
    (by simp [Result.obligs, u2SymChk1.res, Oblig.all])
  set v := u2SymChk1.res.st.toState u (u2SymChk1.res.pc.eval u + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 168)) - 0x1000#64)) with hv
  have heq : (BitVec.ofNat 64 j == (BitVec.ofNat 64 15 : Word)) = decide (j = 15) := by
    by_cases h : j = 15
    · subst h; simp
    · have hb : BitVec.ofNat 64 j ≠ (BitVec.ofNat 64 15 : Word) := fun he => h (by
        have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
      simp [h, hb]
  refine ⟨v, Steps.of_eq hst (by simp [u2SymChk1.res]) (by simp [u2SymChk1.res]), ?_, ?_,
    SymState.regsPreserved (by decide) u _, SymState.memEq_of_nil u2MemNilChk1 u _⟩
  · rw [hv, SymState.toState_pc]; simp only [u2SymChk1.res, E.eval, CmpOp.eval, h18]
    rw [show (15#64 : Word) = BitVec.ofNat 64 15 from rfl, heq]
    by_cases h : j = 15
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · rw [hv, SymState.toState_getReg]; simp [u2SymChk1.res, RegFile.get, E.eval]

private theorem u2_chk2 (u : MachineState) (hpc : u.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 171))
    (j : Nat) (hj : j < 42) (h18 : u.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ v, Steps verifyImage u 3 3 v ∧
      v.pc = (if j = 25 then VF_U2_BASE + BitVec.ofNat 64 (4 * 197) else VF_U2_BASE + BitVec.ofNat 64 (4 * 174)) ∧
      v.getReg .x21 = BitVec.ofNat 64 15 ∧
      RegsPreserved [.x5, .x21] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc u2SymChk2 u2IndepChk2 (u2Sub 171 3 u2BlkChk2 rfl (by decide)) u hpc
    (by simp [Result.obligs, u2SymChk2.res, Oblig.all])
  set v := u2SymChk2.res.st.toState u (u2SymChk2.res.pc.eval u + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 171)) - 0x1000#64)) with hv
  have heq : (BitVec.ofNat 64 j == (BitVec.ofNat 64 25 : Word)) = decide (j = 25) := by
    by_cases h : j = 25
    · subst h; simp
    · have hb : BitVec.ofNat 64 j ≠ (BitVec.ofNat 64 25 : Word) := fun he => h (by
        have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
      simp [h, hb]
  refine ⟨v, Steps.of_eq hst (by simp [u2SymChk2.res]) (by simp [u2SymChk2.res]), ?_, ?_,
    SymState.regsPreserved (by decide) u _, SymState.memEq_of_nil u2MemNilChk2 u _⟩
  · rw [hv, SymState.toState_pc]; simp only [u2SymChk2.res, E.eval, CmpOp.eval, h18]
    rw [show (25#64 : Word) = BitVec.ofNat 64 25 from rfl, heq]
    by_cases h : j = 25
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · rw [hv, SymState.toState_getReg]; simp [u2SymChk2.res, RegFile.get, E.eval]

private theorem u2_chk3 (u : MachineState) (hpc : u.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 174))
    (j : Nat) (hj : j < 42) (h18 : u.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ v, Steps verifyImage u 3 3 v ∧
      v.pc = (if j = 34 then VF_U2_BASE + BitVec.ofNat 64 (4 * 197) else VF_U2_BASE + BitVec.ofNat 64 (4 * 177)) ∧
      v.getReg .x21 = BitVec.ofNat 64 15 ∧
      RegsPreserved [.x5, .x21] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc u2SymChk3 u2IndepChk3 (u2Sub 174 3 u2BlkChk3 rfl (by decide)) u hpc
    (by simp [Result.obligs, u2SymChk3.res, Oblig.all])
  set v := u2SymChk3.res.st.toState u (u2SymChk3.res.pc.eval u + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 174)) - 0x1000#64)) with hv
  have heq : (BitVec.ofNat 64 j == (BitVec.ofNat 64 34 : Word)) = decide (j = 34) := by
    by_cases h : j = 34
    · subst h; simp
    · have hb : BitVec.ofNat 64 j ≠ (BitVec.ofNat 64 34 : Word) := fun he => h (by
        have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
      simp [h, hb]
  refine ⟨v, Steps.of_eq hst (by simp [u2SymChk3.res]) (by simp [u2SymChk3.res]), ?_, ?_,
    SymState.regsPreserved (by decide) u _, SymState.memEq_of_nil u2MemNilChk3 u _⟩
  · rw [hv, SymState.toState_pc]; simp only [u2SymChk3.res, E.eval, CmpOp.eval, h18]
    rw [show (34#64 : Word) = BitVec.ofNat 64 34 from rfl, heq]
    by_cases h : j = 34
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · rw [hv, SymState.toState_getReg]; simp [u2SymChk3.res, RegFile.get, E.eval]

private theorem u2_chk4 (u : MachineState) (hpc : u.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 177))
    (j : Nat) (hj : j < 42) (h18 : u.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ v, Steps verifyImage u 3 3 v ∧
      v.pc = (if j = 41 then VF_U2_BASE + BitVec.ofNat 64 (4 * 197) else VF_U2_BASE + BitVec.ofNat 64 (4 * 180)) ∧
      v.getReg .x21 = BitVec.ofNat 64 16 ∧
      RegsPreserved [.x5, .x21] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc u2SymChk4 u2IndepChk4 (u2Sub 177 3 u2BlkChk4 rfl (by decide)) u hpc
    (by simp [Result.obligs, u2SymChk4.res, Oblig.all])
  set v := u2SymChk4.res.st.toState u (u2SymChk4.res.pc.eval u + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 177)) - 0x1000#64)) with hv
  have heq : (BitVec.ofNat 64 j == (BitVec.ofNat 64 41 : Word)) = decide (j = 41) := by
    by_cases h : j = 41
    · subst h; simp
    · have hb : BitVec.ofNat 64 j ≠ (BitVec.ofNat 64 41 : Word) := fun he => h (by
        have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
      simp [h, hb]
  refine ⟨v, Steps.of_eq hst (by simp [u2SymChk4.res]) (by simp [u2SymChk4.res]), ?_, ?_,
    SymState.regsPreserved (by decide) u _, SymState.memEq_of_nil u2MemNilChk4 u _⟩
  · rw [hv, SymState.toState_pc]; simp only [u2SymChk4.res, E.eval, CmpOp.eval, h18]
    rw [show (41#64 : Word) = BitVec.ofNat 64 41 from rfl, heq]
    by_cases h : j = 41
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · rw [hv, SymState.toState_getReg]; simp [u2SymChk4.res, RegFile.get, E.eval]

private theorem u2_merkle_dispatch (j : Nat) (hj : j < N_MERKLE) (s : MachineState)
    (hpc : s.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 165))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ st t,
      st ≤ 15 ∧
      Steps verifyImage s st st t ∧
      t.pc = (if u2CarryP j = 0 then VF_U2_BASE + BitVec.ofNat 64 (4 * 180)
              else VF_U2_BASE + BitVec.ofNat 64 (4 * 197)) ∧
      (u2CarryP j ≠ 0 → t.getReg .x21 = BitVec.ofNat 64 (u2CarryP j)) ∧
      RegsPreserved [.x5, .x21] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hj42 : j < 42 := hj
  have hsub : ∀ {u v : MachineState}, RegsPreserved [.x5, .x21] u v → v.getReg .x18 = u.getReg .x18 :=
    fun h => h .x18 (by decide)
  have htr : ∀ {u v w : MachineState}, RegsPreserved [.x5, .x21] u v → RegsPreserved [.x5, .x21] v w →
      RegsPreserved [.x5, .x21] u w := fun h1 h2 => h1.trans h2 (fun _ h => h) (fun _ h => h)
  obtain ⟨v0, hst0, hpc0, h21_0, hreg0, hmem0⟩ := u2_chk0 s hpc j hj42 h18
  by_cases h5 : j = 5
  · subst h5
    exact ⟨3, v0, by decide, hst0, by rw [hpc0]; decide, fun _ => by rw [h21_0]; decide, hreg0, hmem0⟩
  rw [if_neg h5] at hpc0
  obtain ⟨v1, hst1, hpc1, h21_1, hreg1, hmem1⟩ := u2_chk1 v0 hpc0 j hj42 (by rw [hsub hreg0, h18])
  by_cases h15 : j = 15
  · subst h15
    exact ⟨6, v1, by decide, hst0.trans hst1, by rw [hpc1]; decide, fun _ => by rw [h21_1]; decide,
      htr hreg0 hreg1, fun a => (hmem1 a).trans (hmem0 a)⟩
  rw [if_neg h15] at hpc1
  obtain ⟨v2, hst2, hpc2, h21_2, hreg2, hmem2⟩ := u2_chk2 v1 hpc1 j hj42 (by rw [hsub hreg1, hsub hreg0, h18])
  by_cases h25 : j = 25
  · subst h25
    exact ⟨9, v2, by decide, (hst0.trans hst1).trans hst2, by rw [hpc2]; decide, fun _ => by rw [h21_2]; decide,
      htr (htr hreg0 hreg1) hreg2, fun a => ((hmem2 a).trans (hmem1 a)).trans (hmem0 a)⟩
  rw [if_neg h25] at hpc2
  obtain ⟨v3, hst3, hpc3, h21_3, hreg3, hmem3⟩ := u2_chk3 v2 hpc2 j hj42 (by rw [hsub hreg2, hsub hreg1, hsub hreg0, h18])
  by_cases h34 : j = 34
  · subst h34
    exact ⟨12, v3, by decide, ((hst0.trans hst1).trans hst2).trans hst3, by rw [hpc3]; decide, fun _ => by rw [h21_3]; decide,
      htr (htr (htr hreg0 hreg1) hreg2) hreg3, fun a => (((hmem3 a).trans (hmem2 a)).trans (hmem1 a)).trans (hmem0 a)⟩
  rw [if_neg h34] at hpc3
  obtain ⟨v4, hst4, hpc4, h21_4, hreg4, hmem4⟩ := u2_chk4 v3 hpc3 j hj42 (by rw [hsub hreg3, hsub hreg2, hsub hreg1, hsub hreg0, h18])
  have hall := (((hst0.trans hst1).trans hst2).trans hst3).trans hst4
  have hreg := htr (htr (htr (htr hreg0 hreg1) hreg2) hreg3) hreg4
  have hmem : ∀ a, v4.getMem a = s.getMem a := fun a => ((((hmem4 a).trans (hmem3 a)).trans (hmem2 a)).trans (hmem1 a)).trans (hmem0 a)
  by_cases h41 : j = 41
  · subst h41
    exact ⟨15, v4, by decide, hall, by rw [hpc4]; decide, fun _ => by rw [h21_4]; decide, hreg, hmem⟩
  · have hcp0 : u2CarryP j = 0 := by unfold u2CarryP; simp [h5, h15, h25, h34, h41]
    rw [if_neg h41] at hpc4
    exact ⟨15, v4, by decide, hall, by rw [hpc4, if_pos hcp0], fun h => absurd hcp0 h, hreg, hmem⟩

private theorem u2_merkle_loop (raw : Bytes SIG_BYTES) :
    ∀ (rem j : Nat) (_hj : j + rem = N_MERKLE) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 165) →
      s.getReg .x2 = U2_SP_FRAME →
      readBuffer s 80 SIG_BYTES = raw →
      MidBuf112Holds s (u2AllMid raw) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + u2ByteOff j) →
      s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) →
      s.getReg .x18 = BitVec.ofNat 64 j →
      s.getReg .x19 = BitVec.ofNat 64 N_MERKLE →
      s.getReg .x20 = BitVec.ofNat 64 (u2BitOff j) →
      ∃ st t,
        st ≤ 164 * rem ∧
        Steps verifyImage s st st t ∧
        t.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 228) ∧
        (∀ k : Fin N_MERKLE, j ≤ k.val →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + k.val))) = (sigMerkleNode (decodeSig raw) k).1 ∧
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + k.val) + 8)) =
            ((sigMerkleNode (decodeSig raw) k).2.1.extractLsb' 0 56).zeroExtend 64) ∧
        (∀ k : Fin N_NODES,
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
            s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16))) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES),
                      (U2_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro j hj _ s hpc h2 hraw hmid h8 h9 h18 h19 h20
    have hj_lt : j < N_MERKLE := by omega
    have hj42 : j < 42 := hj_lt
    have hbo_le := u2ByteOff_le j hj42
    have hbit_le := u2BitOff_le j hj42
    -- Dispatch `[163..179]`
    obtain ⟨stD, sD, hstD_le, hstD, hsD_pc, hsD_21, hregD, hmemD⟩ := u2_merkle_dispatch j hj_lt s hpc h18
    -- One-body step reaching `us_m_next` `[222]`
    have hbody : ∃ stB sB,
        stB ≤ 146 ∧
        Steps verifyImage sD stB stB sB ∧
        sB.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 225) ∧
        sB.getReg .x8 = BitVec.ofNat 64 (80 + u2ByteOff (j + 1)) ∧
        sB.getReg .x20 = BitVec.ofNat 64 (u2BitOff (j + 1)) ∧
        sB.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j))) = (sigMerkleNode (decodeSig raw) ⟨j, hj_lt⟩).1 ∧
        sB.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8)) =
          ((sigMerkleNode (decodeSig raw) ⟨j, hj_lt⟩).2.1.extractLsb' 0 56).zeroExtend 64 ∧
        (∀ k : Fin N_NODES,
          sB.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
            sD.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16))) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x20, .x21, .x28, .x29, .x30, .x31] sD sB ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                      (U2_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD sB := by
      have hsD_8 : sD.getReg .x8 = BitVec.ofNat 64 (80 + u2ByteOff j) := by rw [hregD .x8 (by decide), h8]
      have hsD_9 : sD.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by rw [hregD .x9 (by decide), h9]
      have hsD_20 : sD.getReg .x20 = BitVec.ofNat 64 (u2BitOff j) := by rw [hregD .x20 (by decide), h20]
      have hsD_2 : sD.getReg .x2 = U2_SP_FRAME := by rw [hregD .x2 (by decide), h2]
      have hrawD : readBuffer sD 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hmemD]
      have hmidD : MidBuf112Holds sD (u2AllMid raw) := fun k hk => by
        unfold MachineState.getByte; rw [hmemD]; exact hmid k hk
      by_cases hcp : u2CarryP j = 0
      · -- Uncarried branch `[180..196]`
        simp only [hcp, ↓reduceIte] at hsD_pc hbo_le hbit_le
        have hstU1 := symRun_reloc u2SymMU1 u2IndepMU1 (u2Sub 180 2 u2BlkMU1 rfl (by decide)) sD hsD_pc
          (by simp [Result.obligs, u2SymMU1.res, Oblig.all])
        set u1 := u2SymMU1.res.st.toState sD (u2SymMU1.res.pc.eval sD + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 180)) - 0x1000#64)) with hu1
        have hu1_pc : u1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 182) := by
          rw [hu1, SymState.toState_pc]; simp only [u2SymMU1.res, E.eval]; decide
        have hregU1 : RegsPreserved [.x10, .x11] sD u1 := SymState.regsPreserved (by decide) sD _
        have hmemU1 : ∀ a, u1.getMem a = sD.getMem a := SymState.memEq_of_nil u2MemNilMU1 sD _
        have hfJ1 : fetch verifyImage u1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3900)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 182 0x8c4ff0ef#32 rfl u1 hu1_pc]; rfl
        have hstJ1 := Steps.of_jal_ra hfJ1
        set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3900))) with hu2
        have hu2_pc : u2.pc = 0x167c#64 := by change u1.pc + _ = _; rw [hu1_pc]; decide
        have hu2_ra : u2.getReg .x1 = VF_U2_BASE + BitVec.ofNat 64 (4 * 183) := by rw [hu2, jal_getReg_x1, hu1_pc]; decide
        obtain ⟨u3, hstL1, hu3_pc, hu3_10, hregL1, hmemL1⟩ :=
          loadLeBytes_spec codeAt_VF_load_le_bytes u2 hu2_pc (BitVec.ofNat 64 (80 + u2ByteOff j)) 8
            (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
            (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]
                simp only [u2SymMU1.res, RegFile.get, E.eval, hsD_8])
            (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]
                simp only [u2SymMU1.res, RegFile.get, E.eval])
        rw [hu2_ra] at hu3_pc
        have hu3_pc' : u3.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 183) := by rw [hu3_pc]; decide
        have hmem03 : ∀ a, u3.getMem a = sD.getMem a := fun a => by rw [hmemL1, hu2, jal_getMem, hmemU1]
        have hu3_lo : u3.getReg .x10 = raw.extractLsb' (8 * u2ByteOff j) 64 := by
          rw [hu3_10]
          have hrb : readBuffer u2 (BitVec.ofNat 64 (80 + u2ByteOff j)).toNat 8 = readBuffer sD (80 + u2ByteOff j) 8 := by
            rw [bv_ofNat_toNat_of_lt (by omega)]
            apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hu2, jal_getMem, hmemU1]
          rw [hrb, u2_readBuffer_slice_eq sD 80 (u2ByteOff j) 8 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
          apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (BitVec.isLt _)]
        have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 (80 + u2ByteOff j) := by
          rw [hregL1 .x8 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x8 (by decide), hsD_8]
        have hu3_9 : u3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
          rw [hregL1 .x9 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x9 (by decide), hsD_9]
        have hoblU2 : u2SymMU2.res.obligs u3 := by
          simp only [Result.obligs, u2SymMU2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3_9, BitVec.add_zero]
          apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hstU2 := symRun_reloc u2SymMU2 u2IndepMU2 (u2Sub 183 3 u2BlkMU2 rfl (by decide)) u3 hu3_pc' hoblU2
        set u4 := u2SymMU2.res.st.toState u3 (u2SymMU2.res.pc.eval u3 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 183)) - 0x1000#64)) with hu4
        have hu4_pc : u4.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 186) := by
          rw [hu4, SymState.toState_pc]; simp only [u2SymMU2.res, E.eval]; decide
        have hregU2 : RegsPreserved [.x10, .x11] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmemU2 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8)] u3 u4 := by
          rw [hu4]; apply SymState.memEqOutside u3 _
          intro kv hkv a ha
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8) (by simp)
          simp only [u2SymMU2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hu3_9, BitVec.add_zero] at heq
          have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
        have hu4_lo : u4.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j))) = raw.extractLsb' (8 * u2ByteOff j) 64 := by
          rw [hu4, SymState.toState_getMem]; simp only [u2SymMU2.res, memEval, Addr.eval, E.eval, hu3_9, BitVec.add_zero, ↓reduceIte, hu3_lo]
        have hfJ2 : fetch verifyImage u4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3916)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 186 0x8b4ff0ef#32 rfl u4 hu4_pc]; rfl
        have hstJ2 := Steps.of_jal_ra hfJ2
        set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3916))) with hu5
        have hu5_pc : u5.pc = 0x167c#64 := by change u4.pc + _ = _; rw [hu4_pc]; decide
        have hu5_ra : u5.getReg .x1 = VF_U2_BASE + BitVec.ofNat 64 (4 * 187) := by rw [hu5, jal_getReg_x1, hu4_pc]; decide
        obtain ⟨u6, hstL2, hu6_pc, hu6_10, hregL2, hmemL2⟩ :=
          loadLeBytes_spec codeAt_VF_load_le_bytes u5 hu5_pc (BitVec.ofNat 64 (80 + u2ByteOff j + 8)) 6
            (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
            (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
                simp only [u2SymMU2.res, RegFile.get, E.eval, BinOp.eval, hu3_8]
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
                simp only [u2SymMU2.res, RegFile.get, E.eval])
        rw [hu5_ra] at hu6_pc
        have hu6_pc' : u6.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 187) := by rw [hu6_pc]; decide
        have hu6_hi48 : u6.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (8 * (u2ByteOff j + 8)) 48).toNat := by
          rw [hu6_10]
          have hrb : readBuffer u5 (BitVec.ofNat 64 (80 + u2ByteOff j + 8)).toNat 6 = readBuffer sD (80 + (u2ByteOff j + 8)) 6 := by
            rw [bv_ofNat_toNat_of_lt (by omega), show 80 + u2ByteOff j + 8 = 80 + (u2ByteOff j + 8) by omega]
            apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' := Finset.mem_range.mp hk
            have hb : u5.getByte (BitVec.ofNat 64 (80 + (u2ByteOff j + 8) + k)) = u4.getByte (BitVec.ofNat 64 (80 + (u2ByteOff j + 8) + k)) := by
              unfold MachineState.getByte; rw [hu5, jal_getMem]
            rw [hb, hmemU2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
              (BitVec.ofNat 64 (80 + (u2ByteOff j + 8) + k)) (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; left
                rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_ofNat]; omega)]
            unfold MachineState.getByte; rw [hmem03]
          rw [hrb, u2_readBuffer_slice_eq sD 80 (u2ByteOff j + 8) 6 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
        have hu6_20 : u6.getReg .x20 = BitVec.ofNat 64 (u2BitOff j) := by
          rw [hregL2 .x20 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hregU2 .x20 (by decide),
            hregL1 .x20 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x20 (by decide), hsD_20]
        have hstU3 := symRun_reloc u2SymMU3 u2IndepMU3 (u2Sub 187 3 u2BlkMU3 rfl (by decide)) u6 hu6_pc'
          (by simp [Result.obligs, u2SymMU3.res, Oblig.all])
        set u7 := u2SymMU3.res.st.toState u6 (u2SymMU3.res.pc.eval u6 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 187)) - 0x1000#64)) with hu7
        have hu7_pc : u7.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 190) := by
          rw [hu7, SymState.toState_pc]; simp only [u2SymMU3.res, E.eval]; decide
        have hregU3 : RegsPreserved [.x10, .x11, .x21] u6 u7 := SymState.regsPreserved (by decide) u6 _
        have hmemU3 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil u2MemNilMU3 u6 _
        have hfJ3 : fetch verifyImage u7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 4016)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 190 0x850ff0ef#32 rfl u7 hu7_pc]; rfl
        have hstJ3 := Steps.of_jal_ra hfJ3
        set u8 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 4016))) with hu8
        have hu8_pc : u8.pc = 0x1628#64 := by change u7.pc + _ = _; rw [hu7_pc]; decide
        have hu8_ra : u8.getReg .x1 = VF_U2_BASE + BitVec.ofNat 64 (4 * 191) := by rw [hu8, jal_getReg_x1, hu7_pc]; decide
        have hmid8 : MidBuf112Holds u8 (u2AllMid raw) := fun k hk => by
          have h1 : u8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = u4.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem]
          rw [h1, hmemU2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
            (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              simp only [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          unfold MachineState.getByte; rw [hmem03]; exact hmidD k hk
        obtain ⟨u9, hstBG, hu9_pc, hu9_10, hregBG, hmemBG⟩ :=
          u2_bitGet112 u8 hu8_pc (u2AllMid raw) hmid8 (u2BitOff j) 8
            (by omega) (by decide) (by decide)
            (by rw [hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]
                simp only [u2SymMU3.res, RegFile.get, E.eval, hu6_20])
            (by rw [hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]
                simp only [u2SymMU3.res, RegFile.get, E.eval])
        rw [hu8_ra] at hu9_pc
        have hu9_pc' : u9.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 191) := by rw [hu9_pc]; decide
        have hu9_mid : u9.getReg .x10 = ((u2AllMid raw).extractLsb' (u2BitOff j) 8).zeroExtend 64 := hu9_10
        have hu9_8 : u9.getReg .x8 = BitVec.ofNat 64 (80 + u2ByteOff j) := by
          rw [hregBG .x8 (by decide), hu8, jal_getReg_ne _ _ _ (by decide), hregU3 .x8 (by decide),
            hregL2 .x8 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hregU2 .x8 (by decide), hu3_8]
        have hu9_9 : u9.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
          rw [hregBG .x9 (by decide), hu8, jal_getReg_ne _ _ _ (by decide), hregU3 .x9 (by decide),
            hregL2 .x9 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hregU2 .x9 (by decide), hu3_9]
        have hu9_20 : u9.getReg .x20 = BitVec.ofNat 64 (u2BitOff j) := by
          rw [hregBG .x20 (by decide), hu8, jal_getReg_ne _ _ _ (by decide), hregU3 .x20 (by decide), hu6_20]
        have hu9_21 : u9.getReg .x21 = BitVec.ofNat 64 (raw.extractLsb' (8 * (u2ByteOff j + 8)) 48).toNat := by
          rw [hregBG .x21 (by decide), hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]
          simp only [u2SymMU3.res, RegFile.get, E.eval, hu6_hi48]
        have hoblU4 : u2SymMU4.res.obligs u9 := by
          simp only [Result.obligs, u2SymMU4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu9_9]
          apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hstU4 := symRun_reloc u2SymMU4 u2IndepMU4 (u2Sub 191 6 u2BlkMU4 rfl (by decide)) u9 hu9_pc' hoblU4
        set u10 := u2SymMU4.res.st.toState u9 (u2SymMU4.res.pc.eval u9 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 191)) - 0x1000#64)) with hu10
        have hregU4 : RegsPreserved [.x8, .x10, .x20, .x21] u9 u10 := SymState.regsPreserved (by decide) u9 _
        have hmemU4 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8, ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 16)] u9 u10 := by
          rw [hu10]; apply SymState.memEqOutside u9 _
          intro kv hkv a ha
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8, ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 16) (by simp)
          simp only [u2SymMU4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hu9_9] at heq
          have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
        have hmemAll : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                                     (U2_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD u10 := fun a ha => by
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
          rw [hmemU4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
            hmemBG, hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem,
            hmemU2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmem03]
        have hdm := u2_merkle_uncarried raw ⟨j, hj_lt⟩ hcp
        refine ⟨_, u10, by simp [u2SymMU1.res, u2SymMU2.res, u2SymMU3.res, u2SymMU4.res],
          ((((((((hstU1.trans hstJ1).trans hstL1).trans hstU2).trans hstJ2).trans hstL2).trans hstU3).trans hstJ3).trans hstBG).trans hstU4,
          by rw [hu10, SymState.toState_pc]; simp only [u2SymMU4.res, E.eval]; decide,
          ?_, ?_, ?_, ?_, ?_, ?_, hmemAll⟩
        · rw [hu10, SymState.toState_getReg]; simp only [u2SymMU4.res, RegFile.get, E.eval, BinOp.eval, hu9_8]
          rw [u2ByteOff_succ j hj42, if_pos hcp]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · rw [hu10, SymState.toState_getReg]; simp only [u2SymMU4.res, RegFile.get, E.eval, BinOp.eval, hu9_20]
          rw [u2BitOff_succ j hj42, if_pos hcp]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · rw [hmemU4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemBG, hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem, hu4_lo, hdm.1]
        · rw [hu10, SymState.toState_getMem]
          simp only [u2SymMU4.res, memEval, Addr.eval, E.eval, BinOp.eval, hu9_9, hu9_21, hu9_mid,
            show (48#64 : Word).toNat % 64 = 48 from rfl]
          have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 := by
            apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
          rw [ha, if_pos rfl, u2_merkle_hi_reconstruct, hdm.2]
        · intro k
          rw [hmemU4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemBG, hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem,
            hmemU2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmem03]
        · intro r hr
          have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
          rw [hregU4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregBG r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hu8, jal_getReg_ne _ _ _ hr1,
            hregU3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hu5, jal_getReg_ne _ _ _ hr1,
            hregU2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hu2, jal_getReg_ne _ _ _ hr1,
            hregU1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
      · -- Carried branch `[197..226]`
        simp only [hcp, ↓reduceIte] at hsD_pc hbo_le hbit_le
        set P := u2CarryP j
        have hP_rng : 11 ≤ P ∧ P ≤ 16 := by dsimp only [P] at *; unfold u2CarryP at *; split_ifs at hcp ⊢ <;> omega
        have hstC1 := symRun_reloc u2SymMC1 u2IndepMC1 (u2Sub 197 2 u2BlkMC1 rfl (by decide)) sD hsD_pc
          (by simp [Result.obligs, u2SymMC1.res, Oblig.all])
        set c1 := u2SymMC1.res.st.toState sD (u2SymMC1.res.pc.eval sD + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 197)) - 0x1000#64)) with hc1
        have hc1_pc : c1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 199) := by
          rw [hc1, SymState.toState_pc]; simp only [u2SymMC1.res, E.eval]; decide
        have hregC1 : RegsPreserved [.x10, .x11] sD c1 := SymState.regsPreserved (by decide) sD _
        have hmemC1 : ∀ a, c1.getMem a = sD.getMem a := SymState.memEq_of_nil u2MemNilMC1 sD _
        have hfJ1 : fetch verifyImage c1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3968)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 199 0x880ff0ef#32 rfl c1 hc1_pc]; rfl
        have hstJ1 := Steps.of_jal_ra hfJ1
        set c2 := (c1.setReg .x1 (c1.pc + 4#64)).setPC (c1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3968))) with hc2
        have hc2_pc : c2.pc = 0x167c#64 := by change c1.pc + _ = _; rw [hc1_pc]; decide
        have hc2_ra : c2.getReg .x1 = VF_U2_BASE + BitVec.ofNat 64 (4 * 200) := by rw [hc2, jal_getReg_x1, hc1_pc]; decide
        obtain ⟨c3, hstL1, hc3_pc, hc3_10, hregL1, hmemL1⟩ :=
          loadLeBytes_spec codeAt_VF_load_le_bytes c2 hc2_pc (BitVec.ofNat 64 (80 + u2ByteOff j)) 8
            (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
            (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]
                simp only [u2SymMC1.res, RegFile.get, E.eval, hsD_8])
            (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]
                simp only [u2SymMC1.res, RegFile.get, E.eval])
        rw [hc2_ra] at hc3_pc
        have hc3_pc' : c3.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 200) := by rw [hc3_pc]; decide
        have hmem03 : ∀ a, c3.getMem a = sD.getMem a := fun a => by rw [hmemL1, hc2, jal_getMem, hmemC1]
        have hc3_v0 : c3.getReg .x10 = raw.extractLsb' (8 * u2ByteOff j) 64 := by
          rw [hc3_10]
          have hrb : readBuffer c2 (BitVec.ofNat 64 (80 + u2ByteOff j)).toNat 8 = readBuffer sD (80 + u2ByteOff j) 8 := by
            rw [bv_ofNat_toNat_of_lt (by omega)]
            apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hc2, jal_getMem, hmemC1]
          rw [hrb, u2_readBuffer_slice_eq sD 80 (u2ByteOff j) 8 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
          apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (BitVec.isLt _)]
        have hc3_2 : c3.getReg .x2 = U2_SP_FRAME := by
          rw [hregL1 .x2 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x2 (by decide), hsD_2]
        have hc3_8 : c3.getReg .x8 = BitVec.ofNat 64 (80 + u2ByteOff j) := by
          rw [hregL1 .x8 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x8 (by decide), hsD_8]
        have hoblC2 : u2SymMC2.res.obligs c3 := by
          simp only [Result.obligs, u2SymMC2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc3_2]; decide
        have hstC2 := symRun_reloc u2SymMC2 u2IndepMC2 (u2Sub 200 3 u2BlkMC2 rfl (by decide)) c3 hc3_pc' hoblC2
        set c4 := u2SymMC2.res.st.toState c3 (u2SymMC2.res.pc.eval c3 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 200)) - 0x1000#64)) with hc4
        have hc4_pc : c4.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 203) := by
          rw [hc4, SymState.toState_pc]; simp only [u2SymMC2.res, E.eval]; decide
        have hregC2 : RegsPreserved [.x10, .x11] c3 c4 := SymState.regsPreserved (by decide) c3 _
        have hmemC2 : MemEqOutside [(U2_SP_FRAME.toNat + 56, DATA_BASE.toNat)] c3 c4 := by
          rw [hc4]; apply SymState.memEqOutside c3 _
          intro kv hkv a ha
          have h0 := ha (U2_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [u2SymMC2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hc3_2] at heq
          subst heq; revert h0; decide
        have hc4_v0 : c4.getMem (U2_SP_FRAME + 56#64) = raw.extractLsb' (8 * u2ByteOff j) 64 := by
          rw [hc4, SymState.toState_getMem]; simp only [u2SymMC2.res, memEval, Addr.eval, E.eval, hc3_2, ↓reduceIte, hc3_v0]
        have hfJ2 : fetch verifyImage c4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3984)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 203 0x870ff0ef#32 rfl c4 hc4_pc]; rfl
        have hstJ2 := Steps.of_jal_ra hfJ2
        set c5 := (c4.setReg .x1 (c4.pc + 4#64)).setPC (c4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3984))) with hc5
        have hc5_pc : c5.pc = 0x167c#64 := by change c4.pc + _ = _; rw [hc4_pc]; decide
        have hc5_ra : c5.getReg .x1 = VF_U2_BASE + BitVec.ofNat 64 (4 * 204) := by rw [hc5, jal_getReg_x1, hc4_pc]; decide
        obtain ⟨c6, hstL2, hc6_pc, hc6_10, hregL2, hmemL2⟩ :=
          loadLeBytes_spec codeAt_VF_load_le_bytes c5 hc5_pc (BitVec.ofNat 64 (80 + u2ByteOff j + 8)) 4
            (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
            (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                simp only [u2SymMC2.res, RegFile.get, E.eval, BinOp.eval, hc3_8]
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                simp only [u2SymMC2.res, RegFile.get, E.eval])
        rw [hc5_ra] at hc6_pc
        have hc6_pc' : c6.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 204) := by rw [hc6_pc]; decide
        have hc6_v1lo : c6.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (8 * (u2ByteOff j + 8)) 32).toNat := by
          rw [hc6_10]
          have hrb : readBuffer c5 (BitVec.ofNat 64 (80 + u2ByteOff j + 8)).toNat 4 = readBuffer sD (80 + (u2ByteOff j + 8)) 4 := by
            rw [bv_ofNat_toNat_of_lt (by omega), show 80 + u2ByteOff j + 8 = 80 + (u2ByteOff j + 8) by omega]
            apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' := Finset.mem_range.mp hk
            have hb : c5.getByte (BitVec.ofNat 64 (80 + (u2ByteOff j + 8) + k)) = c4.getByte (BitVec.ofNat 64 (80 + (u2ByteOff j + 8) + k)) := by
              unfold MachineState.getByte; rw [hc5, jal_getMem]
            rw [hb, hmemC2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
              (BitVec.ofNat 64 (80 + (u2ByteOff j + 8) + k)) (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; left
                rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [U2_SP_FRAME, BitVec.toNat_ofNat]; omega)]
            unfold MachineState.getByte; rw [hmem03]
          rw [hrb, u2_readBuffer_slice_eq sD 80 (u2ByteOff j + 8) 4 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
        -- [204..208] + `jal bit_get(24 - P)` [204]
        have hc6_9 : c6.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
          rw [hregL2 .x9 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x9 (by decide),
            hregL1 .x9 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x9 (by decide), hsD_9]
        have hc6_20 : c6.getReg .x20 = BitVec.ofNat 64 (u2BitOff j) := by
          rw [hregL2 .x20 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x20 (by decide),
            hregL1 .x20 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x20 (by decide), hsD_20]
        have hc6_21 : c6.getReg .x21 = BitVec.ofNat 64 P := by
          rw [hregL2 .x21 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x21 (by decide),
            hregL1 .x21 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x21 (by decide), hsD_21 hcp]
        have hoblC3 : u2SymMC3.res.obligs c6 := by
          simp only [Result.obligs, u2SymMC3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc6_9]
          apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hstC3 := symRun_reloc u2SymMC3 u2IndepMC3 (u2Sub 204 4 u2BlkMC3 rfl (by decide)) c6 hc6_pc' hoblC3
        set c7 := u2SymMC3.res.st.toState c6 (u2SymMC3.res.pc.eval c6 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 204)) - 0x1000#64)) with hc7
        have hc7_pc : c7.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 208) := by
          rw [hc7, SymState.toState_pc]; simp only [u2SymMC3.res, E.eval]; decide
        have hregC3 : RegsPreserved [.x5, .x10, .x11, .x31] c6 c7 := SymState.regsPreserved (by decide) c6 _
        have hmemC3 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8, ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 16)] c6 c7 := by
          rw [hc7]; apply SymState.memEqOutside c6 _
          intro kv hkv a ha
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8, ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 16) (by simp)
          simp only [u2SymMC3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hc6_9] at heq
          have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
        have hc7_v1lo : c7.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64) =
            BitVec.ofNat 64 (raw.extractLsb' (8 * (u2ByteOff j + 8)) 32).toNat := by
          rw [hc7, SymState.toState_getMem]; simp only [u2SymMC3.res, memEval, Addr.eval, E.eval, hc6_9, ↓reduceIte, hc6_v1lo]
        have hfJ3 : fetch verifyImage c7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 4088)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 208 0x808ff0ef#32 rfl c7 hc7_pc]; rfl
        have hstJ3 := Steps.of_jal_ra hfJ3
        set c8 := (c7.setReg .x1 (c7.pc + 4#64)).setPC (c7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 4088))) with hc8
        have hc8_pc : c8.pc = 0x1628#64 := by change c7.pc + _ = _; rw [hc7_pc]; decide
        have hc8_ra : c8.getReg .x1 = VF_U2_BASE + BitVec.ofNat 64 (4 * 209) := by rw [hc8, jal_getReg_x1, hc7_pc]; decide
        have hmid8 : MidBuf112Holds c8 (u2AllMid raw) := fun k hk => by
          have h1 : c8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = c7.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hc8, jal_getMem]
          rw [h1, hmemC3.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
            (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              simp only [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          have h2 : c6.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = c4.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hmemL2, hc5, jal_getMem]
          rw [h2, hmemC2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
            (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              simp only [ADDR_MIDBUF, U2_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          unfold MachineState.getByte; rw [hmem03]; exact hmidD k hk
        obtain ⟨c9, hstBG, hc9_pc, hc9_10, hregBG, hmemBG⟩ :=
          u2_bitGet112 c8 hc8_pc (u2AllMid raw) hmid8 (u2BitOff j) (24 - P)
            (by omega) (by omega) (by omega)
            (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]
                simp only [u2SymMC3.res, RegFile.get, E.eval, hc6_20])
            (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]
                simp only [u2SymMC3.res, RegFile.get, E.eval, BinOp.eval, hc6_21]
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega),
                  bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega)
        rw [hc8_ra] at hc9_pc
        have hc9_pc' : c9.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 209) := by rw [hc9_pc]; decide
        have hc9_mid : c9.getReg .x10 = ((u2AllMid raw).extractLsb' (u2BitOff j) (24 - P)).zeroExtend 64 := hc9_10
        -- `[215..231]`
        have hc9_2 : c9.getReg .x2 = U2_SP_FRAME := by
          rw [hregBG .x2 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x2 (by decide),
            hregL2 .x2 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x2 (by decide), hc3_2]
        have hc9_8 : c9.getReg .x8 = BitVec.ofNat 64 (80 + u2ByteOff j) := by
          rw [hregBG .x8 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x8 (by decide),
            hregL2 .x8 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x8 (by decide), hc3_8]
        have hc9_9 : c9.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
          rw [hregBG .x9 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x9 (by decide), hc6_9]
        have hc9_20 : c9.getReg .x20 = BitVec.ofNat 64 (u2BitOff j) := by
          rw [hregBG .x20 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x20 (by decide), hc6_20]
        have hc9_21 : c9.getReg .x21 = BitVec.ofNat 64 P := by
          rw [hregBG .x21 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x21 (by decide), hc6_21]
        have hc9_v0 : c9.getMem (U2_SP_FRAME + 56#64) = raw.extractLsb' (8 * u2ByteOff j) 64 := by
          rw [hmemBG, hc8, jal_getMem,
            hmemC3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [U2_SP_FRAME, ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemL2, hc5, jal_getMem, hc4_v0]
        have hc9_v1lo : c9.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64) =
            BitVec.ofNat 64 (raw.extractLsb' (8 * (u2ByteOff j + 8)) 32).toNat := by
          rw [hmemBG, hc8, jal_getMem, hc7_v1lo]
        have hoblC4 : u2SymMC4.res.obligs c9 := by
          simp only [Result.obligs, u2SymMC4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc9_2, hc9_9, BitVec.add_zero]
          repeat' apply And.intro
          all_goals first
            | decide
            | (apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
        have hstC4 := symRun_reloc u2SymMC4 u2IndepMC4 (u2Sub 209 16 u2BlkMC4 rfl (by decide)) c9 hc9_pc' hoblC4
        set c10 := u2SymMC4.res.st.toState c9 (u2SymMC4.res.pc.eval c9 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 209)) - 0x1000#64)) with hc10
        have hregC4 : RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x20, .x28, .x29, .x30, .x31] c9 c10 :=
          SymState.regsPreserved (by decide) c9 _
        have hmemC4 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1))] c9 c10 := by
          rw [hc10]; apply SymState.memEqOutside c9 _
          intro kv hkv a ha
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
          simp only [u2SymMC4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl <;>
            (intro heq; simp only [Addr.eval, E.eval, hc9_9, BitVec.add_zero] at heq
             have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
        have hmemAll : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                                     (U2_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD c10 := fun a ha => by
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
          have h1 := ha (U2_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          rw [hmemC4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
            hmemBG, hc8, jal_getMem,
            hmemC3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
            hmemL2, hc5, jal_getMem,
            hmemC2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmem03]
        have hdm := u2_merkle_carried raw ⟨j, hj_lt⟩ hcp
        set lo96 : BitVec 96 := raw.extractLsb' (8 * u2ByteOff j) 96
        set mid : BitVec (24 - P) := (u2AllMid raw).extractLsb' (u2BitOff j) (24 - P)
        have hv0_eq : raw.extractLsb' (8 * u2ByteOff j) 64 = lo96.extractLsb' 0 64 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp [lo96, BitVec.getLsbD_extractLsb', hb, show b < 96 by omega]
        have hv1lo_eq : raw.extractLsb' (8 * (u2ByteOff j + 8)) 32 = lo96.extractLsb' 64 32 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp [lo96, BitVec.getLsbD_extractLsb', hb, show 64 + b < 96 by omega,
            show 8 * u2ByteOff j + (64 + b) = 8 * (u2ByteOff j + 8) + b by omega]
        have hPmod : (BitVec.ofNat 64 P).toNat % 64 = P := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        have h64Pmod : (64#64 - BitVec.ofNat 64 P).toNat % 64 = 64 - P := by
          rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega
        refine ⟨_, c10, by simp [u2SymMC1.res, u2SymMC2.res, u2SymMC3.res, u2SymMC4.res],
          ((((((((hstC1.trans hstJ1).trans hstL1).trans hstC2).trans hstJ2).trans hstL2).trans hstC3).trans hstJ3).trans hstBG).trans hstC4,
          by rw [hc10, SymState.toState_pc]; simp only [u2SymMC4.res, E.eval]; decide,
          ?_, ?_, ?_, ?_, ?_, ?_, hmemAll⟩
        · rw [hc10, SymState.toState_getReg]; simp only [u2SymMC4.res, RegFile.get, E.eval, BinOp.eval, hc9_8]
          rw [u2ByteOff_succ j hj42, if_neg hcp]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        · rw [hc10, SymState.toState_getReg]; simp only [u2SymMC4.res, RegFile.get, E.eval, BinOp.eval, hc9_20, hc9_21]
          rw [u2BitOff_succ j hj42, if_neg hcp]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_sub]
          simp only [BitVec.toNat_ofNat]; omega
        · rw [hc10, SymState.toState_getMem]
          simp only [u2SymMC4.res, memEval, Addr.eval, E.eval, BinOp.eval, hc9_2, hc9_9, hc9_21, hc9_v0, BitVec.add_zero]
          have hne8 : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 := by
            intro heq; have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
          rw [if_neg hne8, if_pos trivial, hPmod, hv0_eq, hdm]
          exact u2_carried_shift_lo P (by omega) hP_rng.2 lo96 _ _
        · rw [hc10, SymState.toState_getMem]
          simp only [u2SymMC4.res, memEval, Addr.eval, E.eval, BinOp.eval, hc9_2, hc9_9, hc9_21, hc9_v0, hc9_v1lo, hc9_mid,
            show (32#64 : Word).toNat % 64 = 32 from rfl]
          have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 := by
            apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
          rw [ha, if_pos rfl, hPmod, h64Pmod, hv0_eq, hv1lo_eq, hdm]
          exact u2_carried_shift_hi P (by omega) hP_rng.2 lo96 mid _ _
        · intro k
          have hqne : ∀ off : Nat, (off = 0 ∨ off = 8) →
              ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + BitVec.ofNat 64 off := fun off hoff heq => by
            have hto := congrArg BitVec.toNat heq; have hk := k.isLt; unfold N_NODES at hk
            simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
          have hqne0 : ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
            have h0 := hqne 0 (by decide); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
          rw [hc10, SymState.toState_getMem]
          simp only [u2SymMC4.res, memEval, Addr.eval, E.eval, hc9_9, BitVec.add_zero]
          rw [if_neg (hqne 8 (by decide)), if_neg hqne0,
            hmemBG, hc8, jal_getMem,
            hmemC3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemL2, hc5, jal_getMem,
            hmemC2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; have := k.isLt; unfold N_NODES at this; simp [U2_SP_FRAME, ADDR_NARR, BitVec.toNat_add]; omega),
            hmem03]
        · intro r hr
          have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
          rw [hregC4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregBG r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hc8, jal_getReg_ne _ _ _ hr1,
            hregC3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hc5, jal_getReg_ne _ _ _ hr1,
            hregC2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hc2, jal_getReg_ne _ _ _ hr1,
            hregC1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    -- `us_m_next` `[227..229]`
    obtain ⟨stB, sB, hstB_le, hstB, hsB_pc, hsB_8, hsB_20, hsB_lo, hsB_hi, hsB_q, hregB, hmemB⟩ := hbody
    have hstN := symRun_reloc u2SymMNext u2IndepMNext (u2Sub 225 3 u2BlkMNext rfl (by decide)) sB hsB_pc
      (by simp [Result.obligs, u2SymMNext.res, Oblig.all])
    set sN := u2SymMNext.res.st.toState sB (u2SymMNext.res.pc.eval sB + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 225)) - 0x1000#64)) with hsN
    have hregN : RegsPreserved [.x9, .x18] sB sN := SymState.regsPreserved (by decide) sB _
    have hmemN : ∀ a, sN.getMem a = sB.getMem a := SymState.memEq_of_nil u2MemNilMNext sB _
    have hsB_9 : sB.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
      rw [hregB .x9 (by decide), hregD .x9 (by decide), h9]
    have hsB_18 : sB.getReg .x18 = BitVec.ofNat 64 j := by
      rw [hregB .x18 (by decide), hregD .x18 (by decide), h18]
    have hsB_19 : sB.getReg .x19 = BitVec.ofNat 64 N_MERKLE := by
      rw [hregB .x19 (by decide), hregD .x19 (by decide), h19]
    have hreg0N : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29, .x30, .x31] s sN :=
      ((hregD.trans hregB (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregN
        (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm))
    have hmem0N : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                                (U2_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s sN := fun a ha => by
      rw [hmemN, hmemB a ha, hmemD]
    have hq0N : ∀ k : Fin N_NODES,
        sN.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
          s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) := fun k => by
      rw [hmemN, hsB_q k, hmemD]
    have hcmp : (BitVec.ofNat 64 j + 1#64).ult (BitVec.ofNat 64 N_MERKLE) = decide (j + 1 < N_MERKLE) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    have hst0N : Steps verifyImage s (stD + stB + u2SymMNext.res.steps) (stD + stB + u2SymMNext.res.cycles) sN :=
      (hstD.trans hstB).trans hstN
    have hst0N_eq : u2SymMNext.res.steps = 3 ∧ u2SymMNext.res.cycles = 3 := ⟨rfl, rfl⟩
    cases m with
    | zero =>
      have hsN_pc : sN.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 228) := by
        rw [hsN, SymState.toState_pc]; simp only [u2SymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hsB_18, hsB_19, hcmp, show ¬ (j + 1 < N_MERKLE) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨stD + stB + 3, sN, by omega, Steps.of_eq hst0N (by omega) (by omega), hsN_pc, ?_, hq0N, hreg0N, ?_⟩
      · intro k hk
        have hkeq : k = ⟨j, hj_lt⟩ := Fin.ext (by have := k.isLt; unfold N_MERKLE at this hj; dsimp; omega)
        subst hkeq; rw [hmemN, hmemN]; exact ⟨hsB_lo, hsB_hi⟩
      · exact hmem0N.mono (fun a ha rng hrng => by
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES) (by simp)
          have h1 := ha (U2_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (unfold N_NODES N_CHAIN N_MERKLE at *; omega))
    | succ m' =>
      have hsN_pc : sN.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 165) := by
        rw [hsN, SymState.toState_pc]; simp only [u2SymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hsB_18, hsB_19, hcmp, show j + 1 < N_MERKLE by omega, decide_true, ↓reduceIte]
        decide
      have hrawN : readBuffer sN 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [hmem0N.getByte (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
            · decide)
          (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
            rcases hrng with rfl | rfl <;> (left; simp only [ADDR_NARR, N_CHAIN, U2_SP_FRAME, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega))]
      have hmidN : MidBuf112Holds sN (u2AllMid raw) := fun k hk => by
        rw [hmem0N.getByte (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
            · decide)
          (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> (left; simp only [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, U2_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
        exact hmid k hk
      obtain ⟨stT, t, hstT_le, hstT, htpc, htnodes, htq, hregT, hmemT⟩ :=
        ih (j + 1) (by omega) (by omega) sN hsN_pc (by rw [hreg0N .x2 (by decide), h2]) hrawN hmidN
          (by rw [hregN .x8 (by decide), hsB_8])
          (by rw [hsN, SymState.toState_getReg]; simp only [u2SymMNext.res, RegFile.get, E.eval, BinOp.eval, hsB_9]
              apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)
          (by rw [hsN, SymState.toState_getReg]; simp only [u2SymMNext.res, RegFile.get, E.eval, BinOp.eval, hsB_18, bv_ofNat_add])
          (by rw [hregN .x19 (by decide), hsB_19]) (by rw [hregN .x20 (by decide), hsB_20])
      refine ⟨stD + stB + 3 + stT, t, by omega,
        Steps.of_eq (hst0N.trans hstT) (by omega) (by omega), htpc, ?_,
        fun k => (htq k).trans (hq0N k), hreg0N.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        by_cases hgt : j + 1 ≤ k.val
        · exact htnodes k hgt
        · have hkeq : k = ⟨j, hj_lt⟩ := Fin.ext (by dsimp; omega)
          subst hkeq
          constructor
          · rw [hmemT _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (left; simp [ADDR_NARR, N_CHAIN, U2_SP_FRAME, BitVec.toNat_add]; omega)), hmemN, hsB_lo]
          · rw [hmemT _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (left; simp [ADDR_NARR, N_CHAIN, U2_SP_FRAME, BitVec.toNat_add]; omega)), hmemN, hsB_hi]
      · refine (hmem0N.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES) (by simp)
          have h1 := ha (U2_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (unfold N_NODES N_CHAIN N_MERKLE at *; omega)
        · intro a ha rng hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES) (by simp)
          have h1 := ha (U2_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> omega


/-! ### `u2_sym_loop` (`[231..244]`): symbol `t` → quint `t % 5`, hi `|= (t / 5) << (57 | 56)` -/

private theorem u2_sym_loop (T : Nat → Nat) (hT : ∀ k, T k < 155) (Pre Post : Nat → Word)
    (hfix : ∀ k, k < 177 → Pre k ||| (BitVec.ofNat 64 (T k / 5) <<< (if k < 135 then 57 else 56)) = Post k) :
    ∀ (rem k : Nat) (_hk : k + rem = 177) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 231) →
      s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * k) →
      s.getReg .x18 = BitVec.ofNat 64 k →
      s.getReg .x19 = 177#64 →
      (∀ i, k ≤ i → i < 177 →
        s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i + 16)) = BitVec.ofNat 64 (T i) ∧
        s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i + 8)) = Pre i) →
      ∃ t,
        Steps verifyImage s (14 * rem) (20 * rem) t ∧
        t.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 245) ∧
        (∀ i, k ≤ i → i < 177 →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i + 16)) = BitVec.ofNat 64 (T i % 5) ∧
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i + 8)) = Post i) ∧
        RegsPreserved [.x5, .x6, .x7, .x9, .x18, .x28, .x29] s t ∧
        (∀ a : Word, (∀ i, k ≤ i → i < 177 →
            a ≠ ADDR_NARR + BitVec.ofNat 64 (32 * i + 8) ∧ a ≠ ADDR_NARR + BitVec.ofNat 64 (32 * i + 16)) →
          t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro k hk _ s hpc h9 h18 h19 hslots
    have hk_lt : k < 177 := by omega
    have hobl : u2SymSLoop.res.obligs s := by
      simp only [Result.obligs, u2SymSLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9]
      repeat' apply And.intro
      all_goals (apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    have hst := symRun_reloc u2SymSLoop u2IndepSLoop (u2Sub 231 14 u2BlkSLoop rfl (by decide)) s hpc hobl
    set s1 := u2SymSLoop.res.st.toState s (u2SymSLoop.res.pc.eval s + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 231)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5, .x6, .x7, .x9, .x18, .x28, .x29] s s1 := SymState.regsPreserved (by decide) s _
    have ha8 : ADDR_NARR + BitVec.ofNat 64 (32 * k + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * k) + 8#64 := by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
    have ha16 : ADDR_NARR + BitVec.ofNat 64 (32 * k + 16) = ADDR_NARR + BitVec.ofNat 64 (32 * k) + 16#64 := by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
    have hne816 : ADDR_NARR + BitVec.ofNat 64 (32 * k) + 8#64 ≠ ADDR_NARR + BitVec.ofNat 64 (32 * k) + 16#64 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
    obtain ⟨hT16, hP8⟩ := hslots k le_rfl hk_lt
    rw [ha16] at hT16; rw [ha8] at hP8
    have hTk := hT k
    have hmemS : ∀ a, a ≠ ADDR_NARR + BitVec.ofNat 64 (32 * k) + 8#64 → a ≠ ADDR_NARR + BitVec.ofNat 64 (32 * k) + 16#64 →
        s1.getMem a = s.getMem a := fun a h1 h2 => by
      rw [hs1, SymState.toState_getMem]
      simp only [u2SymSLoop.res, memEval, Addr.eval, E.eval, h9, if_neg h1, if_neg h2]
    have hs1_16 : s1.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k + 16)) = BitVec.ofNat 64 (T k % 5) := by
      rw [ha16, hs1, SymState.toState_getMem]
      simp only [u2SymSLoop.res, memEval, Addr.eval, E.eval, BinOp.eval, h9, if_neg hne816.symm, ↓reduceIte, hT16]
      exact rv64_remu_ofNat _ 5 (by omega) (by decide) (by decide)
    have hshift : ∀ x : Word, x <<< (((if (BitVec.ofNat 64 k).ult 135#64 = true then (1 : Word) else 0) + 56#64).toNat % 64) =
        x <<< (if k < 135 then 57 else 56) := fun x => by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]
      by_cases h136 : k < 135
      · simp only [show (135#64 : Word).toNat = 135 from rfl, h136, decide_true, ↓reduceIte]; rfl
      · simp only [show (135#64 : Word).toNat = 135 from rfl, h136, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
    have hs1_8 : s1.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k + 8)) = Post k := by
      rw [ha8, hs1, SymState.toState_getMem]
      simp only [u2SymSLoop.res, memEval, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, h9, h18, ↓reduceIte, hT16, hP8,
        rv64_divu_ofNat (T k) 5 (by omega) (by decide) (by decide), hshift]
      exact hfix k hk_lt
    have hcmp : (BitVec.ofNat 64 k + 1#64).ult 177#64 = decide (k + 1 < 177) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hframe : ∀ a : Word, (∀ i, k ≤ i → i < 177 →
        a ≠ ADDR_NARR + BitVec.ofNat 64 (32 * i + 8) ∧ a ≠ ADDR_NARR + BitVec.ofNat 64 (32 * i + 16)) →
        s1.getMem a = s.getMem a := fun a ha => by
      obtain ⟨h1, h2⟩ := ha k le_rfl hk_lt
      exact hmemS a (by rw [← ha8]; exact h1) (by rw [← ha16]; exact h2)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 245) := by
        rw [hs1, SymState.toState_pc]; simp only [u2SymSLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h18, h19, hcmp, show ¬ (k + 1 < 177) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s1, Steps.of_eq hst (by simp [u2SymSLoop.res]) (by simp [u2SymSLoop.res]), hs1_pc, ?_, hreg, hframe⟩
      intro i hi1 hi2
      have hieq : i = k := by omega
      subst hieq; exact ⟨hs1_16, hs1_8⟩
    | succ m' =>
      have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 231) := by
        rw [hs1, SymState.toState_pc]; simp only [u2SymSLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h18, h19, hcmp, show k + 1 < 177 by omega, decide_true, ↓reduceIte]
        decide
      have hneq : ∀ i, k + 1 ≤ i → i < 177 → ∀ off off' : Nat, off < 32 → off' < 32 →
          ADDR_NARR + BitVec.ofNat 64 (32 * i + off) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 off' := by
        intro i hi1 hi2 off off' ho ho' heq
        have := congrArg BitVec.toNat heq; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
      obtain ⟨t, hstT, htpc, htslots, hregT, hmemT⟩ :=
        ih (k + 1) (by omega) (by omega) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [u2SymSLoop.res, RegFile.get, E.eval, BinOp.eval, h9]
              apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega)
          (by rw [hs1, SymState.toState_getReg]; simp only [u2SymSLoop.res, RegFile.get, E.eval, BinOp.eval, h18, bv_ofNat_add])
          (by rw [hreg .x19 (by decide), h19])
          (fun i hi1 hi2 => by
            rw [hmemS _ (hneq i hi1 hi2 16 8 (by decide) (by decide)) (hneq i hi1 hi2 16 16 (by decide) (by decide)),
              hmemS _ (hneq i hi1 hi2 8 8 (by decide) (by decide)) (hneq i hi1 hi2 8 16 (by decide) (by decide))]
            exact hslots i (by omega) hi2)
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [u2SymSLoop.res]; omega) (by simp [u2SymSLoop.res]; omega),
        htpc, ?_, hreg.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro i hi1 hi2
        by_cases hgt : k + 1 ≤ i
        · exact htslots i hgt hi2
        · have hieq : i = k := by omega
          rw [hieq]
          have hfr : ∀ off, off = 8 ∨ off = 16 → ∀ i', k + 1 ≤ i' → i' < 177 →
              ADDR_NARR + BitVec.ofNat 64 (32 * k + off) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * i' + 8) ∧
              ADDR_NARR + BitVec.ofNat 64 (32 * k + off) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * i' + 16) := by
            intro off hoff i' hi1' hi2'
            constructor <;> (intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_NARR, BitVec.toNat_add] at this; omega)
          exact ⟨by rw [hmemT _ (hfr 16 (by decide))]; exact hs1_16, by rw [hmemT _ (hfr 8 (by decide))]; exact hs1_8⟩
      · intro a ha
        rw [hmemT a (fun i hi1 hi2 => ha i (by omega) hi2), hframe a ha]

/-! ### Full `unpack_sig2` Specification (`unpackSig2_spec`) -/

def unpackSig2Clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31]

private theorem u2_readBuffer_frame {s t : MachineState} {ranges : List (Nat × Nat)}
    (hm : MemEqOutside ranges s t) (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hdisj : ∀ rng ∈ ranges, 80 + SIG_BYTES ≤ rng.1) :
    readBuffer t 80 SIG_BYTES = readBuffer s 80 SIG_BYTES := by
  apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [hm.getByte hal (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
    left; rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]; have := hdisj rng hrng; omega)]

/-- Full RV64IM refinement of `unpack_sig2` (`VF_CODE_unpack_sig2` at `0x22e0#64`, `sp = DATA_BASE`). -/
theorem unpackSig2_spec (s : MachineState) (hpc : s.pc = VF_U2_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (raw : Bytes SIG_BYTES)
    (hraw : readBuffer s 80 SIG_BYTES = raw) :
    ∃ st cyc t,
      st ≤ 52000 ∧ cyc ≤ 67000 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if (decodeSig raw).validTail then 0#64 else 1#64) ∧
      ((decodeSig raw).validTail = true → SigInMem t (decodeSig raw)) ∧
      RegsPreserved unpackSig2Clob s t ∧
      MemEqOutside [(ADDR_SALT.toNat, ADDR_CTRS.toNat + 32),
                    (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 112),
                    (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384),
                    (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES),
                    (U2_SP_FRAME.toNat, DATA_BASE.toNat)] s t := by
  set sig := decodeSig raw with hsig
  have hval_eq : sig.validTail = decide (u2TailNat raw < TAIL_LIMIT) := rfl
  obtain ⟨st1, cyc1, s1, hst1_le, hcyc1_le, hst1, hs1_2, hs1_sp0, hs1_sp8, hs1_sp16, hs1_sp24, hs1_sp32, hs1_sp40, hs1_sp48,
    hs1_pc, hs1_valid, hreg1, hmem1⟩ := u2_phase1_tail s hpc hsp raw hraw
  by_cases hval : u2TailNat raw < TAIL_LIMIT
  · -- Valid tail path
    have hvalT : sig.validTail = true := by rw [hval_eq]; exact decide_eq_true hval
    have hs1_pc' : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 70) := by
      rw [hs1_pc]; exact if_pos hval
    obtain ⟨hs1_tl, hs1_20, hs1_5, hs1_q⟩ := hs1_valid hval
    have hraw1 : readBuffer s1 80 SIG_BYTES = raw := by
      rw [← hraw]; exact u2_readBuffer_frame hmem1
        (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
        (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
    -- Phase 2 `[70..143]`
    obtain ⟨st2, cyc2, s2, hst2_le, hcyc2_le, hst2, hs2_pc, hs2_salt0, hs2_salt1, hs2_salt2, hs2_ctrs,
      hs2_mid, hs2_8, hs2_9, hs2_18, hs2_19, hs2_20, hreg2, hmem2⟩ :=
      u2_phase2_top_mid s1 hs1_pc' raw hraw1 hval hs1_tl hs1_20 hs1_5
    have hraw2 : readBuffer s2 80 SIG_BYTES = raw := by
      rw [← hraw1]; exact u2_readBuffer_frame hmem2
        (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
        (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
    -- Chain loop `[144..162]`
    obtain ⟨s3, hst3, hs3_pc, hs3_8, hs3_9, hs3_20, hs3_cnodes, hs3_q, hreg3, hmem3⟩ :=
      u2_chain_loop raw N_CHAIN 0 (by decide) (by decide) s2 hs2_pc hraw2 hs2_mid
        hs2_8 (by simpa using hs2_9) hs2_18 hs2_19 hs2_20
    -- Merkle init `[163..164]`
    have hstMI := symRun_reloc u2SymMInit u2IndepMInit (u2Sub 163 2 u2BlkMInit rfl (by decide)) s3 hs3_pc
      (by simp [Result.obligs, u2SymMInit.res, Oblig.all])
    set s4 := u2SymMInit.res.st.toState s3 (u2SymMInit.res.pc.eval s3 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 163)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 165) := by
      rw [hs4, SymState.toState_pc]; simp only [u2SymMInit.res, E.eval]; decide
    have hregMI : RegsPreserved [.x18, .x19] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemMI : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil u2MemNilMInit s3 _
    have hs4_2 : s4.getReg .x2 = U2_SP_FRAME := by
      rw [hregMI .x2 (by decide), hreg3 .x2 (by decide), hreg2 .x2 (by decide), hs1_2]
    have hmem34 : MemEqOutside [(ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_CHAIN)] s2 s4 := fun a ha => by
      rw [hmemMI, hmem3 a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng
        have := ha _ (List.mem_singleton.mpr rfl); simpa using this)]
    have hraw4 : readBuffer s4 80 SIG_BYTES = raw := by
      rw [← hraw2]; exact u2_readBuffer_frame hmem34
        (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
    have hmid4 : MidBuf112Holds s4 (u2AllMid raw) := fun k hk => by
      rw [hmem34.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          simp only [ADDR_MIDBUF, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      exact hs2_mid k hk
    -- Merkle loop `[165..227]`
    obtain ⟨st5, s5, hst5_le, hst5, hs5_pc, hs5_mnodes, hs5_q, hreg5, hmem5⟩ :=
      u2_merkle_loop raw N_MERKLE 0 (by decide) (by decide) s4 hs4_pc hs4_2 hraw4 hmid4
        (by rw [hregMI .x8 (by decide), hs3_8]; rfl)
        (by rw [hregMI .x9 (by decide), hs3_9])
        (by rw [hs4, SymState.toState_getReg]; simp [u2SymMInit.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [u2SymMInit.res, RegFile.get, E.eval, N_MERKLE])
        (by rw [hregMI .x20 (by decide), hs3_20]; rfl)
    -- Symbol init `[228..230]`
    have hstSI := symRun_reloc u2SymSInit u2IndepSInit (u2Sub 228 3 u2BlkSInit rfl (by decide)) s5 hs5_pc
      (by simp [Result.obligs, u2SymSInit.res, Oblig.all])
    set s6 := u2SymSInit.res.st.toState s5 (u2SymSInit.res.pc.eval s5 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 228)) - 0x1000#64)) with hs6
    have hs6_pc : s6.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 231) := by
      rw [hs6, SymState.toState_pc]; simp only [u2SymSInit.res, E.eval]; decide
    have hregSI : RegsPreserved [.x9, .x18, .x19] s5 s6 := SymState.regsPreserved (by decide) s5 _
    have hmemSI : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil u2MemNilSInit s5 _
    -- symbol / pre-hi bookkeeping
    let T : Nat → Nat := fun k => (u2TailNat raw / 155 ^ k) % 155
    let Pre : Nat → Word := fun k =>
      if h : k < 135 then ((sigChainNode sig ⟨k, h⟩).2.1.extractLsb' 0 57).zeroExtend 64
      else if h' : k < 177 then ((sigMerkleNode sig ⟨k - 135, by unfold N_MERKLE; omega⟩).2.1.extractLsb' 0 56).zeroExtend 64
      else 0#64
    let Post : Nat → Word := fun k =>
      if h : k < 135 then (sigChainNode sig ⟨k, h⟩).2.1.zeroExtend 64
      else if h' : k < 177 then (sigMerkleNode sig ⟨k - 135, by unfold N_MERKLE; omega⟩).2.1.zeroExtend 64
      else 0#64
    have hT : ∀ k, T k < 155 := fun k => Nat.mod_lt _ (by decide)
    have hfix : ∀ k, k < 177 → Pre k ||| (BitVec.ofNat 64 (T k / 5) <<< (if k < 135 then 57 else 56)) = Post k := by
      intro k hk
      by_cases h136 : k < 135
      · simp only [Pre, Post, dif_pos h136, if_pos h136]
        obtain ⟨-, -, htop, -⟩ := u2_chain_parts raw ⟨k, h136⟩
        have hsplit := (u2_topC_split _ _ htop).1
        rw [u2Sym_val raw k hk] at hsplit
        exact u2_hi_fix 57 (by decide) _ (T k) hsplit
      · simp only [Pre, Post, dif_neg h136, dif_pos hk, if_neg h136]
        have hk' : N_CHAIN + (k - 135) = k := by unfold N_CHAIN; omega
        obtain ⟨htop, -⟩ := u2_merkle_top raw ⟨k - 135, by unfold N_MERKLE; omega⟩
        simp only [Fin.val_mk, hk'] at htop
        have hsplit := (u2_topM_split _ _ htop).1
        rw [u2Sym_val raw k hk] at hsplit
        exact u2_hi_fix 56 (by decide) _ (T k) hsplit
    have hslots6 : ∀ i, 0 ≤ i → i < 177 →
        s6.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i + 16)) = BitVec.ofNat 64 (T i) ∧
        s6.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i + 8)) = Pre i := by
      intro i _ hi
      constructor
      · rw [hmemSI, hs5_q ⟨i, hi⟩, hmemMI, hs3_q ⟨i, hi⟩,
          hmem2 _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> (right; simp only [ADDR_SALT, ADDR_CTRS, ADDR_MIDBUF, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
          hs1_q ⟨i, hi⟩]
      · by_cases h136 : i < 135
        · simp only [Pre, dif_pos h136]
          rw [hmemSI, hmem5 _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (left; simp only [ADDR_NARR, N_CHAIN, U2_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
            hmemMI]
          exact (hs3_cnodes ⟨i, h136⟩ (Nat.zero_le _)).2
        · simp only [Pre, dif_neg h136, dif_pos hi]
          rw [hmemSI]
          have h := (hs5_mnodes ⟨i - 135, by unfold N_MERKLE; omega⟩ (Nat.zero_le _)).2
          rw [show N_CHAIN + (i - 135) = i by unfold N_CHAIN; omega] at h
          exact h
    -- Symbol loop `[231..244]`
    obtain ⟨s7, hst7, hs7_pc, hs7_slots, hreg7, hmem7⟩ :=
      u2_sym_loop T hT Pre Post hfix 177 0 (by decide) (by decide) s6 hs6_pc
        (by rw [hs6, SymState.toState_getReg]; simp [u2SymSInit.res, RegFile.get, E.eval, ADDR_NARR])
        (by rw [hs6, SymState.toState_getReg]; simp [u2SymSInit.res, RegFile.get, E.eval])
        (by rw [hs6, SymState.toState_getReg]; simp [u2SymSInit.res, RegFile.get, E.eval])
        hslots6
    -- Valid exit `[245..246]` + epilogue `[248..256]`
    have hstVD := symRun_reloc u2SymValidDone u2IndepValidDone (u2Sub 245 2 u2BlkValidDone rfl (by decide)) s7 hs7_pc
      (by simp [Result.obligs, u2SymValidDone.res, Oblig.all])
    set s8 := u2SymValidDone.res.st.toState s7 (u2SymValidDone.res.pc.eval s7 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 245)) - 0x1000#64)) with hs8
    have hs8_pc : s8.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 248) := by
      rw [hs8, SymState.toState_pc]; simp only [u2SymValidDone.res, E.eval]; decide
    have hregVD : RegsPreserved [.x10] s7 s8 := SymState.regsPreserved (by decide) s7 _
    have hmemVD : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil u2MemNilValidDone s7 _
    have hs8_2 : s8.getReg .x2 = U2_SP_FRAME := by
      rw [hregVD .x2 (by decide), hreg7 .x2 (by decide), hregSI .x2 (by decide), hreg5 .x2 (by decide), hs4_2]
    obtain ⟨t, hstEp, htpc, ht1, ht2, ht8, ht9, ht18, ht19, ht20, ht21, hregEp, hmemEp⟩ :=
      u2_epilogue s8 hs8_pc hs8_2
    -- frame facts
    have hnot_slot : ∀ a : Word, (a.toNat < ADDR_NARR.toNat ∨ ADDR_NARR.toNat + 32 * N_NODES ≤ a.toNat) →
        ∀ i, 0 ≤ i → i < 177 →
          a ≠ ADDR_NARR + BitVec.ofNat 64 (32 * i + 8) ∧ a ≠ ADDR_NARR + BitVec.ofNat 64 (32 * i + 16) := by
      intro a ha i _ hi
      constructor <;> (intro heq; subst heq; simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at ha; omega)
    have hmem1t_sp : ∀ off : Nat, off ≤ 48 → t.getMem (U2_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (U2_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff => by
      rw [hmemEp, hmemVD, hmem7 _ (hnot_slot _ (by right; simp [U2_SP_FRAME, ADDR_NARR, N_NODES, BitVec.toNat_add]; omega)), hmemSI,
        hmem5 _ (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · right; simp [U2_SP_FRAME, ADDR_NARR, N_NODES, BitVec.toNat_add]; omega
          · left; simp [U2_SP_FRAME, BitVec.toNat_add]; omega),
        hmemMI,
        hmem3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [U2_SP_FRAME, ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
        hmem2 _ (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (right; simp [U2_SP_FRAME, ADDR_SALT, ADDR_CTRS, ADDR_MIDBUF, BitVec.toNat_add]; omega))]
    have hmem2t_sc : ∀ a : Word, a.toNat < ADDR_CTRS.toNat + 32 → t.getMem a = s2.getMem a := fun a ha => by
      rw [hmemEp, hmemVD, hmem7 _ (hnot_slot _ (by left; simp only [ADDR_CTRS, ADDR_NARR, BitVec.toNat_ofNat] at ha ⊢; omega)), hmemSI,
        hmem5 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (left; simp only [ADDR_CTRS, ADDR_NARR, N_CHAIN, U2_SP_FRAME, BitVec.toNat_ofNat] at ha ⊢; omega)),
        hmemMI,
        hmem3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_CTRS, ADDR_NARR, BitVec.toNat_ofNat] at ha ⊢; omega)]
    have hslotsT : ∀ i, i < 177 →
        t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i + 16)) = BitVec.ofNat 64 (T i % 5) ∧
        t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i + 8)) = Post i := fun i hi => by
      rw [hmemEp, hmemVD, hmemEp, hmemVD]; exact hs7_slots i (Nat.zero_le _) hi
    have hloT : ∀ i, i < 177 → t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i)) = s6.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i)) := fun i hi => by
      rw [hmemEp, hmemVD, hmem7 _ (fun i' _ hi' => by
        constructor <;> (intro heq; have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega))]
    refine ⟨_, _, t,
      by simp only [u2SymMInit.res, u2SymSInit.res, u2SymValidDone.res, N_CHAIN, N_MERKLE] at hst5_le ⊢; omega,
      by simp only [u2SymMInit.res, u2SymSInit.res, u2SymValidDone.res, N_CHAIN, N_MERKLE] at hst5_le ⊢; omega,
      ((((((((hst1.trans hst2).trans hst3).trans hstMI).trans hst5).trans hstSI).trans hst7).trans hstVD).trans hstEp),
      by have h0 := hmem1t_sp 0 (by decide); simp only [BitVec.add_zero] at h0; rw [htpc, ← hmemEp, h0, hs1_sp0],
      by rw [hvalT, if_pos rfl, hregEp .x10 (by decide), hs8, SymState.toState_getReg]; simp [u2SymValidDone.res, RegFile.get, E.eval],
      ?_, ?_, ?_⟩
    · intro _
      refine ⟨?_, ?_,
        by rw [hmem2t_sc ADDR_SALT (by decide), hs2_salt0],
        by rw [hmem2t_sc (ADDR_SALT + 8#64) (by decide), hs2_salt1],
        by rw [hmem2t_sc (ADDR_SALT + 16#64) (by decide), hs2_salt2],
        fun l => by rw [hmem2t_sc _ (by have := l.isLt; simp [ADDR_CTRS, BitVec.toNat_add]; omega), hs2_ctrs l]⟩
      · intro i
        have hi := i.isLt; unfold N_CHAIN at hi
        obtain ⟨-, -, htop, hq⟩ := u2_chain_parts raw i
        have hcn := hs3_cnodes i (Nat.zero_le _)
        obtain ⟨hq16, hh8⟩ := hslotsT i.val (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [hloT i.val (by omega), hmemSI, hmem5 _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (left; simp only [ADDR_NARR, N_CHAIN, U2_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
            hmemMI, hcn.1]
        · rw [hh8]; simp only [Post, dif_pos hi]
        · rw [hq16, hq]; unfold quint64 qOf; dsimp only
          rw [u2Sym_val raw i.val (by omega)]
      · intro j
        have hj := j.isLt; unfold N_MERKLE at hj
        have hmn := hs5_mnodes j (Nat.zero_le _)
        obtain ⟨-, hq⟩ := u2_merkle_top raw j
        obtain ⟨hq16, hh8⟩ := hslotsT (N_CHAIN + j.val) (by unfold N_CHAIN; omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [hloT _ (by unfold N_CHAIN; omega), hmemSI, hmn.1]
        · rw [hh8]; simp only [Post, show ¬ (N_CHAIN + j.val < 135) by unfold N_CHAIN; omega,
            show N_CHAIN + j.val < 177 by unfold N_CHAIN; omega, dite_false, dite_true]
          exact congrArg (fun x : Fin N_MERKLE => (sigMerkleNode sig x).2.1.zeroExtend 64) (Fin.ext (by simp [N_CHAIN]))
        · rw [hq16, hq]; unfold quint64 qOf; dsimp only
          rw [u2Sym_val raw _ (by unfold N_CHAIN; omega)]
    · intro r hr
      by_cases h1 : r = .x1
      · subst h1; have h0 := hmem1t_sp 0 (by decide); simp only [BitVec.add_zero] at h0; rw [ht1, ← hmemEp, h0, hs1_sp0]
      by_cases h2 : r = .x2
      · subst h2; rw [ht2, hsp]
      by_cases h8 : r = .x8
      · subst h8; rw [ht8, ← hmemEp, hmem1t_sp 8 (by decide), hs1_sp8]
      by_cases h9 : r = .x9
      · subst h9; rw [ht9, ← hmemEp, hmem1t_sp 16 (by decide), hs1_sp16]
      by_cases h18 : r = .x18
      · subst h18; rw [ht18, ← hmemEp, hmem1t_sp 24 (by decide), hs1_sp24]
      by_cases h19 : r = .x19
      · subst h19; rw [ht19, ← hmemEp, hmem1t_sp 32 (by decide), hs1_sp32]
      by_cases h20 : r = .x20
      · subst h20; rw [ht20, ← hmemEp, hmem1t_sp 40 (by decide), hs1_sp40]
      by_cases h21 : r = .x21
      · subst h21; rw [ht21, ← hmemEp, hmem1t_sp 48 (by decide), hs1_sp48]
      have hr' : r ∉ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31] := by
        intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
        · exact hr (by decide)
        · exact hr (by decide)
        · exact hr (by decide)
        · exact h8 rfl
        · exact h9 rfl
        · exact hr (by decide)
        · exact hr (by decide)
        · exact h18 rfl
        · exact h19 rfl
        · exact h20 rfl
        · exact h21 rfl
        · exact hr (by decide)
        · exact hr (by decide)
        · exact hr (by decide)
        · exact hr (by decide)
      rw [hregEp r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hregVD r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg7 r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hregSI r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg5 r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hregMI r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg3 r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg2 r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg1 r (fun hm => hr' (reg_mem_of_subset rfl hm))]
    · intro a ha
      have h0 := ha (ADDR_SALT.toNat, ADDR_CTRS.toNat + 32) (by simp)
      have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 112) (by simp)
      have h2 := ha (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384) (by simp)
      have h3 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
      have h4 := ha (U2_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
      rw [hmemEp, hmemVD, hmem7 a (hnot_slot a h3), hmemSI,
        hmem5 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · exact h3.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _)) (fun h => h)
          · exact h4.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _)) (fun h => h)),
        hmemMI,
        hmem3 a (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          exact h3.imp (fun h => by simpa using h) (fun h => le_trans (Nat.add_le_add_left (by decide) _) h)),
        hmem2 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> [exact h0; exact h1]),
        hmem1 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl <;> [exact h2; exact h3; exact h4])]
  · -- Invalid tail path (`[242]` + epilogue)
    have hvalF : sig.validTail = false := by rw [hval_eq]; exact decide_eq_false hval
    have hs1_pc' : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 247) := by
      rw [hs1_pc]; exact if_neg hval
    have hstID := symRun_reloc u2SymInvalidDone u2IndepInvalidDone (u2Sub 247 1 u2BlkInvalidDone rfl (by decide)) s1 hs1_pc'
      (by simp [Result.obligs, u2SymInvalidDone.res, Oblig.all])
    set s2 := u2SymInvalidDone.res.st.toState s1 (u2SymInvalidDone.res.pc.eval s1 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 247)) - 0x1000#64)) with hs2
    have hs2_pc : s2.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 248) := by
      rw [hs2, SymState.toState_pc]; simp only [u2SymInvalidDone.res, E.eval]; decide
    have hregID : RegsPreserved [.x10] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmemID : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil u2MemNilInvalidDone s1 _
    obtain ⟨t, hstEp, htpc, ht1, ht2, ht8, ht9, ht18, ht19, ht20, ht21, hregEp, hmemEp⟩ :=
      u2_epilogue s2 hs2_pc (by rw [hregID .x2 (by decide), hs1_2])
    refine ⟨_, _, t,
      by simp only [u2SymInvalidDone.res]; omega,
      by simp only [u2SymInvalidDone.res]; omega,
      (hst1.trans hstID).trans hstEp,
      by rw [htpc, hmemID, hs1_sp0],
      by rw [hvalF]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hregEp .x10 (by decide), hs2, SymState.toState_getReg]; simp [u2SymInvalidDone.res, RegFile.get, E.eval],
      (fun h => by rw [hvalF] at h; cases h), ?_, ?_⟩
    · intro r hr
      by_cases h1 : r = .x1
      · subst h1; rw [ht1, hmemID, hs1_sp0]
      by_cases h2 : r = .x2
      · subst h2; rw [ht2, hsp]
      by_cases h8 : r = .x8
      · subst h8; rw [ht8, hmemID, hs1_sp8]
      by_cases h9 : r = .x9
      · subst h9; rw [ht9, hmemID, hs1_sp16]
      by_cases h18 : r = .x18
      · subst h18; rw [ht18, hmemID, hs1_sp24]
      by_cases h19 : r = .x19
      · subst h19; rw [ht19, hmemID, hs1_sp32]
      by_cases h20 : r = .x20
      · subst h20; rw [ht20, hmemID, hs1_sp40]
      by_cases h21 : r = .x21
      · subst h21; rw [ht21, hmemID, hs1_sp48]
      have hr' : r ∉ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x21, .x28, .x29, .x30] := by
        intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
        · exact hr (by decide)
        · exact hr (by decide)
        · exact hr (by decide)
        · exact h8 rfl
        · exact h9 rfl
        · exact hr (by decide)
        · exact hr (by decide)
        · exact h18 rfl
        · exact h19 rfl
        · exact h20 rfl
        · exact h21 rfl
        · exact hr (by decide)
        · exact hr (by decide)
        · exact hr (by decide)
      rw [hregEp r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hregID r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg1 r (fun hm => hr' (reg_mem_of_subset rfl hm))]
    · intro a ha
      have h2 := ha (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384) (by simp)
      have h3 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
      have h4 := ha (U2_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
      rw [hmemEp, hmemID, hmem1 a (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl <;> [exact h2; exact h3; exact h4])]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
