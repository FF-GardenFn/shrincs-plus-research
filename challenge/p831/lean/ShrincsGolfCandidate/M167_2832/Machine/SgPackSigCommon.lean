-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Codec
import ShrincsGolfCandidate.M167_2832.Machine.Base
import ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds
import ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
import ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
import ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
import ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
import ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase

/-!
# `M167_2832` Pack-Signature Common Definitions, Bit Lemmas, `muladd_limbs32`, & `ps_init_digs` (`SgPackSigCommon.lean`)
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Code Bundle & Memory Predicates -/

structure PackSigCode (image : Image) : Prop where
  slb : CodeAt image SG_PC_store_le_bytes CODE_store_le_bytes
  mal : CodeAt image SG_PC_muladd_limbs32 CODE_muladd_limbs32
  ps  : CodeAt image SG_PC_pack_sig CODE_pack_sig

theorem PackSigCode.signImage : PackSigCode Images.signImage :=
  ⟨codeAt_SG_store_le_bytes, codeAt_SG_muladd_limbs32, codeAt_SG_pack_sig⟩

/-- Input memory invariant before `pack_sig`: all fields of `p : ParsedSig` live in scratch memory. -/
def ParsedSigInMem (s : MachineState) (p : ParsedSig) : Prop :=
  s.getMem ADDR_R97 = BitVec.ofNat 64 (p.r.toNat % 2 ^ 64) ∧
  s.getMem (ADDR_R97 + 8#64) = BitVec.ofNat 64 (p.r.toNat / 2 ^ 64) ∧
  (∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (p.rHt l)) ∧
  (∀ c : Fin N_CARRY_TOTAL,
    s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c.val)) = BitVec.ofNat 64 (p.carryRem c % 2 ^ 64) ∧
    s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c.val) + 8#64) = BitVec.ofNat 64 (p.carryRem c / 2 ^ 64)) ∧
  (∀ i : Fin N_CHAIN_LIKE, NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * i.val)) (p.chainLike i)) ∧
  (∀ j : Fin N_MERKLE_UNCARRY, NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN_LIKE + j.val))) (p.merkle j))

/-- Output byte invariant: first `n` bytes of the signature buffer at `0x50` equal `encodeSig p`. -/
def SigBytesAt (s : MachineState) (p : ParsedSig) (n : Nat) : Prop :=
  ∀ k < n, s.getByte (0x50#64 + BitVec.ofNat 64 k) = (encodeSig p).extractLsb' (8 * k) 8

/-- `ADDR_SMALL_LIMBS[0..43]` holds 44 32-bit limbs `ls`. -/
def LimbsAt (s : MachineState) (ls : List Nat) : Prop :=
  ls.length = 44 ∧ FracCodec.LimbsOK ls ∧
  ∀ i < 44, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (ls.getD i 0)

/-- `ADDR_SMALL_DIGS[0..180]` holds `smallDigitsOf p`. -/
def SmallDigsAt (s : MachineState) (p : ParsedSig) : Prop :=
  ∀ k < SMALL_DIGITS, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)) =
    BitVec.ofNat 64 ((smallDigitsOf p).getD k 0)

theorem ParsedSigInMem.of_memEqOutside {s t : MachineState} {p : ParsedSig} {rs : List (Nat × Nat)}
    (h : ParsedSigInMem s p) (hm : MemEqOutside rs s t)
    (hr97 : ∀ r ∈ rs, 0x1070 ≤ r.1 ∨ r.2 ≤ 0x1060)
    (hctr : ∀ r ∈ rs, 0x1090 ≤ r.1 ∨ r.2 ≤ 0x1070)
    (hcar : ∀ r ∈ rs, 0x10e0 ≤ r.1 ∨ r.2 ≤ 0x1090)
    (hnar : ∀ r ∈ rs, 0x3560 ≤ r.1 ∨ r.2 ≤ 0x2000) :
    ParsedSigInMem t p := by
  refine ⟨(hm _ fun r hr => by rcases hr97 r hr with h1 | h2 <;> simp [ADDR_R97] <;> omega).trans h.1,
    (hm _ fun r hr => by rcases hr97 r hr with h1 | h2 <;> simp [ADDR_R97] <;> omega).trans h.2.1,
    fun l => (hm _ fun r hr => by
      have hl := l.isLt; rcases hctr r hr with h1 | h2 <;>
        (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CTRS]; omega)).trans (h.2.2.1 l),
    fun c => ?_, fun i => ?_, fun j => ?_⟩
  · have hc : c.val < 5 := c.isLt
    exact ⟨(hm _ fun r hr => by rcases hcar r hr with h1 | h2 <;>
        (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega)).trans (h.2.2.2.1 c).1,
      (hm _ fun r hr => by rcases hcar r hr with h1 | h2 <;>
        (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega)).trans (h.2.2.2.1 c).2⟩
  · have hi : i.val < 134 := i.isLt
    exact (h.2.2.2.2.1 i).of_memEqOutside hm
      (fun r hr => by rcases hnar r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega))
      (fun r hr => by rcases hnar r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega))
      (fun r hr => by rcases hnar r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega))
  · have hj : j.val < 37 := j.isLt
    exact (h.2.2.2.2.2 j).of_memEqOutside hm
      (fun r hr => by rcases hnar r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR, N_CHAIN_LIKE]; omega))
      (fun r hr => by rcases hnar r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR, N_CHAIN_LIKE]; omega))
      (fun r hr => by rcases hnar r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR, N_CHAIN_LIKE]; omega))

theorem SigBytesAt.of_memEqOutside {s t : MachineState} {p : ParsedSig} {n : Nat} {rs : List (Nat × Nat)}
    (hn : n ≤ 2832) (h : SigBytesAt s p n) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0xb60 ≤ r.1 ∨ r.2 ≤ 0x50) : SigBytesAt t p n := by
  intro k hk
  unfold MachineState.getByte
  have hka : (0x50#64 + BitVec.ofNat 64 k).toNat = 0x50 + k := by
    rw [BitVec.toNat_add, show (0x50#64 : Word).toNat = 0x50 from rfl,
      bv_ofNat_toNat_of_lt (by omega)]; omega
  have hal : (alignToDword (0x50#64 + BitVec.ofNat 64 k)).toNat = ((0x50 + k) / 8) * 8 := by
    rw [alignToDword_toNat, hka]; omega
  rw [hm _ (fun r hr => by rcases hdisj r hr with h1 | h2 <;> (rw [hal]; omega))]
  exact h k hk

theorem SmallDigsAt.of_memEqOutside {s t : MachineState} {p : ParsedSig} {rs : List (Nat × Nat)}
    (h : SmallDigsAt s p) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0x1fa8 ≤ r.1 ∨ r.2 ≤ 0x1a00) : SmallDigsAt t p := by
  intro k hk
  unfold SMALL_DIGITS at hk
  rw [hm _ (fun r hr => by rcases hdisj r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega))]
  exact h k hk

theorem ps_carryRem_lt {p : ParsedSig} (hp : Encodable p) (c : Nat) (hc : c < 5) :
    p.carryRem ⟨c, hc⟩ < 2 ^ 128 := by
  rcases c with _ | _ | _ | _ | _ | k
  · have h := hp.2.1; change p.authTopRem < _; unfold AUTH_TOP_HI_RADIX at h; omega
  · have h := hp.2.2.1 0; change p.auth0Rem 0 < 209 * 2 ^ 104 at h; change p.auth0Rem 0 < _; omega
  · have h := hp.2.2.1 1; change p.auth0Rem 1 < 209 * 2 ^ 104 at h; change p.auth0Rem 1 < _; omega
  · have h := hp.2.2.1 2; change p.auth0Rem 2 < 279 * 2 ^ 104 at h; change p.auth0Rem 2 < _; omega
  · have h := hp.2.2.1 3; change p.auth0Rem 3 < 209 * 2 ^ 104 at h; change p.auth0Rem 3 < _; omega
  · omega

theorem ps_call_store_le_bytes {image : Image} (hc : PackSigCode image)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx))
    (ptr val : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (hlo : 0x50 ≤ ptr.toNat) (hhi : ptr.toNat + n ≤ 0xb60)
    (ha0 : s.getReg .x10 = ptr) (ha1 : s.getReg .x11 = val) (ha2 : s.getReg .x12 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps image s (3 + 4 * n) (3 + 4 * n) t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved (.x1 :: storeLeBytesClob) s t ∧
      MemEqOutside [(0x50, 0xb60)] s t ∧
      (∀ i < n, t.getByte (ptr + BitVec.ofNat 64 i) = val.extractLsb' (8 * i) 8) ∧
      (∀ a : Word, (∀ i < n, a ≠ ptr + BitVec.ofNat 64 i) → t.getByte a = s.getByte a) := by
  have hjal := sg_jal hc.ps idx w imm hw hdec s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)
  have hs1pc : s1.pc = SG_PC_store_le_bytes := by dsimp only [s1, MachineState.setPC]; rw [hpc, htgt]
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hst, htpc, htpr, hbyt, hbytOut, hmemOut⟩ :=
    storeLeBytes_spec hc.slb s1 hs1pc ptr val n hn1 hn8 (by omega)
      ((hs1r .x10 (by decide)).trans ha0) ((hs1r .x11 (by decide)).trans ha1) ((hs1r .x12 (by decide)).trans ha2)
  refine ⟨t, Steps.of_eq (hjal.trans hst) (by omega) (by omega), ?_, ?_, ?_, hbyt, fun a ha => ?_⟩
  · rw [htpc]; dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
    have h4 : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + 4#64 = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [h4]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
    cases k with
    | zero =>
      have hev : (SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1))).toNat % 2 = 0 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_PC_pack_sig]; omega
      have h0 : (SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1))).getLsbD 0 = false := by
        rw [← BitVec.testBit_toNat, Nat.testBit_zero, hev]; rfl
      rw [h0]; rfl
    | succ k' => simp [hk, show (1#64 : Word).getLsbD (k' + 1) = false by
        rw [← BitVec.testBit_toNat, show (1#64 : Word).toNat = 1 from rfl, Nat.testBit_succ]; simp]
  · intro r hr
    have hne1 : r ≠ .x1 := fun h => hr (h ▸ List.mem_cons_self ..)
    have hnot : r ∉ storeLeBytesClob := fun h => hr (List.mem_cons_of_mem _ h)
    rw [htpr r hnot, hs1r r hne1]
  · intro wa hwa
    have hwa' := hwa (0x50, 0xb60) (List.mem_cons_self ..)
    dsimp only at hwa'
    rw [hmemOut wa (fun i hi heq => by
      have hn := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hn
      omega), hs1m]
  · rw [hbytOut a ha]; unfold MachineState.getByte; rw [hs1m]

/-! ### Bit-Level Helpers for `encodeSig` & `smallDigitsOf` -/

theorem bv_slli32_srli32 (x : Word) :
    (x <<< (32 : Nat)) >>> (32 : Nat) = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)) (by decide))]
  omega

theorem bv_srli_toNat (x : Word) (sh : Nat) :
    x >>> sh = BitVec.ofNat 64 (x.toNat / 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by
    have := x.isLt; exact lt_of_le_of_lt (Nat.div_le_self _ _) this)]

theorem node_hiDig_chain (nd : Node) :
    (nodeLo1 nd >>> (57 : Nat)) ||| (BitVec.ofNat 64 (nodeHiBit nd) <<< (7 : Nat)) =
      BitVec.ofNat 64 (nd.toNat / 2 ^ 121) := by
  have hlt : nd.toNat < 2 ^ 129 := nd.isLt
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, nodeLo1, BitVec.getLsbD_extractLsb']
  have hrhs : (BitVec.ofNat 64 (nd.toNat / 2 ^ 121)).getLsbD k = nd.toNat.testBit (121 + k) := by
    rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : nd.toNat / 2 ^ 121 < 2 ^ 64),
      Nat.testBit_div_two_pow, Nat.add_comm]
  rw [hrhs]
  by_cases hk7 : k < 7
  · simp only [show 57 + k < 64 by omega, decide_true, Bool.true_and, hk7, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.or_false]
    rw [← BitVec.testBit_toNat, show 64 + (57 + k) = 121 + k by omega]
  · by_cases hk8 : k = 7
    · subst hk8
      simp only [show ¬ (57 + 7 < 64) by decide, decide_false, Bool.false_and, Bool.false_or,
        show (7 : Nat) < 64 by decide, decide_true, Bool.true_and, show ¬ ((7 : Nat) < 7) by decide,
        Bool.not_false, Nat.sub_self, nodeHiBit, show 121 + 7 = 128 from rfl]
      rw [← BitVec.testBit_toNat (x := nd) (i := 128)]
      cases nd.toNat.testBit 128 <;> rfl
    · have h1 : ¬ (57 + k < 64) := by omega
      have h2 : ¬ (k < 7) := by omega
      have h3 : (BitVec.ofNat 64 (nodeHiBit nd)).getLsbD (k - 7) = false := by
        unfold nodeHiBit; rw [show k - 7 = (k - 8) + 1 by omega]
        cases nd.getLsbD 128 <;> (rw [← BitVec.testBit_toNat]; simp [Nat.testBit_succ])
      have h4 : nd.toNat.testBit (121 + k) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, h2, h3, h4]

theorem node_hiDig_merkle {nd : Node} (hm : InMerkle nd) :
    nodeLo1 nd >>> (56 : Nat) = BitVec.ofNat 64 (nd.toNat / 2 ^ 120) := by
  have hlt : nd.toNat < 2 ^ 128 := by unfold InMerkle MERKLE_RADIX HI_A LO_A at hm; omega
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_ushiftRight, nodeLo1, BitVec.getLsbD_extractLsb']
  have hrhs : (BitVec.ofNat 64 (nd.toNat / 2 ^ 120)).getLsbD k = nd.toNat.testBit (120 + k) := by
    rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : nd.toNat / 2 ^ 120 < 2 ^ 64),
      Nat.testBit_div_two_pow, Nat.add_comm]
  rw [hrhs]
  by_cases hk8 : k < 8
  · simp only [show 56 + k < 64 by omega, decide_true, Bool.true_and, ← BitVec.testBit_toNat,
      show 64 + (56 + k) = 120 + k by omega]
  · have h1 : ¬ (56 + k < 64) := by omega
    have h4 : nd.toNat.testBit (120 + k) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h1, h4]

theorem node_bit120_word (nd : Node) :
    (nodeLo1 nd >>> (56 : Nat)) &&& 1#64 = BitVec.ofNat 64 (if nd.getLsbD 120 then 1 else 0) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, nodeLo1, BitVec.getLsbD_extractLsb']
  cases k with
  | zero =>
    simp only [show (0 : Nat) + 56 < 64 by decide, decide_true, Bool.true_and, Nat.add_zero,
      show 64 + 56 = 120 from rfl, show (1#64 : Word).getLsbD 0 = true from rfl, Bool.and_true]
    cases nd.getLsbD 120 <;> rfl
  | succ k' =>
    have h1 : (1#64 : Word).getLsbD (k' + 1) = false := by
      rw [← BitVec.testBit_toNat, show (1#64 : Word).toNat = 1 from rfl, Nat.testBit_succ]; simp
    have h2 : (BitVec.ofNat 64 (if nd.getLsbD 120 then 1 else 0)).getLsbD (k' + 1) = false := by
      cases nd.getLsbD 120 <;> (rw [← BitVec.testBit_toNat]; simp [Nat.testBit_succ])
    rw [h1, h2, Bool.and_false]

theorem encodeSig_byte_r0c_lo (p : ParsedSig) (i b : Nat) (hi : i < 134) (hb : b < 8) :
    (encodeSig p).extractLsb' (8 * (15 * i + b)) 8 = (nodeLo0 (p.chainLike ⟨i, hi⟩)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn, nodeLo0, BitVec.getLsbD_extractLsb',
    show 8 * (15 * i + b) + bit < 8 * WIDE_BYTES by unfold WIDE_BYTES; omega,
    show 8 * (15 * i + b) + bit < BIT_OFF_R1 by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show (8 * (15 * i + b) + bit) / 120 = i by omega,
    show (8 * (15 * i + b) + bit) % 120 = 8 * b + bit by omega,
    show 8 * b + bit < 64 by omega, hi, hbit, ↓reduceDIte, decide_true, Bool.true_and, Nat.zero_add]

theorem encodeSig_byte_r0c_hi (p : ParsedSig) (i b : Nat) (hi : i < 134) (hb : b < 7) :
    (encodeSig p).extractLsb' (8 * (15 * i + 8 + b)) 8 = (nodeLo1 (p.chainLike ⟨i, hi⟩)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn, nodeLo1, BitVec.getLsbD_extractLsb',
    show 8 * (15 * i + 8 + b) + bit < 8 * WIDE_BYTES by unfold WIDE_BYTES; omega,
    show 8 * (15 * i + 8 + b) + bit < BIT_OFF_R1 by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show (8 * (15 * i + 8 + b) + bit) / 120 = i by omega,
    show (8 * (15 * i + 8 + b) + bit) % 120 = 64 + (8 * b + bit) by omega,
    show 8 * b + bit < 64 by omega, hi, hbit, ↓reduceDIte, decide_true, Bool.true_and]

theorem encodeSig_byte_r0m_lo (p : ParsedSig) (j b : Nat) (hj : j < 37) (hb : b < 8) :
    (encodeSig p).extractLsb' (8 * (2010 + 15 * j + b)) 8 = (nodeLo0 (p.merkle ⟨j, hj⟩)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn, nodeLo0, BitVec.getLsbD_extractLsb',
    show 8 * (2010 + 15 * j + b) + bit < 8 * WIDE_BYTES by unfold WIDE_BYTES; omega,
    show 8 * (2010 + 15 * j + b) + bit < BIT_OFF_R1 by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show (8 * (2010 + 15 * j + b) + bit) / 120 = N_CHAIN_LIKE + j by unfold N_CHAIN_LIKE; omega,
    show ¬ (N_CHAIN_LIKE + j < N_CHAIN_LIKE) by omega,
    show (8 * (2010 + 15 * j + b) + bit) % 120 = 8 * b + bit by omega,
    show N_CHAIN_LIKE + j - N_CHAIN_LIKE = j by omega,
    show 8 * b + bit < 64 by omega, hbit, ↓reduceDIte, decide_true, Bool.true_and, Nat.zero_add]

theorem encodeSig_byte_r0m_hi (p : ParsedSig) (j b : Nat) (hj : j < 37) (hb : b < 7) :
    (encodeSig p).extractLsb' (8 * (2010 + 15 * j + 8 + b)) 8 = (nodeLo1 (p.merkle ⟨j, hj⟩)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn, nodeLo1, BitVec.getLsbD_extractLsb',
    show 8 * (2010 + 15 * j + 8 + b) + bit < 8 * WIDE_BYTES by unfold WIDE_BYTES; omega,
    show 8 * (2010 + 15 * j + 8 + b) + bit < BIT_OFF_R1 by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show (8 * (2010 + 15 * j + 8 + b) + bit) / 120 = N_CHAIN_LIKE + j by unfold N_CHAIN_LIKE; omega,
    show ¬ (N_CHAIN_LIKE + j < N_CHAIN_LIKE) by omega,
    show (8 * (2010 + 15 * j + 8 + b) + bit) % 120 = 64 + (8 * b + bit) by omega,
    show N_CHAIN_LIKE + j - N_CHAIN_LIKE = j by omega,
    show 8 * b + bit < 64 by omega, hbit, ↓reduceDIte, decide_true, Bool.true_and]

theorem encodeSig_byte_r1_lo (p : ParsedSig) (c b : Nat) (hc : c < 5) (hb : b < 8) :
    (encodeSig p).extractLsb' (8 * (2565 + 13 * c + b)) 8 =
      (BitVec.ofNat 64 (p.carryRem ⟨c, hc⟩ % 2 ^ 64)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2565 + 13 * c + b) + bit < 8 * WIDE_BYTES by unfold WIDE_BYTES; omega,
    show ¬ (8 * (2565 + 13 * c + b) + bit < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show 8 * (2565 + 13 * c + b) + bit < BIT_OFF_R2 by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show (8 * (2565 + 13 * c + b) + bit - BIT_OFF_R1) / 104 = c by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show (8 * (2565 + 13 * c + b) + bit - BIT_OFF_R1) % 104 = 8 * b + bit by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    hbit, ↓reduceDIte, decide_true, Bool.true_and]
  rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 64)),
    Nat.testBit_mod_two_pow]
  simp only [show 8 * b + bit < 64 by omega, decide_true, Bool.true_and]

theorem encodeSig_byte_r1_hi (p : ParsedSig) (c b : Nat) (hc : c < 5) (hb : b < 5)
    (hremLt : p.carryRem ⟨c, hc⟩ < 2 ^ 128) :
    (encodeSig p).extractLsb' (8 * (2565 + 13 * c + 8 + b)) 8 =
      (BitVec.ofNat 64 (p.carryRem ⟨c, hc⟩ / 2 ^ 64)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2565 + 13 * c + 8 + b) + bit < 8 * WIDE_BYTES by unfold WIDE_BYTES; omega,
    show ¬ (8 * (2565 + 13 * c + 8 + b) + bit < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show 8 * (2565 + 13 * c + 8 + b) + bit < BIT_OFF_R2 by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show (8 * (2565 + 13 * c + 8 + b) + bit - BIT_OFF_R1) / 104 = c by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show (8 * (2565 + 13 * c + 8 + b) + bit - BIT_OFF_R1) % 104 = 64 + (8 * b + bit) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    hbit, ↓reduceDIte, decide_true, Bool.true_and]
  rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : p.carryRem ⟨c, hc⟩ / 2 ^ 64 < 2 ^ 64),
    Nat.testBit_div_two_pow]; congr 1; omega

theorem encodeSig_byte_r2_rlo (p : ParsedSig) (b : Nat) (hb : b < 8) :
    (encodeSig p).extractLsb' (8 * (2630 + b)) 8 =
      (BitVec.ofNat 64 (p.r.toNat % 2 ^ 64)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2630 + b) + bit < 8 * WIDE_BYTES by unfold WIDE_BYTES; omega,
    show ¬ (8 * (2630 + b) + bit < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show ¬ (8 * (2630 + b) + bit < BIT_OFF_R2) by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show 8 * (2630 + b) + bit < BIT_OFF_MID by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show 8 * (2630 + b) + bit - BIT_OFF_R2 = 8 * b + bit by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    hbit, ↓reduceDIte, decide_true, Bool.true_and]
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat,
    bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 64)),
    Nat.testBit_mod_two_pow]
  simp only [show 8 * b + bit < 64 by omega, decide_true, Bool.true_and]

theorem encodeSig_byte_r2_rhi (p : ParsedSig) (b : Nat) (hb : b < 4) :
    (encodeSig p).extractLsb' (8 * (2638 + b)) 8 =
      (BitVec.ofNat 64 (p.r.toNat / 2 ^ 64)).extractLsb' (8 * b) 8 := by
  have hrlt : p.r.toNat < 2 ^ 97 := p.r.isLt
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2638 + b) + bit < 8 * WIDE_BYTES by unfold WIDE_BYTES; omega,
    show ¬ (8 * (2638 + b) + bit < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show ¬ (8 * (2638 + b) + bit < BIT_OFF_R2) by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show 8 * (2638 + b) + bit < BIT_OFF_MID by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show 8 * (2638 + b) + bit - BIT_OFF_R2 = 64 + (8 * b + bit) by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    hbit, ↓reduceDIte, decide_true, Bool.true_and]
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat,
    bv_ofNat_toNat_of_lt (by omega : p.r.toNat / 2 ^ 64 < 2 ^ 64),
    Nat.testBit_div_two_pow, Nat.add_comm]

theorem encodeSig_byte_r2_mid (p : ParsedSig) (w : Word) (half b : Nat)
    (hhalf : half = 0 ∨ half = 1) (hb : b < 8)
    (hw : ∀ (bit : Nat) (hbit : bit < 64), w.getLsbD bit = (p.chainLike ⟨64 * half + bit, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120) :
    (encodeSig p).extractLsb' (8 * (2642 + 8 * half + b)) 8 = w.extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2642 + 8 * half + b) + bit < 8 * WIDE_BYTES by unfold WIDE_BYTES; omega,
    show ¬ (8 * (2642 + 8 * half + b) + bit < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show ¬ (8 * (2642 + 8 * half + b) + bit < BIT_OFF_R2) by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show ¬ (8 * (2642 + 8 * half + b) + bit < BIT_OFF_MID) by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show 8 * (2642 + 8 * half + b) + bit < BIT_OFF_SMALL by unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega,
    show 8 * (2642 + 8 * half + b) + bit - BIT_OFF_MID = 64 * half + (8 * b + bit) by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    hbit, ↓reduceDIte, decide_true, Bool.true_and]
  exact (hw (8 * b + bit) (by omega)).symm

theorem smallDigitsOf_getD_eq (p : ParsedSig) :
    (∀ (l : Nat) (hl : l < 4), (smallDigitsOf p).getD l 0 = p.rHt ⟨l, hl⟩) ∧
    (∀ (c : Nat) (hc : c < 5), (smallDigitsOf p).getD (4 + c) 0 = p.carryRem ⟨c, hc⟩ / 2 ^ 104) ∧
    (∀ (i : Nat) (hi : i < 134), (smallDigitsOf p).getD (10 + i) 0 = (p.chainLike ⟨i, hi⟩).toNat / 2 ^ 121) ∧
    (∀ (j : Nat) (hj : j < 37), (smallDigitsOf p).getD (144 + j) 0 = (p.merkle ⟨j, hj⟩).toNat / 2 ^ 120) := by
  have hget : ∀ (l1 l2 : List Nat) (k : Nat),
      (l1 ++ l2).getD k 0 = if k < l1.length then l1.getD k 0 else l2.getD (k - l1.length) 0 := by
    intro l1 l2 k; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    split_ifs <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl; unfold smallDigitsOf; rcases l with _ | _ | _ | _ | k <;> (try rfl); omega
  · intro c hc; unfold smallDigitsOf; rcases c with _ | _ | _ | _ | _ | k <;> (try rfl); omega
  · intro i hi; unfold smallDigitsOf
    rw [hget _ _ (10 + i)]; simp only [List.length_cons, List.length_nil]
    rw [if_neg (by omega), show (10 + i) - 10 = i by omega]
    by_cases hi5 : i < 5
    · rw [hget _ _ i, if_pos (by simp [N_STEP1]; exact hi5)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, N_STEP1, hi5, ParsedSig.chainLike]
    · rw [hget _ _ i, if_neg (by simp [N_STEP1]; omega), show (List.map _ (List.finRange N_STEP1)).length = 5 by simp [N_STEP1]]
      rw [hget _ _ (i - 5), if_pos (by simp [N_CHAINS]; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, N_STEP1, N_CHAINS, hi5, show i - 5 < 129 by omega, ParsedSig.chainLike]
  · intro j hj; unfold smallDigitsOf
    rw [hget _ _ (144 + j)]; simp only [List.length_cons, List.length_nil]
    rw [if_neg (by omega), show (144 + j) - 10 = 134 + j by omega]
    rw [hget _ _ (134 + j), if_neg (by simp [N_STEP1]; omega), show (List.map _ (List.finRange N_STEP1)).length = 5 by simp [N_STEP1]]
    rw [hget _ _ (134 + j - 5), if_neg (by simp [N_CHAINS]; omega), show (List.map _ (List.finRange N_CHAINS)).length = 129 by simp [N_CHAINS]]
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, N_MERKLE_UNCARRY, show 134 + j - 5 - 129 = j by omega, hj]

theorem mid7_word_eq (p : ParsedSig) (s5 : Word)
    (hs5 : ∀ k < 64, s5.getLsbD k = if hk : k < 6 then (p.chainLike ⟨128 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false) :
    s5 ||| (((BitVec.ofNat 64 (p.r.toNat / 2 ^ 64) >>> (32 : Nat)) &&& 1#64) <<< (6 : Nat)) =
      BitVec.ofNat 64 ((smallDigitsOf p).getD 9 0) := by
  have hrlt : p.r.toNat < 2 ^ 97 := p.r.isLt
  have hsum : (∑ k ∈ Finset.range 6,
        if hk : k < 6 then if (p.chains ⟨123 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0 else 0) =
      (if (p.chainLike ⟨128, by decide⟩).getLsbD 120 then 1 else 0) +
      (if (p.chainLike ⟨129, by decide⟩).getLsbD 120 then 2 else 0) +
      (if (p.chainLike ⟨130, by decide⟩).getLsbD 120 then 4 else 0) +
      (if (p.chainLike ⟨131, by decide⟩).getLsbD 120 then 8 else 0) +
      (if (p.chainLike ⟨132, by decide⟩).getLsbD 120 then 16 else 0) +
      (if (p.chainLike ⟨133, by decide⟩).getLsbD 120 then 32 else 0) := by
    simp [Finset.sum_range_succ, ParsedSig.chainLike, N_STEP1]
  have hmid9 : (smallDigitsOf p).getD 9 0 < 128 := by
    unfold smallDigitsOf; change _ + _ < 128; rw [hsum]
    repeat (first | split_ifs | omega)
  have htb : ∀ (c0 c1 c2 c3 c4 c5 c6 : Bool) (k : Fin 7),
      (((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) +
        (if c3 then 8 else 0) + (if c4 then 16 else 0) + (if c5 then 32 else 0)) +
        if c6 then 64 else 0).testBit k.val =
      match k.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | _ => c6 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or, hs5 k hk, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  have hrhs : (BitVec.ofNat 64 ((smallDigitsOf p).getD 9 0)).getLsbD k = ((smallDigitsOf p).getD 9 0).testBit k := by
    rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : (smallDigitsOf p).getD 9 0 < 2 ^ 64)]
  rw [hrhs]
  change _ = ((_ + _) : Nat).testBit k
  rw [hsum]
  by_cases hk7 : k < 7
  · have htbk := htb ((p.chainLike ⟨128, by decide⟩).getLsbD 120) ((p.chainLike ⟨129, by decide⟩).getLsbD 120)
      ((p.chainLike ⟨130, by decide⟩).getLsbD 120) ((p.chainLike ⟨131, by decide⟩).getLsbD 120)
      ((p.chainLike ⟨132, by decide⟩).getLsbD 120) ((p.chainLike ⟨133, by decide⟩).getLsbD 120)
      (p.r.getLsbD 96) ⟨k, hk7⟩
    rw [htbk]
    interval_cases k
    all_goals simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide,
      show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide,
      show ¬ ((6 : Nat) < 6) by decide, ↓reduceDIte, decide_true, decide_false, Bool.false_and, Bool.and_false,
      Bool.or_false, Bool.false_or, Nat.sub_self, Bool.true_and, Bool.not_false, Bool.not_true]
    rw [show (1#64 : Word).getLsbD 0 = true from rfl, Bool.and_true, ← BitVec.testBit_toNat,
      bv_ofNat_toNat_of_lt (by omega : p.r.toNat / 2 ^ 64 < 2 ^ 64), Nat.testBit_div_two_pow]
    simp [BitVec.getElem_eq_testBit_toNat]
  · have hge : ¬ (k < 6) := by omega
    have h1 : (1#64 : Word).getLsbD (k - 6) = false := by
      have : k - 6 = (k - 7) + 1 := by omega
      rw [this, ← BitVec.testBit_toNat, show (1#64 : Word).toNat = 1 from rfl, Nat.testBit_succ]; simp
    have hlt128 : ((if (p.chainLike ⟨128, by decide⟩).getLsbD 120 then 1 else 0) +
        (if (p.chainLike ⟨129, by decide⟩).getLsbD 120 then 2 else 0) +
        (if (p.chainLike ⟨130, by decide⟩).getLsbD 120 then 4 else 0) +
        (if (p.chainLike ⟨131, by decide⟩).getLsbD 120 then 8 else 0) +
        (if (p.chainLike ⟨132, by decide⟩).getLsbD 120 then 16 else 0) +
        (if (p.chainLike ⟨133, by decide⟩).getLsbD 120 then 32 else 0) +
        if p.r.getLsbD 96 then 64 else 0) < 2 ^ 7 := by
      repeat (first | split_ifs | omega)
    simp only [hge, ↓reduceDIte, Bool.false_or, h1, Bool.and_false]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt128 (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-! ============================================================================
    SECTION 1: `muladd_limbs32` (`SG_PC_muladd_limbs32 = 0x2288`, 15 insns)
    ============================================================================ -/

private def malPre  : List (BitVec 32) := CODE_muladd_limbs32.take 5
private def malIter : List (BitVec 32) := (CODE_muladd_limbs32.drop 5).take 9

shrincs_block malPreSym  := symRun {} malPre  0x1000#64 8
shrincs_block malIterSym := symRun {} malIter 0x1000#64 12

private theorem malIndepPre  : allPcIndep malPre  = true := rfl
private theorem malIndepIter : allPcIndep malIter = true := rfl

private theorem malPresPre  : regFilePreserved [.x5, .x6, .x7] malPreSym.res.st.regs = true := rfl
private theorem malPresIter : regFilePreserved [.x5, .x7, .x28, .x29] malIterSym.res.st.regs = true := rfl
private theorem malMemPre   : malPreSym.res.st.mem = [] := rfl

private theorem mulAddLimbs32_drop (D : Nat) (ls : List Nat) (k c : Nat) (hk : k < ls.length) :
    let l := ls.getD k 0
    let v := l * D + c
    FracCodec.mulAddLimbs32 D (ls.drop k) c =
      (v % 2 ^ 32 :: (FracCodec.mulAddLimbs32 D (ls.drop (k + 1)) (v / 2 ^ 32)).1,
       (FracCodec.mulAddLimbs32 D (ls.drop (k + 1)) (v / 2 ^ 32)).2) := by
  have hcons : ls.drop k = ls[k] :: ls.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hget : ls.getD k 0 = ls[k] := by simp [List.getD_eq_getElem?_getD, hk]
  dsimp only; rw [hcons, hget, FracCodec.mulAddLimbs32]

private theorem muladd_loop {image : Image} (hc : CodeAt image SG_PC_muladd_limbs32 CODE_muladd_limbs32)
    (D : Nat) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = 44) (hok : FracCodec.LimbsOK ls) :
    ∀ (rem k c : Nat), k + rem = 44 → rem > 0 → c < 2 ^ 32 →
    ∀ (s : MachineState),
      s.pc = SG_PC_muladd_limbs32 + 0x14#64 →
      s.getReg .x10 = BitVec.ofNat 64 D →
      s.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) →
      s.getReg .x6 = ADDR_SMALL_LIMBS + 352#64 →
      s.getReg .x7 = BitVec.ofNat 64 c →
      (∀ i, k ≤ i → i < 44 → s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (ls.getD i 0)) →
      ∃ t : MachineState,
        Steps image s (9 * rem) (12 * rem) t ∧
        t.pc = SG_PC_muladd_limbs32 + 0x38#64 ∧
        RegsPreserved [.x5, .x7, .x28, .x29] s t ∧
        MemEqOutside [(0x1800 + 8 * k, 0x1960)] s t ∧
        (∀ i < rem, t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + i))) =
          BitVec.ofNat 64 ((FracCodec.mulAddLimbs32 D (ls.drop k) c).1.getD i 0)) := by
  intro rem; induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem' ih =>
    intro k c hkrem _ hcLt s hpc ha0 h5 h6 h7 hmem
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_muladd_limbs32
    have hptrN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)).toNat = 0x1800 + 8 * k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
    have hst := symRun_reloc malIterSym malIndepIter (CodeAt.sub hc 5 9 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, malIterSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h5, BitVec.add_zero]
          exact bgsAccessValid8 (by rw [hptrN]; omega) (by rw [hptrN]; omega))
    set s1 := malIterSym.res.st.toState s (malIterSym.res.pc.eval s + ((base + 0x14#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x5, .x7, .x28, .x29] s s1 := regsPreserved_of_sym malPresIter s _
    have hs1m : MemEqOutside [(0x1800 + 8 * k, 0x1800 + 8 * k + 8)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [malIterSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval]; rw [h5, BitVec.add_zero]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hptrN] at h; omega)
    have hl_lt : ls.getD k 0 < 2 ^ 32 := by
      have hk44 : k < ls.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk44, Option.getD_some]
      exact hok ls[k] (List.getElem_mem hk44)
    have hno := FracCodec.mulAddStep_noOverflow hD hl_lt hcLt
    set l := ls.getD k 0
    set v := l * D + c
    have hv_eq : s.getMem (s.getReg .x5) * s.getReg .x10 + s.getReg .x7 = BitVec.ofNat 64 v := by
      rw [h5, hmem k le_rfl (by omega), ha0, h7]
      apply BitVec.eq_of_toNat_eq
      have hlD : l * D < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega : l < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : D < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64),
        bv_ofNat_toNat_of_lt hno.1, Nat.mod_eq_of_lt hlD, Nat.mod_eq_of_lt hno.1]
    have hs1_5 : s1.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [malIterSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h5, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 (v / 2 ^ 32) := by
      rw [SymState.toState_getReg]; dsimp only [malIterSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [hv_eq, show (32#64 : Word).toNat % 64 = 32 from rfl, bv_srli_toNat, bv_ofNat_toNat_of_lt hno.1]
    have hs1_cur : s1.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (v % 2 ^ 32) := by
      rw [SymState.toState_getMem]; dsimp only [malIterSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h5, BitVec.add_zero])]
      dsimp only [E.eval, BinOp.eval, Addr.eval]
      rw [hv_eq, show (32#64 : Word).toNat % 64 = 32 from rfl, bv_slli32_srli32, bv_ofNat_toNat_of_lt hno.1]
    have hdrop := mulAddLimbs32_drop D ls k c (by omega)
    cases rem' with
    | zero =>
      have hk43 : k = 43 := by omega
      have hs1pc : s1.pc = base + 0x38#64 := by
        rw [SymState.toState_pc]; dsimp only [malIterSym.res]
        rw [sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h5, h6]
          simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x14#64 0x1024#64 0x38#64 (by decide)
      refine ⟨s1, Steps.of_eq hst (by dsimp only [malIterSym.res]) (by dsimp only [malIterSym.res]),
        hs1pc, hs1pr, hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩), ?_⟩
      intro i hi; have hi0 : i = 0 := by omega
      subst hi0; rw [Nat.add_zero, hs1_cur, hdrop]; rfl
    | succ rem'' =>
      have hs1pc : s1.pc = base + 0x14#64 := by
        rw [SymState.toState_pc]; dsimp only [malIterSym.res]
        rw [sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h5, h6]
          simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x14#64 0x1000#64 0x14#64 (by decide)
      obtain ⟨t, hst2, htpc, htpr, htm2, htmem⟩ := ih (k + 1) (v / 2 ^ 32) (by omega) (by omega) hno.2 s1 hs1pc
        ((hs1pr .x10 (by simp)).trans ha0) hs1_5 ((hs1pr .x6 (by simp)).trans h6) hs1_7
        (fun i hi1 hi2 => (hs1m _ (fun r hr => by
          simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega)).trans
          (hmem i (by omega) hi2))
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by dsimp only [malIterSym.res]; omega) (by dsimp only [malIterSym.res]; omega),
        htpc, hs1pr.sgComp htpr,
        (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
          (htm2.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)), ?_⟩
      intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, htm2 _ (fun r hr => by simp at hr; subst hr; left; rw [hptrN]; omega), hs1_cur, hdrop]; rfl
      | succ i' =>
        rw [show k + (i' + 1) = (k + 1) + i' by omega, htmem i' (by omega), hdrop]; rfl

theorem muladdLimbs32_spec {image : Image} (hc : CodeAt image SG_PC_muladd_limbs32 CODE_muladd_limbs32)
    (D carry : Nat) (ls : List Nat) (hD : D ≤ 2 ^ 32) (hcarry : carry < 2 ^ 32)
    (s : MachineState) (hpc : s.pc = SG_PC_muladd_limbs32)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 carry)
    (hls : LimbsAt s ls) :
    ∃ t : MachineState,
      Steps image s 402 534 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t (FracCodec.mulAddLimbs32 D ls carry).1 := by
  set base := SG_PC_muladd_limbs32
  have hstPre := symRun_reloc malPreSym malIndepPre (CodeAt.sub hc 0 5 (by decide)) s hpc (by trivial)
  set s1 := malPreSym.res.st.toState s (malPreSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x14#64 := by
    rw [SymState.toState_pc]; dsimp only [malPreSym.res, E.eval]; exact bv_reloc_off base 0#64 0x1014#64 0x14#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x7] s s1 := regsPreserved_of_sym malPresPre s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil malMemPre s _
  obtain ⟨s2, hstL, hs2pc, hs2pr, hs2m, hs2limbs⟩ := muladd_loop hc D hD ls hls.1 hls.2.1 44 0 carry rfl (by decide) hcarry s1 hs1pc
    ((hs1pr .x10 (by simp)).trans ha0)
    (by rw [SymState.toState_getReg]; dsimp only [malPreSym.res, RegFile.get, E.eval, BinOp.eval]; decide)
    (by rw [SymState.toState_getReg]; dsimp only [malPreSym.res, RegFile.get, E.eval, BinOp.eval]; decide)
    (by rw [SymState.toState_getReg]; dsimp only [malPreSym.res, RegFile.get, E.eval, BinOp.eval]; exact ha1)
    (fun i _ hi => (hs1m _).trans (hls.2.2 i hi))
  have hret := Steps.of_ret hc 14 rfl s2 hs2pc
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  have hok' := (FracCodec.mulAddLimbs32_ok hD hls.2.1 hcarry).1
  refine ⟨t, Steps.of_eq ((hstPre.trans hstL).trans hret) (by dsimp only [malPreSym.res]) (by dsimp only [malPreSym.res]),
    by dsimp only [t, MachineState.setPC]; rw [hs2pr .x1 (by simp), hs1pr .x1 (by simp)],
    fun r hr => by
      dsimp only [t]; rw [MachineState.getReg_setPC, hs2pr r (fun h => hr (by revert h; cases r <;> decide)),
        hs1pr r (fun h => hr (by revert h; cases r <;> decide))],
    fun a ha => by dsimp only [t]; rw [MachineState.getMem_setPC, hs2m a ha, hs1m a],
    ⟨by rw [FracCodec.length_mulAddLimbs32, hls.1], hok', fun i hi => by
      dsimp only [t]; rw [MachineState.getMem_setPC]; simpa using hs2limbs i hi⟩⟩

private theorem muladd_loop_any {image : Image} (hc : CodeAt image SG_PC_muladd_limbs32 CODE_muladd_limbs32) :
    ∀ (rem k : Nat), k + rem = 44 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = SG_PC_muladd_limbs32 + 0x14#64 →
      s.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) →
      s.getReg .x6 = ADDR_SMALL_LIMBS + 352#64 →
      ∃ t : MachineState,
        Steps image s (9 * rem) (12 * rem) t ∧
        t.pc = SG_PC_muladd_limbs32 + 0x38#64 ∧
        RegsPreserved [.x5, .x7, .x28, .x29] s t ∧
        MemEqOutside [(0x1800 + 8 * k, 0x1960)] s t := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro k hkrem _ s hpc h5 h6
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_muladd_limbs32
    have hptrN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)).toNat = 0x1800 + 8 * k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
    have hst := symRun_reloc malIterSym malIndepIter (CodeAt.sub hc 5 9 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, malIterSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h5, BitVec.add_zero]
          exact bgsAccessValid8 (by rw [hptrN]; omega) (by rw [hptrN]; omega))
    set s1 := malIterSym.res.st.toState s (malIterSym.res.pc.eval s + ((base + 0x14#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x5, .x7, .x28, .x29] s s1 := regsPreserved_of_sym malPresIter s _
    have hs1m : MemEqOutside [(0x1800 + 8 * k, 0x1800 + 8 * k + 8)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [malIterSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval]; rw [h5, BitVec.add_zero]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hptrN] at h; omega)
    have hs1_5 : s1.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [malIterSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h5, BitVec.add_assoc]; exact congrArg (ADDR_SMALL_LIMBS + ·) (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show 8 * k + 8 = 8 * (k + 1) by omega])
    cases rem' with
    | zero =>
      have hs1pc : s1.pc = base + 0x38#64 := by
        rw [SymState.toState_pc]; dsimp only [malIterSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h5, h6]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x14#64 0x1024#64 0x38#64 (by decide)
      exact ⟨s1, Steps.of_eq hst (by dsimp only [malIterSym.res]) (by dsimp only [malIterSym.res]),
        hs1pc, hs1pr, hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)⟩
    | succ rem'' =>
      have hs1pc : s1.pc = base + 0x14#64 := by
        rw [SymState.toState_pc]; dsimp only [malIterSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h5, h6]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x14#64 0x1000#64 0x14#64 (by decide)
      obtain ⟨t, hst2, htpc, htpr, htm2⟩ := ih (k + 1) (by omega) (by omega) s1 hs1pc hs1_5 ((hs1pr .x6 (by simp)).trans h6)
      exact ⟨t, Steps.of_eq (hst.trans hst2) (by dsimp only [malIterSym.res]; omega) (by dsimp only [malIterSym.res]; omega),
        htpc, hs1pr.sgComp htpr,
        (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
          (htm2.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩))⟩

theorem muladdLimbs32_steps_any {image : Image} (hc : CodeAt image SG_PC_muladd_limbs32 CODE_muladd_limbs32)
    (s : MachineState) (hpc : s.pc = SG_PC_muladd_limbs32) :
    ∃ t : MachineState,
      Steps image s 402 534 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t := by
  set base := SG_PC_muladd_limbs32
  have hstPre := symRun_reloc malPreSym malIndepPre (CodeAt.sub hc 0 5 (by decide)) s hpc (by trivial)
  set s1 := malPreSym.res.st.toState s (malPreSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x14#64 := by
    rw [SymState.toState_pc]; dsimp only [malPreSym.res, E.eval]; exact bv_reloc_off base 0#64 0x1014#64 0x14#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x7] s s1 := regsPreserved_of_sym malPresPre s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil malMemPre s _
  obtain ⟨s2, hstL, hs2pc, hs2pr, hs2m⟩ := muladd_loop_any hc 44 0 rfl (by decide) s1 hs1pc
    (by rw [SymState.toState_getReg]; dsimp only [malPreSym.res, RegFile.get, E.eval, BinOp.eval]; decide)
    (by rw [SymState.toState_getReg]; dsimp only [malPreSym.res, RegFile.get, E.eval, BinOp.eval]; decide)
  have hret := Steps.of_ret hc 14 rfl s2 hs2pc
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  exact ⟨t, Steps.of_eq ((hstPre.trans hstL).trans hret) (by dsimp only [malPreSym.res]) (by dsimp only [malPreSym.res]),
    by dsimp only [t, MachineState.setPC]; rw [hs2pr .x1 (by simp), hs1pr .x1 (by simp)],
    fun r hr => by
      dsimp only [t]; rw [MachineState.getReg_setPC, hs2pr r (fun h => hr (by revert h; cases r <;> decide)),
        hs1pr r (fun h => hr (by revert h; cases r <;> decide))],
    fun a ha => by dsimp only [t]; rw [MachineState.getMem_setPC, hs2m a ha, hs1m a]⟩

/-! ============================================================================
    SECTION 2: `ps_init_digs_spec` (`pack_sig` insns `10..38`)
    ============================================================================ -/

private def psInitA : List (BitVec 32) := (CODE_pack_sig.drop 10).take 12
private def psInitB0 : List (BitVec 32) := (CODE_pack_sig.drop 22).take 5
private def psInitB1 : List (BitVec 32) := (CODE_pack_sig.drop 27).take 3
private def psInitB2 : List (BitVec 32) := (CODE_pack_sig.drop 30).take 3
private def psInitB3 : List (BitVec 32) := (CODE_pack_sig.drop 33).take 3
private def psInitB4 : List (BitVec 32) := (CODE_pack_sig.drop 36).take 3

shrincs_block psInitASym  := symRun {} psInitA  0x1000#64 16
shrincs_block psInitB0Sym := symRun {} psInitB0 0x1000#64 8
shrincs_block psInitB1Sym := symRun {} psInitB1 0x1000#64 6
shrincs_block psInitB2Sym := symRun {} psInitB2 0x1000#64 6
shrincs_block psInitB3Sym := symRun {} psInitB3 0x1000#64 6
shrincs_block psInitB4Sym := symRun {} psInitB4 0x1000#64 6

private theorem psIndepInitA  : allPcIndep psInitA  = true := rfl
private theorem psIndepInitB0 : allPcIndep psInitB0 = true := rfl
private theorem psIndepInitB1 : allPcIndep psInitB1 = true := rfl
private theorem psIndepInitB2 : allPcIndep psInitB2 = true := rfl
private theorem psIndepInitB3 : allPcIndep psInitB3 = true := rfl
private theorem psIndepInitB4 : allPcIndep psInitB4 = true := rfl

private theorem psPresInitA  : regFilePreserved [.x5, .x6, .x19] psInitASym.res.st.regs = true := rfl
private theorem psPresInitB0 : regFilePreserved [.x5, .x6] psInitB0Sym.res.st.regs = true := rfl
private theorem psPresInitB1 : regFilePreserved [.x6] psInitB1Sym.res.st.regs = true := rfl
private theorem psPresInitB2 : regFilePreserved [.x6] psInitB2Sym.res.st.regs = true := rfl
private theorem psPresInitB3 : regFilePreserved [.x6] psInitB3Sym.res.st.regs = true := rfl
private theorem psPresInitB4 : regFilePreserved [.x6] psInitB4Sym.res.st.regs = true := rfl

theorem ps_init_digs_spec {image : Image} (hc : CodeAt image SG_PC_pack_sig CODE_pack_sig)
    (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x28#64)
    (hpm : ParsedSigInMem s p) :
    ∃ t : MachineState,
      Steps image s 29 29 t ∧
      t.pc = SG_PC_pack_sig + 0x9c#64 ∧
      t.getReg .x19 = ADDR_SMALL_DIGS ∧
      RegsPreserved [.x5, .x6, .x19] s t ∧
      MemEqOutside [(0x1a00, 0x1a48)] s t ∧
      (Encodable p → ∀ k < 9, t.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ((smallDigitsOf p).getD k 0)) := by
  set base := SG_PC_pack_sig
  -- A (`10..21`): digs[0..3]
  have hstA := symRun_reloc psInitASym psIndepInitA (CodeAt.sub hc 10 12 (by decide)) s hpc (by trivial)
  set s1 := psInitASym.res.st.toState s (psInitASym.res.pc.eval s + ((base + 0x28#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x58#64 := by
    rw [SymState.toState_pc]; dsimp only [psInitASym.res, E.eval]; exact bv_reloc_off base 0x28#64 0x1030#64 0x58#64 (by decide)
  have hs1_19 : s1.getReg .x19 = ADDR_SMALL_DIGS := by rw [SymState.toState_getReg]; rfl
  have hs1pr : RegsPreserved [.x5, .x6, .x19] s s1 := regsPreserved_of_sym psPresInitA s _
  have hs1m : MemEqOutside [(0x1a00, 0x1a20)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psInitASym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp at h))
  -- B0 (`22..26`): digs[4]
  have hstB0 := symRun_reloc psInitB0Sym psIndepInitB0 (CodeAt.sub hc 22 5 (by decide)) s1 hs1pc
    (by dsimp only [Result.obligs, Oblig.all, psInitB0Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs1_19]; decide)
  set s2 := psInitB0Sym.res.st.toState s1 (psInitB0Sym.res.pc.eval s1 + ((base + 0x58#64) - 0x1000#64))
  have hs2pc : s2.pc = base + 0x6c#64 := by
    rw [SymState.toState_pc]; dsimp only [psInitB0Sym.res, E.eval]; exact bv_reloc_off base 0x58#64 0x1014#64 0x6c#64 (by decide)
  have hs2_5 : s2.getReg .x5 = ADDR_CARRY_REM := by rw [SymState.toState_getReg]; rfl
  have hs2pr : RegsPreserved [.x5, .x6] s1 s2 := regsPreserved_of_sym psPresInitB0 s1 _
  have hs2_19 : s2.getReg .x19 = ADDR_SMALL_DIGS := (hs2pr .x19 (by simp)).trans hs1_19
  have hs2m : MemEqOutside [(0x1a20, 0x1a28)] s1 s2 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psInitB0Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]; rw [hs1_19]; intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp [ADDR_SMALL_DIGS] at h)
  -- B1 (`27..29`): digs[5]
  have hstB1 := symRun_reloc psInitB1Sym psIndepInitB1 (CodeAt.sub hc 27 3 (by decide)) s2 hs2pc
    (by dsimp only [Result.obligs, Oblig.all, psInitB1Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs2_5, hs2_19]; decide)
  set s3 := psInitB1Sym.res.st.toState s2 (psInitB1Sym.res.pc.eval s2 + ((base + 0x6c#64) - 0x1000#64))
  have hs3pc : s3.pc = base + 0x78#64 := by
    rw [SymState.toState_pc]; dsimp only [psInitB1Sym.res, E.eval]; exact bv_reloc_off base 0x6c#64 0x100c#64 0x78#64 (by decide)
  have hs3pr : RegsPreserved [.x6] s2 s3 := regsPreserved_of_sym psPresInitB1 s2 _
  have hs3_5 : s3.getReg .x5 = ADDR_CARRY_REM := (hs3pr .x5 (by simp)).trans hs2_5
  have hs3_19 : s3.getReg .x19 = ADDR_SMALL_DIGS := (hs3pr .x19 (by simp)).trans hs2_19
  have hs3m : MemEqOutside [(0x1a28, 0x1a30)] s2 s3 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psInitB1Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]; rw [hs2_19]; intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp [ADDR_SMALL_DIGS] at h)
  -- B2 (`30..32`): digs[6]
  have hstB2 := symRun_reloc psInitB2Sym psIndepInitB2 (CodeAt.sub hc 30 3 (by decide)) s3 hs3pc
    (by dsimp only [Result.obligs, Oblig.all, psInitB2Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs3_5, hs3_19]; decide)
  set s4 := psInitB2Sym.res.st.toState s3 (psInitB2Sym.res.pc.eval s3 + ((base + 0x78#64) - 0x1000#64))
  have hs4pc : s4.pc = base + 0x84#64 := by
    rw [SymState.toState_pc]; dsimp only [psInitB2Sym.res, E.eval]; exact bv_reloc_off base 0x78#64 0x100c#64 0x84#64 (by decide)
  have hs4pr : RegsPreserved [.x6] s3 s4 := regsPreserved_of_sym psPresInitB2 s3 _
  have hs4_5 : s4.getReg .x5 = ADDR_CARRY_REM := (hs4pr .x5 (by simp)).trans hs3_5
  have hs4_19 : s4.getReg .x19 = ADDR_SMALL_DIGS := (hs4pr .x19 (by simp)).trans hs3_19
  have hs4m : MemEqOutside [(0x1a30, 0x1a38)] s3 s4 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psInitB2Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]; rw [hs3_19]; intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp [ADDR_SMALL_DIGS] at h)
  -- B3 (`33..35`): digs[7]
  have hstB3 := symRun_reloc psInitB3Sym psIndepInitB3 (CodeAt.sub hc 33 3 (by decide)) s4 hs4pc
    (by dsimp only [Result.obligs, Oblig.all, psInitB3Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs4_5, hs4_19]; decide)
  set s5 := psInitB3Sym.res.st.toState s4 (psInitB3Sym.res.pc.eval s4 + ((base + 0x84#64) - 0x1000#64))
  have hs5pc : s5.pc = base + 0x90#64 := by
    rw [SymState.toState_pc]; dsimp only [psInitB3Sym.res, E.eval]; exact bv_reloc_off base 0x84#64 0x100c#64 0x90#64 (by decide)
  have hs5pr : RegsPreserved [.x6] s4 s5 := regsPreserved_of_sym psPresInitB3 s4 _
  have hs5_5 : s5.getReg .x5 = ADDR_CARRY_REM := (hs5pr .x5 (by simp)).trans hs4_5
  have hs5_19 : s5.getReg .x19 = ADDR_SMALL_DIGS := (hs5pr .x19 (by simp)).trans hs4_19
  have hs5m : MemEqOutside [(0x1a38, 0x1a40)] s4 s5 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psInitB3Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]; rw [hs4_19]; intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp [ADDR_SMALL_DIGS] at h)
  -- B4 (`36..38`): digs[8]
  have hstB4 := symRun_reloc psInitB4Sym psIndepInitB4 (CodeAt.sub hc 36 3 (by decide)) s5 hs5pc
    (by dsimp only [Result.obligs, Oblig.all, psInitB4Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs5_5, hs5_19]; decide)
  set t := psInitB4Sym.res.st.toState s5 (psInitB4Sym.res.pc.eval s5 + ((base + 0x90#64) - 0x1000#64))
  have htpc : t.pc = base + 0x9c#64 := by
    rw [SymState.toState_pc]; dsimp only [psInitB4Sym.res, E.eval]; exact bv_reloc_off base 0x90#64 0x100c#64 0x9c#64 (by decide)
  have htpr : RegsPreserved [.x6] s5 t := regsPreserved_of_sym psPresInitB4 s5 _
  have htm : MemEqOutside [(0x1a40, 0x1a48)] s5 t := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psInitB4Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]; rw [hs5_19]; intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp [ADDR_SMALL_DIGS] at h)
  -- Combine memory footprints
  have hm2 : MemEqOutside [(0x1a00, 0x1a28)] s s2 :=
    (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
      (hs2m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩))
  have hm3 : MemEqOutside [(0x1a00, 0x1a30)] s s3 :=
    (hm2.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
      (hs3m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩))
  have hm4 : MemEqOutside [(0x1a00, 0x1a38)] s s4 :=
    (hm3.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
      (hs4m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩))
  have hm5 : MemEqOutside [(0x1a00, 0x1a40)] s s5 :=
    (hm4.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
      (hs5m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩))
  have hmAll : MemEqOutside [(0x1a00, 0x1a48)] s t :=
    (hm5.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
      (htm.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩))
  have hsd := smallDigitsOf_getD_eq p
  have hcarAt : ∀ (u : MachineState) (hi : Nat), MemEqOutside [(0x1a00, hi)] s u →
      ∀ (c : Nat) (hc : c < 5), u.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c) + 8#64) = BitVec.ofNat 64 (p.carryRem ⟨c, hc⟩ / 2 ^ 64) :=
    fun u hi hmu c hc => (hmu _ (fun r hr => by
      simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega)).trans (hpm.2.2.2.1 ⟨c, hc⟩).2
  have htail5 : ∀ a, a.toNat < 0x1a20 → t.getMem a = s1.getMem a := fun a ha => by
    rw [htm a (by intro r hr; simp at hr; subst hr; left; omega),
        hs5m a (by intro r hr; simp at hr; subst hr; left; omega),
        hs4m a (by intro r hr; simp at hr; subst hr; left; omega),
        hs3m a (by intro r hr; simp at hr; subst hr; left; omega),
        hs2m a (by intro r hr; simp at hr; subst hr; left; omega)]
  refine ⟨t, Steps.of_eq (((((hstA.trans hstB0).trans hstB1).trans hstB2).trans hstB3).trans hstB4)
      (by dsimp only [psInitASym.res, psInitB0Sym.res, psInitB1Sym.res, psInitB2Sym.res, psInitB3Sym.res, psInitB4Sym.res])
      (by dsimp only [psInitASym.res, psInitB0Sym.res, psInitB1Sym.res, psInitB2Sym.res, psInitB3Sym.res, psInitB4Sym.res]),
    htpc, (htpr .x19 (by simp)).trans hs5_19,
    ((((hs1pr.sgComp (hs2pr.sgWeaken (by decide))).sgComp (hs3pr.sgWeaken (by decide))).sgComp
      (hs4pr.sgWeaken (by decide))).sgComp (hs5pr.sgWeaken (by decide))).sgComp (htpr.sgWeaken (by decide)),
    hmAll, ?_⟩
  intro hp k hk
  have hcar_hi : ∀ (c : Nat) (hc : c < 5),
      (BitVec.ofNat 64 (p.carryRem ⟨c, hc⟩ / 2 ^ 64)) >>> (40 : Nat) = BitVec.ofNat 64 (p.carryRem ⟨c, hc⟩ / 2 ^ 104) := by
    intro c hc; have hlt : p.carryRem ⟨c, hc⟩ < 2 ^ 128 := by simpa using ps_carryRem_lt hp c hc
    rw [bv_srli_toNat, bv_ofNat_toNat_of_lt (by omega : p.carryRem ⟨c, hc⟩ / 2 ^ 64 < 2 ^ 64), Nat.div_div_eq_div_mul]; rfl
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
  · rw [hsd.1 0 (by decide), htail5 _ (by decide), SymState.toState_getMem]; dsimp only [psInitASym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; decide), sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; decide),
      sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; decide), sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; decide)]
    exact hpm.2.2.1 0
  · rw [hsd.1 1 (by decide), htail5 _ (by decide), SymState.toState_getMem]; dsimp only [psInitASym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; decide), sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; decide),
      sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; decide)]
    exact hpm.2.2.1 1
  · rw [hsd.1 2 (by decide), htail5 _ (by decide), SymState.toState_getMem]; dsimp only [psInitASym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; decide), sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; decide)]
    exact hpm.2.2.1 2
  · rw [hsd.1 3 (by decide), htail5 _ (by decide), SymState.toState_getMem]; dsimp only [psInitASym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; decide)]; exact hpm.2.2.1 3
  · rw [hsd.2.1 0 (by decide), htm _ (fun r hr => by simp at hr; subst hr; left; decide),
      hs5m _ (fun r hr => by simp at hr; subst hr; left; decide),
      hs4m _ (fun r hr => by simp at hr; subst hr; left; decide),
      hs3m _ (fun r hr => by simp at hr; subst hr; left; decide), SymState.toState_getMem]
    dsimp only [psInitB0Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_19])]
    dsimp only [E.eval, BinOp.eval, Addr.eval]
    rw [show (40#64 : Word).toNat % 64 = 40 from rfl,
      show (0x1098#64 : Word) = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * 0) + 8#64 from by decide,
      hcarAt s1 0x1a20 hs1m 0 (by decide), hcar_hi 0 (by decide)]
  · rw [hsd.2.1 1 (by decide), htm _ (fun r hr => by simp at hr; subst hr; left; decide),
      hs5m _ (fun r hr => by simp at hr; subst hr; left; decide),
      hs4m _ (fun r hr => by simp at hr; subst hr; left; decide), SymState.toState_getMem]
    dsimp only [psInitB1Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs2_19])]
    dsimp only [E.eval, BinOp.eval, Addr.eval]
    rw [hs2_5, show (40#64 : Word).toNat % 64 = 40 from rfl,
      show (ADDR_CARRY_REM + 24#64 : Word) = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * 1) + 8#64 from by decide,
      hcarAt s2 0x1a28 hm2 1 (by decide), hcar_hi 1 (by decide)]
  · rw [hsd.2.1 2 (by decide), htm _ (fun r hr => by simp at hr; subst hr; left; decide),
      hs5m _ (fun r hr => by simp at hr; subst hr; left; decide), SymState.toState_getMem]
    dsimp only [psInitB2Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs3_19])]
    dsimp only [E.eval, BinOp.eval, Addr.eval]
    rw [hs3_5, show (40#64 : Word).toNat % 64 = 40 from rfl,
      show (ADDR_CARRY_REM + 40#64 : Word) = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * 2) + 8#64 from by decide,
      hcarAt s3 0x1a30 hm3 2 (by decide), hcar_hi 2 (by decide)]
  · rw [hsd.2.1 3 (by decide), htm _ (fun r hr => by simp at hr; subst hr; left; decide), SymState.toState_getMem]
    dsimp only [psInitB3Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs4_19])]
    dsimp only [E.eval, BinOp.eval, Addr.eval]
    rw [hs4_5, show (40#64 : Word).toNat % 64 = 40 from rfl,
      show (ADDR_CARRY_REM + 56#64 : Word) = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * 3) + 8#64 from by decide,
      hcarAt s4 0x1a38 hm4 3 (by decide), hcar_hi 3 (by decide)]
  · rw [hsd.2.1 4 (by decide), SymState.toState_getMem]
    dsimp only [psInitB4Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs5_19])]
    dsimp only [E.eval, BinOp.eval, Addr.eval]
    rw [hs5_5, show (40#64 : Word).toNat % 64 = 40 from rfl,
      show (ADDR_CARRY_REM + 72#64 : Word) = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * 4) + 8#64 from by decide,
      hcarAt s5 0x1a40 hm5 4 (by decide), hcar_hi 4 (by decide)]
  · omega

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
