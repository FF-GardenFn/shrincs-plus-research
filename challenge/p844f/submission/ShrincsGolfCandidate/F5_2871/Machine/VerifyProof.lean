import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.F5_2871.Machine.CommonSub
import ShrincsGolfCandidate.F5_2871.Machine.UnpackSigProof
import ShrincsGolfCandidate.F5_2871.Machine.BgsVerifyProof
import ShrincsGolfCandidate.F5_2871.Machine.HtVerifyProof
import ShrincsGolfCandidate.F5d.DenseAt
import ShrincsGolfCandidate.F5_2871.Machine.GcVerify

/-!
# F5_2871 Top-Level `verify` RV64IM Refinement Proof (`VerifyProof.lean`)

Derived from submission ecf9306b's file of the same name (Apache 2.0), with FF-GardenFn's dense-label change
(submissions 8e750bc8 and c25fe452). Changed for the dense layer labels: word 0
now links to an entry shim (`lui sp, 0x1000; addi sp, sp, -1200; jal zero, unpack_sig`), so `unpack_sig` is entered
with `ra = 0x1004` and `sp = DATA_BASE` as before (the loader's sp is now the image data base, below the decoder's
tables; the steps are `F5d.verify_entry_shim`); the private `verify_init_mem` loses its `sp` conjunct and gains
`DenseAt`; `DenseAt` (the decoder's tables) is carried beside `RodataAt`, across the gate-carry hook, to
`htVerify_spec`, which now takes 94958 steps. The exported verifier statements retain the cycle bound
`568800 = 2844 * 200`.

Composes `unpackSig_spec`, 97-bit counter-mode salt `H_MSG` hashing (`w0 = 3`), the gc-F5 gate-carry hook
`gcHook_spec` (clears answer bits `48..63` in the digest buffer and ORs `hmsgC16` into Merkle slot 41),
the unchanged `checkHMsg_spec` (which then decides `hmsgAcceptLo`), `decodeHMsg_spec`
(`decodeHMsg_gcXor`), `bgsVerify_spec`, and `htVerify_spec` on the spliced signature `gcSig`, on
`VF_CODE_start` (`0x1000#64`, 40 insns), exporting:
- `verify_output`: `(evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).output = if verifyWireF h pk msg raw then some () else none`
- `verify_calls`: `Spec.hashCalls h (submission.run .verify (msg, pk, raw)) = verifyWireCallsF h msg raw`
- `verify_compressions`: `(evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions ≤ VERIFY_COMPS`
- `verify_cycles`: `(evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).cycles ≤ 568800` (`= 2844 * 200`)
- `verify_bounded`: `AllQueriesBounded (submission.run .verify (msg, pk, raw))`

Changed from submission ecd2db1d: use the folded layer fuel and bound the full verifier by 523,195 cycles before its one-cycle halt.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.SigCodec
open ShrincsGolfCandidate.F5_2871.Machine.BgsVerifyProof
open ShrincsGolfCandidate.F5_2871.Machine.HtVerifyProof
open ShrincsGolfCandidate.F5_2871.Machine.GcVerify

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ### Section 1: Monadic Ideal `verifyIdeal` & Exact Semantic / Call / Boundedness Proofs -/

/-- gc-F5: the signature with `c` spliced into `auth[3][7]` (Merkle slot 41); every other field is
unchanged. -/
def gcSig (sig : Sig) (c : Nat) : Sig :=
  { sig with
    ht := fun l =>
      match l with
      | ⟨0, _⟩ => sig.ht ⟨0, by decide⟩
      | ⟨1, _⟩ => sig.ht ⟨1, by decide⟩
      | ⟨2, _⟩ => sig.ht ⟨2, by decide⟩
      | ⟨3, _⟩ => gcSpliceTop (sig.ht ⟨3, by decide⟩) c }

theorem carryCleared_gcSig (sig : Sig) (c : Nat) (hcl : Spec.CarryCleared sig) :
    Spec.CarryCleared (gcSig sig c) := by
  intro l
  fin_cases l
  · exact hcl ⟨0, by decide⟩
  · exact hcl ⟨1, by decide⟩
  · exact hcl ⟨2, by decide⟩
  · exact hcl ⟨3, by decide⟩

def verifyIdeal (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    OracleComp HashSpec Bool :=
  let sig := Wire.decodeSig raw
  if !sig.validTail then pure false
  else
    qQuery (reqHMsgFolded sig.salt msg) >>= fun hmsg =>
    if !hmsgAcceptLo hmsg then pure false
    else
      let d := decodeHMsg hmsg
      let sig' := gcSig sig (hmsgC16 hmsg)
      bgsVerifyIdeal d sig' >>= fun rBgs =>
      htVerifyIdeal d.pos.val pk rBgs sig'

theorem evalWithAnswerFn_verifyIdeal (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    evalWithAnswerFn h (verifyIdeal msg pk raw) = verifyWireF h pk msg raw := by
  have hdec : WireCodec.decodeSig raw = Wire.decodeSig raw := rfl
  unfold verifyIdeal verifyWireF verifyStructF
  rw [hdec]; dsimp only
  cases hvt : (Wire.decodeSig raw).validTail with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    cases hacc : hmsgAcceptLo (h (reqHMsgFolded (Wire.decodeSig raw).salt msg)) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bgsVerifyIdeal,
        evalWithAnswerFn_htVerifyIdeal _ _ _ _ _ (carryCleared_gcSig _ _ (Wire.decode_cleared raw))]
      rfl

theorem hashCalls_verifyIdeal (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    Spec.hashCalls h (verifyIdeal msg pk raw) = verifyWireCallsF h msg raw := by
  have hdec : WireCodec.decodeSig raw = Wire.decodeSig raw := rfl
  unfold verifyIdeal verifyWireCallsF verifyCallsF
  rw [hdec]; dsimp only
  cases hvt : (Wire.decodeSig raw).validTail with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hashCalls_bind, hashCalls_qQuery, evalWithAnswerFn_qQuery]
    cases hacc : hmsgAcceptLo (h (reqHMsgFolded (Wire.decodeSig raw).salt msg)) with
    | false => simp only [Bool.not_false, ↓reduceIte, hashCalls_pure, Nat.add_zero]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hashCalls_bind, hashCalls_bgsVerifyIdeal, evalWithAnswerFn_bgsVerifyIdeal,
        hashCalls_htVerifyIdeal _ _ _ _ _ (carryCleared_gcSig _ _ (Wire.decode_cleared raw)), ← Nat.add_assoc]
      rfl

theorem verifyIdeal_bounded (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    AllQueriesBounded (verifyIdeal msg pk raw) := by
  unfold verifyIdeal
  dsimp only
  split
  · exact trivial
  · refine allQueriesBounded_bind ⟨show (0 : Nat) < 6 by decide, fun _ => trivial⟩ fun hmsg => ?_
    split
    · exact trivial
    · exact allQueriesBounded_bind (bgsVerifyIdeal_bounded _ _) fun rBgs =>
        htVerifyIdeal_bounded _ _ rBgs _

/-! ### Section 2: `VF_CODE_start` Symbolic Basic Blocks & Initial Memory Bridges -/

private theorem vfSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (VF_CODE_start.drop off).take len) (hlen : off + len ≤ VF_CODE_start.length) :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_VF_start off len hlen

private def vfBlkBr1 : List (BitVec 32) := (VF_CODE_start.drop 1).take 1
private def vfBlkHMsg : List (BitVec 32) := (VF_CODE_start.drop 2).take 25
private def vfBlkBr2 : List (BitVec 32) := (VF_CODE_start.drop 29).take 1
private def vfBlkBr3 : List (BitVec 32) := (VF_CODE_start.drop 33).take 1
private def vfBlkOk : List (BitVec 32) := (VF_CODE_start.drop 34).take 2
private def vfBlkFail : List (BitVec 32) := (VF_CODE_start.drop 37).take 2

shrincs_block vfSymBr1 := symRun {} vfBlkBr1 0x1000#64 4
shrincs_block vfSymHMsg := symRun {} vfBlkHMsg 0x1000#64 30
shrincs_block vfSymBr2 := symRun {} vfBlkBr2 0x1000#64 4
shrincs_block vfSymBr3 := symRun {} vfBlkBr3 0x1000#64 4
shrincs_block vfSymOk := symRun {} vfBlkOk 0x1000#64 4
shrincs_block vfSymFail := symRun {} vfBlkFail 0x1000#64 4

private theorem vfIndepBr1 : allPcIndep vfBlkBr1 = true := rfl
private theorem vfIndepHMsg : allPcIndep vfBlkHMsg = true := rfl
private theorem vfIndepBr2 : allPcIndep vfBlkBr2 = true := rfl
private theorem vfIndepBr3 : allPcIndep vfBlkBr3 = true := rfl
private theorem vfIndepOk : allPcIndep vfBlkOk = true := rfl
private theorem vfIndepFail : allPcIndep vfBlkFail = true := rfl

private theorem vfMemNilBr1 : vfSymBr1.res.st.mem = [] := rfl
private theorem vfMemNilBr2 : vfSymBr2.res.st.mem = [] := rfl
private theorem vfMemNilBr3 : vfSymBr3.res.st.mem = [] := rfl
private theorem vfMemNilOk : vfSymOk.res.st.mem = [] := rfl
private theorem vfMemNilFail : vfSymFail.res.st.mem = [] := rfl

private theorem sigChainNode_gcSig (sig : Sig) (c : Nat) (i : Fin N_CHAIN) :
    sigChainNode (gcSig sig c) i = sigChainNode sig i := by
  unfold sigChainNode; rfl

private theorem sigMerkleNode_gcSig_ne (sig : Sig) (c : Nat) (j : Fin N_MERKLE) (hj : j.val ≠ 40) :
    sigMerkleNode (gcSig sig c) j = sigMerkleNode sig j := by
  have hj41 := j.isLt; unfold N_MERKLE at hj41
  unfold sigMerkleNode
  by_cases h0 : j.val < 4
  · rw [dif_pos h0, dif_pos h0]; rfl
  rw [dif_neg h0, dif_neg h0]
  by_cases h1 : j.val < 14
  · rw [dif_pos h1, dif_pos h1]; rfl
  rw [dif_neg h1, dif_neg h1]
  by_cases h2 : j.val < 24
  · rw [dif_pos h2, dif_pos h2]; rfl
  rw [dif_neg h2, dif_neg h2]
  by_cases h3 : j.val < 33
  · rw [dif_pos h3, dif_pos h3]; rfl
  rw [dif_neg h3, dif_neg h3]
  show (gcSpliceTop (sig.ht ⟨3, by decide⟩) c).auth _ = _
  unfold gcSpliceTop
  dsimp only
  have hk : ¬ (j.val - 33 = 7) := by omega
  rw [if_neg hk]

private theorem sigMerkleNode_gcSig_40 (sig : Sig) (c : Nat) :
    sigMerkleNode (gcSig sig c) ⟨40, by decide⟩ = gcSplice (sigMerkleNode sig ⟨40, by decide⟩) c := rfl

/-- `SigInMem` across the gate-carry hook: Merkle slot 41 `lo64` (`0x3600`) gets `c` OR-ed in (the
`gcSplice` of `auth[3][7]`); the digest word `0x1060` lies outside the signature arrays. -/
theorem sigInMem_gcSig {s t : MachineState} {sig : Sig} (hs : SigInMem s sig) (c : Nat)
    (h41 : t.getMem 0x3600#64 = s.getMem 0x3600#64 ||| BitVec.ofNat 64 (c % 2 ^ GC_BITS))
    (hm : MemEqOutside [(0x1060, 0x1068), (0x3600, 0x3608)] s t) :
    SigInMem t (gcSig sig c) := by
  obtain ⟨hC, hM, hs0, hs8, hs16, hctr⟩ := hs
  have hout : ∀ a : Word, (a.toNat < 0x1060 ∨ 0x1068 ≤ a.toNat) → (a.toNat < 0x3600 ∨ 0x3608 ≤ a.toNat) →
      t.getMem a = s.getMem a := fun a h1 h2 => hm a (fun rng hrng => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl
    · exact h1
    · exact h2)
  refine ⟨fun i => ?_, fun j => ?_, ?_, ?_, ?_, fun l => ?_⟩
  · have hi := i.isLt; unfold N_CHAIN at hi
    rw [sigChainNode_gcSig]
    obtain ⟨h0, h8, h16⟩ := hC i
    refine ⟨?_, ?_, ?_⟩
    · rw [hout _ (by right; simp [ADDR_NARR, BitVec.toNat_add]; omega)
        (by left; simp [ADDR_NARR, BitVec.toNat_add]; omega)]; exact h0
    · rw [hout _ (by right; simp [ADDR_NARR, BitVec.toNat_add]; omega)
        (by left; simp [ADDR_NARR, BitVec.toNat_add]; omega)]; exact h8
    · rw [hout _ (by right; simp [ADDR_NARR, BitVec.toNat_add]; omega)
        (by left; simp [ADDR_NARR, BitVec.toNat_add]; omega)]; exact h16
  · have hj := j.isLt; unfold N_MERKLE at hj
    by_cases hj40 : j.val = 40
    · have hjeq : j = ⟨40, by decide⟩ := Fin.ext hj40
      subst hjeq
      rw [sigMerkleNode_gcSig_40]
      obtain ⟨h0, h8, h16⟩ := hM ⟨40, by decide⟩
      have h0' : s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 40))) =
          (sigMerkleNode sig ⟨40, by decide⟩).1 := h0
      refine ⟨?_, ?_, ?_⟩
      · have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 40)) = 0x3600#64 := by decide
        show t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 40))) =
          (sigMerkleNode sig ⟨40, by decide⟩).1 ||| BitVec.ofNat 64 (c % 2 ^ GC_BITS)
        rw [ha, h41, ← ha, h0']
      · show t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 40) + 8)) = _
        rw [hout _ (by decide) (by decide)]; exact h8
      · show t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 40) + 16)) = _
        rw [hout _ (by decide) (by decide)]; exact h16
    · rw [sigMerkleNode_gcSig_ne sig c j hj40]
      obtain ⟨h0, h8, h16⟩ := hM j
      have hj' : j.val < 40 := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hout _ (by right; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)
          (by left; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)]; exact h0
      · rw [hout _ (by right; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)
          (by left; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)]; exact h8
      · rw [hout _ (by right; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)
          (by left; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)]; exact h16
  · rw [hout _ (by decide) (by decide)]; exact hs0
  · rw [hout _ (by decide) (by decide)]; exact hs8
  · rw [hout _ (by decide) (by decide)]; exact hs16
  · have hl := l.isLt
    have hctr_eq : ((gcSig sig c).ht l).ctr = (sig.ht l).ctr := by fin_cases l <;> rfl
    rw [hctr_eq, hout _ (by right; simp [ADDR_CTRS, BitVec.toNat_add]; omega)
      (by left; simp [ADDR_CTRS, BitVec.toNat_add]; omega)]
    exact hctr l

private theorem w0HMsgFolded_rv64 : (0#64 <<< 8) ||| 3#64 = w0HMsgFolded := by
  unfold w0HMsgFolded; decide

private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

/-- A register write leaves every byte as it was (used instead of a `change` through `setReg`, which made the kernel
evaluate the loader's table writes). -/
private theorem getByte_setReg' (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [MachineState.getMem_setReg]

/-- The initial state (restated for the dense data: the base's `sp = DATA_BASE` conjunct is gone, the loader's sp
is `IMAGE_DATA_BASE` and the entry shim sets `DATA_BASE`; `DenseAt` is new). -/
private theorem verify_init_mem (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    let s0 := initialState submission .verify (msg, pk, raw)
    s0.pc = 0x1000#64 ∧
    RodataAt s0 ∧
    F5d.DenseAt s0 ∧
    readBuffer s0 80 SIG_BYTES = raw ∧
    (∀ i : Nat, i < 4 → s0.getByte (BitVec.ofNat 64 (80 + SIG_BYTES + i)) = 0#8) ∧
    s0.getMem 0x20#64 = (unpackNode16 pk).1 ∧
    s0.getMem 0x28#64 = (unpackNode16 pk).2 ∧
    s0.getMem 0x30#64 = msg.extractLsb' 0 64 ∧
    s0.getMem 0x38#64 = msg.extractLsb' 64 64 ∧
    s0.getMem 0x40#64 = msg.extractLsb' 128 64 ∧
    s0.getMem 0x48#64 = msg.extractLsb' 192 64 := by
  set s0 := initialState submission .verify (msg, pk, raw) with hs0
  have hfold : s0 = ((((Riscv.initialMachine.writeBytesAsWords IMAGE_DATA_BASE denseData).writeBytesAsWords
      48#64 (bytes msg)).writeBytesAsWords 32#64 (bytes pk)).writeBytesAsWords
      80#64 (bytes raw)).setReg .x2 IMAGE_DATA_BASE := initialState_verify_eq msg pk raw
  have hpc0 : s0.pc = 0x1000#64 :=
    (congrArg MachineState.pc hfold).trans (by
      simp only [MachineState.pc_setReg, pc_writeBytesAsWords] <;> rfl)
  set sA := Riscv.initialMachine.writeBytesAsWords IMAGE_DATA_BASE denseData
  set sB := sA.writeBytesAsWords 48#64 (bytes msg)
  set sC := sB.writeBytesAsWords 32#64 (bytes pk)
  set sD := sC.writeBytesAsWords 80#64 (bytes raw)
  have hs0_eq : s0 = sD.setReg .x2 IMAGE_DATA_BASE := hfold
  have hraw0 : readBuffer s0 80 SIG_BYTES = raw := by
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [readBuffer_getLsbD s0 80 SIG_BYTES bit hbit]
    have hbyte : s0.getByte (BitVec.ofNat 64 (80 + bit / 8)) = raw.extractLsb' (8 * (bit / 8)) 8 := by
      rw [hs0_eq, getByte_setReg']
      have := getByte_writeBytesAsWords_bytes sC 80#64 raw (by decide) (by decide) (bit / 8) (by unfold SIG_BYTES at hbit ⊢; omega)
      simpa only [show (80#64 : Word) + BitVec.ofNat 64 (bit / 8) = BitVec.ofNat 64 (80 + bit / 8) by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold SIG_BYTES at hbit; omega] using this
    rw [hbyte, BitVec.getLsbD_extractLsb']
    simp only [show bit % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (bit / 8) + bit % 8 = bit by omega]
  -- The 4 bytes after the 2844-byte signature (the zero padding of the last word written) are 0.
  have hpad0 : ∀ i : Nat, i < 4 → s0.getByte (BitVec.ofNat 64 (80 + SIG_BYTES + i)) = 0#8 := fun i hi => by
    rw [hs0_eq, getByte_setReg']
    have := getByte_writeBytesAsWords_bytes_pad2844 sC raw i hi
    simpa only [show (80#64 : Word) + BitVec.ofNat 64 (2844 + i) = BitVec.ofNat 64 (80 + SIG_BYTES + i) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold SIG_BYTES; omega] using this
  have hmemCD : ∀ a : Word, a.toNat < 80 → s0.getMem a = sC.getMem a := fun a ha => by
    rw [hs0_eq, MachineState.getMem_setReg]
    exact getMem_writeBytesAsWords_ne sC 80#64 (bytes raw) a fun k hk heq => by
      have := congrArg BitVec.toNat heq
      simp [bytes, SIG_BYTES] at hk
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hmemBC : ∀ a : Word, 48 ≤ a.toNat → a.toNat < 80 → sC.getMem a = sB.getMem a := fun a h1 h2 =>
    getMem_writeBytesAsWords_ne sB 32#64 (bytes pk) a fun k hk heq => by
      have := congrArg BitVec.toNat heq
      simp [bytes] at hk
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hpk_b : ∀ i < 16, sC.getByte (32#64 + BitVec.ofNat 64 i) = pk.extractLsb' (8 * i) 8 :=
    fun i hi => getByte_writeBytesAsWords_bytes sB 32#64 pk (by decide) (by decide) i hi
  have hmsg_b : ∀ i < 32, sB.getByte (48#64 + BitVec.ofNat 64 i) = msg.extractLsb' (8 * i) 8 :=
    fun i hi => getByte_writeBytesAsWords_bytes sA 48#64 msg (by decide) (by decide) i hi
  refine ⟨hpc0, rodataAt_initial_verify msg pk raw, F5d.denseAt_initial_verify msg pk raw, hraw0, hpad0,
    by rw [hmemCD 0x20#64 (by decide)]; simpa [unpackNode16] using getMem_of_getByte sC 32#64 pk (by decide) (by decide) hpk_b 0 (by decide),
    by rw [hmemCD 0x28#64 (by decide)]; simpa [unpackNode16] using getMem_of_getByte sC 32#64 pk (by decide) (by decide) hpk_b 1 (by decide),
    by rw [hmemCD 0x30#64 (by decide), hmemBC 0x30#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 0 (by decide),
    by rw [hmemCD 0x38#64 (by decide), hmemBC 0x38#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 1 (by decide),
    by rw [hmemCD 0x40#64 (by decide), hmemBC 0x40#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 2 (by decide),
    by rw [hmemCD 0x48#64 (by decide), hmemBC 0x48#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 3 (by decide)⟩

/-! ### Section 3: Full `verify_execSim` & Exported Verification Theorems -/

theorem verify_execSim (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    ExecSim
      (fun exec ok blks calls =>
        exec.exit = (if ok then .success else .failure) ∧
        exec.compressions ≤ VERIFY_COMPS ∧
        exec.cycles ≤ 568800 ∧
        blks ≤ VERIFY_COMPS ∧
        calls = calls)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify (msg, pk, raw)))
      (verifyIdeal msg pk raw) := by
  set s0 := initialState submission .verify (msg, pk, raw) with hs0
  set sig := Wire.decodeSig raw with hsig_def
  obtain ⟨hs0_pc, hro0, hden0, hraw0, hpad0, hpk0_0, hpk8_0, hm0_0, hm8_0, hm16_0, hm24_0⟩ :=
    verify_init_mem msg pk raw
  -- Helper: from `ver_fail` (`0x1094`) to halt ECALL at `0x109c` with `t0 = 1, a0 = 1`
  have hfailHalt : ∀ (u : MachineState), u.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 37) →
      ∃ v, Steps verifyImage u 2 2 v ∧
        fetch verifyImage v = some (.base .ECALL) ∧ v.getReg .x5 = 1#64 ∧ v.getReg .x10 = 1#64 := fun u hupc => by
    have hst := symRun_reloc vfSymFail vfIndepFail (vfSub 37 2 vfBlkFail rfl (by decide)) u hupc
      (by simp [Result.obligs, vfSymFail.res, Oblig.all])
    set v := vfSymFail.res.st.toState u (vfSymFail.res.pc.eval u + ((0x1000#64 + BitVec.ofNat 64 (4 * 37)) - 0x1000#64)) with hv
    have hv_pc : v.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 39) := by rw [hv, SymState.toState_pc]; simp only [vfSymFail.res, E.eval]; decide
    refine ⟨v, Steps.of_eq hst (by simp [vfSymFail.res]) (by simp [vfSymFail.res]),
      by rw [CodeAt.fetch_at codeAt_VF_start 39 0x00000073#32 rfl v hv_pc, decode_ecall],
      by rw [hv, SymState.toState_getReg]; simp [vfSymFail.res, RegFile.get, E.eval],
      by rw [hv, SymState.toState_getReg]; simp [vfSymFail.res, RegFile.get, E.eval]⟩
  -- `[0]` `jal ra, vf_entry_shim`, then the shim `[318..320]` (`sp = DATA_BASE`) and `jal zero, unpack_sig`:
  -- `unpack_sig` is entered with `ra = 0x1004` and `sp = DATA_BASE`, as after the base's word 0
  obtain ⟨s0a, hstEnt, hs0a_pc, hs0a_1, hs0a_2, -, hmem0a⟩ := F5d.verify_entry_shim s0 hs0_pc
  have hraw0a : readBuffer s0a 80 SIG_BYTES = raw := by
    rw [← hraw0]; apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [readBuffer_getLsbD s0a 80 SIG_BYTES bit hbit, readBuffer_getLsbD s0 80 SIG_BYTES bit hbit]
    unfold MachineState.getByte; rw [hmem0a]
  have hpad0a : ∀ i : Nat, i < 4 → s0a.getByte (BitVec.ofNat 64 (80 + SIG_BYTES + i)) = 0#8 := fun i hi => by
    rw [← hpad0 i hi]; unfold MachineState.getByte; rw [hmem0a]
  obtain ⟨stU, cycU, s1, hstU_le, hcycU_le, hstU, hs1_pc, hs1_10, hs1_sig, hregU, hmemU⟩ :=
    unpackSig_spec s0a hs0a_pc hs0a_2 raw hraw0a hpad0a
  have hs1_pc' : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc, hs0a_1]; decide
  -- `[1]` `bnez a0, ver_fail`
  have hstB1 := symRun_reloc vfSymBr1 vfIndepBr1 (vfSub 1 1 vfBlkBr1 rfl (by decide)) s1 hs1_pc'
    (by simp [Result.obligs, vfSymBr1.res, Oblig.all])
  set s2 := vfSymBr1.res.st.toState s1 (vfSymBr1.res.pc.eval s1 + ((0x1000#64 + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs2
  have hregB1 : ∀ r, s2.getReg r = s1.getReg r := fun r => by rw [hs2, SymState.toState_getReg]; cases r <;> rfl
  have hmemB1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vfMemNilBr1 s1 _
  -- Cycles through H_MSG: 4 + 51000 + 1 + 25 + 130 = 51160. Through BGS:
  -- 1 + 11 + 16 + 1 + 1 + 7000 + 1 + 100000 = 107031 more.
  -- Calling ht_verify, its 365000-cycle contract, three exit instructions and HALT add 365005.
  have hsim : SimRun verifyImage s0 (verifyIdeal msg pk raw) 170524
      (fun t ok c =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
        c.steps ≤ 170524 ∧ c.cycles ≤ 523195 ∧ c.blocks ≤ VERIFY_COMPS) := by
    unfold verifyIdeal
    change SimRun verifyImage s0 (if !sig.validTail then pure false else _) 170524 _
    cases hvt : sig.validTail with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hs2_pc : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 37) := by
        rw [hs2, SymState.toState_pc]; simp only [vfSymBr1.res, E.eval, CmpOp.eval, bne, hs1_10, ← hsig_def, hvt, Bool.false_eq_true, ↓reduceIte]; decide
      obtain ⟨t, hstF, hft, ht5, ht10⟩ := hfailHalt s2 hs2_pc
      exact (SimRun.of_steps_val false (((hstEnt.trans hstU).trans hstB1).trans hstF)).conseq
        (by simp [vfSymBr1.res]; omega) (by
        rintro t' ok c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hft, ht5, ht10, by simp [vfSymBr1.res]; omega,
          by simp [vfSymBr1.res]; omega, by dsimp only; unfold VERIFY_COMPS; omega⟩)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsig1 : SigInMem s1 sig := hs1_sig hvt
      have hsig2 : SigInMem s2 sig := SigInMem.of_memEqOutside hsig1 (ranges := []) (fun a _ => hmemB1 a) (fun _ h => by cases h)
      have hs2_pc : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by
        rw [hs2, SymState.toState_pc]; simp only [vfSymBr1.res, E.eval, CmpOp.eval, bne, hs1_10, ← hsig_def, hvt, ↓reduceIte]; decide
      have hs2_2 : s2.getReg .x2 = DATA_BASE := by
        rw [hregB1, hregU .x2 (by decide), hs0a_2]
      have hmem02_lo : ∀ a : Word, a.toNat < 80 → s2.getMem a = s0.getMem a := fun a ha => by
        rw [hmemB1, hmemU a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl <;> (left; simp only [ADDR_SALT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, US_SP_FRAME, BitVec.toNat_ofNat]; omega)),
          hmem0a]
      have hro2 : RodataAt s2 := hro0.of_memEqOutside
        (fun a ha => by rw [hmemB1, hmemU a ha, hmem0a])
        (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl <;> decide)
      have hden2 : F5d.DenseAt s2 := hden0.of_memEq
        (fun a ha => by rw [hmemB1, hmemU a ha, hmem0a])
        (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl <;> decide)
      -- `[2..26]` prepare `reqHMsgFolded sig.salt msg`
      have hstHM := symRun_reloc vfSymHMsg vfIndepHMsg (vfSub 2 25 vfBlkHMsg rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, vfSymHMsg.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
      set s3 := vfSymHMsg.res.st.toState s2 (vfSymHMsg.res.pc.eval s2 + ((0x1000#64 + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hs3
      have hs3_pc : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 27) := by
        rw [hs3, SymState.toState_pc]; simp only [vfSymHMsg.res, E.eval]; decide
      have hregHM : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] s2 s3 := SymState.regsPreserved (by decide) s2 _
      have hmemHM : MemEqOutside hashBufRange s2 s3 := by
        rw [hs3]; apply SymState.memEqOutside s2 _
        intro kv hkv a ha; have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
        simp only [vfSymHMsg.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; have := congrArg BitVec.toNat heq; simp at h0 this; omega)
      have hf_ec : fetch verifyImage s3 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at codeAt_VF_start 27 0x00000073#32 rfl s3 hs3_pc, decode_ecall]
      have hs3_5 : s3.getReg .x5 = 0#64 := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval]
      have hs3_10 : s3.getReg .x10 = ADDR_HBUF := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval, ADDR_HBUF]
      have hs3_11 : s3.getReg .x11 = 64#64 := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval]
      have hs3_12 : s3.getReg .x12 = ADDR_DIG := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval, ADDR_DIG]
      have hv_ec : hashArgumentsValid s3 = true :=
        hashArgumentsValid_of s3 ADDR_HBUF ADDR_DIG 1 hs3_10 hs3_11 hs3_12 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hq_ec : hashInput s3 = reqHMsgFolded sig.salt msg := by
        unfold reqHMsgFolded
        apply hashInput_eq_qBlock1 s3 ADDR_HBUF hs3_10 hs3_11 (by decide) (by decide)
        · rw [hs3, SymState.toState_getMem]
          simp only [vfSymHMsg.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF,
            show (4272#64 : Word) = ADDR_SALT + 16#64 from rfl, hsig2.2.2.2.2.1,
            show (8#64 : Word).toNat % 64 = 8 from rfl, ↓reduceIte]
          first | exact w0HMsgFolded_rv64 | (unfold w0HMsgFolded; decide) | rfl
        · rw [hs3, SymState.toState_getMem]; simp [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
        · rw [hs3, SymState.toState_getMem]
          simp only [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
            show (4256#64 : Word) = ADDR_SALT from rfl, hsig2.2.2.1, BitVec.add_zero, ↓reduceIte]
          rfl
        · rw [hs3, SymState.toState_getMem]
          simp only [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
            show (4264#64 : Word) = ADDR_SALT + 8#64 from rfl, hsig2.2.2.2.1, ↓reduceIte]
          rfl
        · rw [hs3, SymState.toState_getMem]; simp [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem02_lo 0x30#64 (by decide), hs0, hm0_0]
        · rw [hs3, SymState.toState_getMem]; simp [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem02_lo 0x38#64 (by decide), hs0, hm8_0]
        · rw [hs3, SymState.toState_getMem]; simp [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem02_lo 0x40#64 (by decide), hs0, hm16_0]
        · rw [hs3, SymState.toState_getMem]; simp [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem02_lo 0x48#64 (by decide), hs0, hm24_0]
      have hpreHash := SimRun.steps_then (((hstEnt.trans hstU).trans hstB1).trans hstHM)
        (SimRun.of_hash hf_ec hs3_5 hv_ec hq_ec)
      refine (SimRun.bind_flat hpreHash (m₂ := 127493) (fun s4 hmsg c1 hP1 _ => by
        obtain ⟨c1', ⟨rfl, rfl⟩, _, hc1_eq⟩ := hP1
        have hs4_pc : (writeHash s3 hmsg).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 28) := by
          rw [writeHash_pc, hs3_pc]; decide
        have hmem24 : MemEqOutside [(0x1000, 0x1080)] s2 (writeHash s3 hmsg) := fun a ha => by
          have h0 := ha (0x1000, 0x1080) (by simp)
          rw [writeHash_getMem_ne s3 hmsg a, hmemHM a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; omega)]
          all_goals (rw [hs3_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_DIG] at this; omega)
        have hro4 : RodataAt (writeHash s3 hmsg) := hro2.of_memEqOutside hmem24 (fun rng hrng => by simp at hrng; subst hrng; decide)
        have hden4 : F5d.DenseAt (writeHash s3 hmsg) := hden2.of_memEq hmem24 (fun rng hrng => by simp at hrng; subst hrng; decide)
        have hsig4 : SigInMem (writeHash s3 hmsg) sig := SigInMem.of_memEqOutside hsig2 hmem24 (fun rng hrng => by simp at hrng; subst hrng; decide)
        have hw4 := writeHash_getMem_words s3 hmsg; rw [hs3_12] at hw4
        -- `[28]` JAL `gc_hook` (gc-F5): clears answer bits `48..63`, ORs `hmsgC16 hmsg` into slot 41,
        -- then tail-calls the unchanged `check_hmsg`, which returns to `[29]`
        have hfjC : fetch verifyImage (writeHash s3 hmsg) = some (.base (.JAL .x1 4688#21)) := by
          rw [CodeAt.fetch_at codeAt_VF_start 28 0x250010ef#32 rfl _ hs4_pc]; rfl
        have hstJC := Steps.of_jal_ra hfjC
        set s4a := ((writeHash s3 hmsg).setReg .x1 ((writeHash s3 hmsg).pc + 4#64)).setPC ((writeHash s3 hmsg).pc + signExtend21 4688#21) with hs4a
        have hmem4a : ∀ a, s4a.getMem a = (writeHash s3 hmsg).getMem a := fun a => by rw [hs4a, jal_getMem]
        obtain ⟨s4h, hstHk, hs4h_pc, hs4h_dig, hs4h_41, hmemHk, hregHk⟩ :=
          gcHook_spec s4a (by change (writeHash s3 hmsg).pc + _ = _; rw [hs4_pc]; decide)
        have hhkOut : ∀ a : Word, (a.toNat < 0x1060 ∨ 0x1068 ≤ a.toNat) → (a.toNat < 0x3600 ∨ 0x3608 ≤ a.toNat) →
            s4h.getMem a = (writeHash s3 hmsg).getMem a := fun a h1 h2 => by
          rw [hmemHk a (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · exact h1
            · exact h2), hmem4a]
        have hw0' : s4h.getMem ADDR_DIG = (gcXor (hmsgC16 hmsg) hmsg).extractLsb' 0 64 := by
          show s4h.getMem 0x1060#64 = _
          rw [hs4h_dig, hmem4a, show (0x1060#64 : Word) = ADDR_DIG from rfl, hw4.1, w0_gcXor_self]
        have hw1' : s4h.getMem (ADDR_DIG + 8#64) = (gcXor (hmsgC16 hmsg) hmsg).extractLsb' 64 64 := by
          rw [hhkOut _ (by decide) (by decide), hw4.2.1, extractLsb_gcXor_hi _ _ 64 64 (le_refl _)]
        have hw2' : s4h.getMem (ADDR_DIG + 16#64) = (gcXor (hmsgC16 hmsg) hmsg).extractLsb' 128 64 := by
          rw [hhkOut _ (by decide) (by decide), hw4.2.2.1, extractLsb_gcXor_hi _ _ 128 64 (by decide)]
        have hw3' : s4h.getMem (ADDR_DIG + 24#64) = (gcXor (hmsgC16 hmsg) hmsg).extractLsb' 192 64 := by
          rw [hhkOut _ (by decide) (by decide), hw4.2.2.2, extractLsb_gcXor_hi _ _ 192 64 (by decide)]
        have hro4h : RodataAt s4h := (rodataAt_of_memEq hro4 hmem4a).of_memEqOutside hmemHk (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> decide)
        have hden4h : F5d.DenseAt s4h := (hden4.of_getMem_eq fun a _ _ => hmem4a a).of_memEq hmemHk (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> decide)
        have hc16w : BitVec.ofNat 64 (hmsgC16 hmsg % 2 ^ GC_BITS) = s4a.getMem 0x1060#64 >>> 48 := by
          rw [Nat.mod_eq_of_lt (hmsgC16_lt hmsg), hmsgC16_eq_w0, hmem4a, show (0x1060#64 : Word) = ADDR_DIG from rfl, hw4.1]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
        have hsig4h : SigInMem s4h (gcSig sig (hmsgC16 hmsg)) :=
          sigInMem_gcSig (SigInMem.of_memEqOutside (ranges := []) hsig4 (fun a _ => hmem4a a) (fun _ h => by cases h))
            (hmsgC16 hmsg) (by rw [hs4h_41, hc16w]) hmemHk
        have hs4h_x1 : s4h.getReg .x1 = (writeHash s3 hmsg).pc + 4#64 := by
          rw [hregHk .x1 (by decide), hs4a, jal_getReg_x1]
        obtain ⟨stC, s5, hstC_le, hstC, hs5_pc, hs5_10, hregC, hmemC⟩ :=
          checkHMsg_spec codeAt_VF_check_hmsg s4h hro4h hs4h_pc (gcXor (hmsgC16 hmsg) hmsg) hw0' hw2' hw3'
        have hs5_10' : s5.getReg .x10 = (if hmsgAcceptLo hmsg then 1#64 else 0#64) := hs5_10
        have hs5_pc' : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 29) := by
          rw [hs5_pc, hs4h_x1, hs4_pc]; decide
        -- `[29]` `beqz a0, ver_fail`
        have hstB2 := symRun_reloc vfSymBr2 vfIndepBr2 (vfSub 29 1 vfBlkBr2 rfl (by decide)) s5 hs5_pc'
          (by simp [Result.obligs, vfSymBr2.res, Oblig.all])
        set s6 := vfSymBr2.res.st.toState s5 (vfSymBr2.res.pc.eval s5 + ((0x1000#64 + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hs6
        have hregB2 : ∀ r, s6.getReg r = s5.getReg r := fun r => by rw [hs6, SymState.toState_getReg]; cases r <;> rfl
        have hmemB2 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil vfMemNilBr2 s5 _
        have hmem46 : ∀ a, s6.getMem a = s4h.getMem a := fun a => (hmemB2 a).trans (hmemC a)
        cases hacc : hmsgAcceptLo hmsg with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          have hs6_pc : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 37) := by
            rw [hs6, SymState.toState_pc]; simp only [vfSymBr2.res, E.eval, CmpOp.eval, bne, hs5_10', hacc, Bool.false_eq_true, ↓reduceIte]; decide
          obtain ⟨t, hstF, hft, ht5, ht10⟩ := hfailHalt s6 hs6_pc
          exact (SimRun.of_steps_val false ((((hstJC.trans hstHk).trans hstC).trans hstB2).trans hstF)).conseq
            (by simp [vfSymBr2.res]; omega) (by
            rintro t' ok c2 ⟨rfl, rfl, rfl⟩ _
            exact ⟨hft, ht5, ht10,
              by rw [hc1_eq]; simp only [ExecCost.add, vfSymBr1.res, vfSymHMsg.res, vfSymBr2.res]; omega,
              by rw [hc1_eq]; simp only [ExecCost.add, vfSymBr1.res, vfSymHMsg.res, vfSymBr2.res, ORACLE_QUERY_RISCV_CYCLES, reqHMsgFolded, qBlock1, Query.blocks]; omega,
              by rw [hc1_eq]; simp only [ExecCost.add, reqHMsgFolded, qBlock1, Query.blocks, VERIFY_COMPS]; omega⟩)
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hs6_pc : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 30) := by
            rw [hs6, SymState.toState_pc]; simp only [vfSymBr2.res, E.eval, CmpOp.eval, bne, hs5_10', hacc, ↓reduceIte]; decide
          have hs6_2 : s6.getReg .x2 = DATA_BASE := by
            rw [hregB2, hregC .x2 (by decide), hregHk .x2 (by decide), hs4a, jal_getReg_ne _ _ _ (by decide), writeHash_getReg, hregHM .x2 (by decide), hs2_2]
          -- `[30]` JAL `decode_hmsg`
          have hfjD : fetch verifyImage s6 = some (.base (.JAL .x1 672#21)) := by
            rw [CodeAt.fetch_at codeAt_VF_start 30 0x2a0000ef#32 rfl s6 hs6_pc]; rfl
          have hstJD := Steps.of_jal_ra hfjD
          set s6a := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 672#21) with hs6a
          obtain ⟨stD, cycD, s7, hstD_le, hcycD_le, hstD, hs7_pc, hd7, hregD, hmemD⟩ :=
            decodeHMsg_spec codeAt_VF_unrank_shape codeAt_VF_decode_hmsg s6a
              (rodataAt_of_memEq hro4h hmem46) (by change s6.pc + _ = _; rw [hs6_pc]; decide)
              DATA_BASE (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6_2]) (by decide) (by decide) (by decide)
              (gcXor (hmsgC16 hmsg) hmsg) (by rw [hs6a, jal_getMem, hmem46]; exact hw0') (by rw [hs6a, jal_getMem, hmem46]; exact hw1')
              (by rw [hs6a, jal_getMem, hmem46]; exact hw2') (by rw [hs6a, jal_getMem, hmem46]; exact hw3')
          rw [decodeHMsg_gcXor] at hd7
          have hs7_pc' : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 31) := by
            rw [hs7_pc, hs6a, jal_getReg_x1, hs6_pc]; decide
          have hs7_2 : s7.getReg .x2 = DATA_BASE := by
            rw [hregD .x2 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hs6_2]
          have hro7 : RodataAt s7 := (rodataAt_of_memEq hro4h hmem46).of_memEqOutside
            (fun a ha => by rw [hmemD a ha, hs6a, jal_getMem])
            (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
          have hden7 : F5d.DenseAt s7 := (hden4h.of_getMem_eq fun a _ _ => hmem46 a).of_memEq
            (fun a ha => by rw [hmemD a ha, hs6a, jal_getMem])
            (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
          have hsig7 : SigInMem s7 (gcSig sig (hmsgC16 hmsg)) := SigInMem.of_memEqOutside
            (SigInMem.of_memEqOutside (ranges := []) hsig4h (fun a _ => hmem46 a) (fun _ h => by cases h))
            (fun a ha => by rw [hmemD a ha, hs6a, jal_getMem])
            (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
          have hpk7 : s7.getMem 0x20#64 = (unpackNode16 pk).1 ∧ s7.getMem 0x28#64 = (unpackNode16 pk).2 := by
            have hlt : ∀ a : Word, a.toNat < 80 → s7.getMem a = s0.getMem a := fun a ha => by
              rw [hmemD a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> (left; simp only [DATA_BASE, BitVec.toNat_ofNat]; omega)),
                hs6a, jal_getMem, hmem46, hhkOut a (Or.inl (by omega)) (Or.inl (by omega)),
                hmem24 a (fun rng hrng => by simp at hrng; subst hrng; left; omega), hmem02_lo a ha]
            exact ⟨(hlt 0x20#64 (by decide)).trans hpk0_0, (hlt 0x28#64 (by decide)).trans hpk8_0⟩
          -- `[31]` JAL `bgs_verify`
          have hfjB : fetch verifyImage s7 = some (.base (.JAL .x1 2560#21)) := by
            rw [CodeAt.fetch_at codeAt_VF_start 31 0x201000ef#32 rfl s7 hs7_pc']; rfl
          have hstJB := Steps.of_jal_ra hfjB
          set s7a := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 2560#21) with hs7a
          have hbgs := bgsVerify_spec (decodeHMsg hmsg) (gcSig sig (hmsgC16 hmsg)) s7a
            (by change s7.pc + _ = _; rw [hs7_pc']; decide)
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7_2])
            (rodataAt_of_memEq hro7 fun _ => rfl)
            (hd7.of_memEqOutside (ranges := []) (fun _ _ => rfl) (fun _ h => by cases h))
            (SigInMem.of_memEqOutside (ranges := []) hsig7 (fun _ _ => rfl) (fun _ h => by cases h))
          have hpreBgs := SimRun.steps_then ((((((hstJC.trans hstHk).trans hstC).trans hstB2).trans hstJD).trans hstD).trans hstJB) hbgs
          refine (SimRun.bind_flat hpreBgs (m₂ := 94962) (fun s8 rBgs c2 hP2 _ => by
            obtain ⟨c2', ⟨hs8_pc, hcl0, hcl8, hcl16, hcl24, hregB, hmemB, hc2_st, hc2_cyc, hc2_blk, _⟩, _, hc2_eq⟩ := hP2
            have hs8_pc' : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 32) := by
              rw [hs8_pc, hs7a, jal_getReg_x1, hs7_pc']; decide
            have hs8_2 : s8.getReg .x2 = DATA_BASE := by
              rw [hregB .x2 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide), hs7_2]
            have hro8 : RodataAt s8 := (rodataAt_of_memEq hro7 fun _ => rfl).of_memEqOutside hmemB
              (fun rng hrng => by simp only [bgsVerifyMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
            have hden8 : F5d.DenseAt s8 := (hden7.of_getMem_eq fun _ _ _ => rfl).of_memEq hmemB
              (fun rng hrng => by simp only [bgsVerifyMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
            have hsig8 : SigInMem s8 (gcSig sig (hmsgC16 hmsg)) := SigInMem.of_memEqOutside
              (SigInMem.of_memEqOutside (ranges := []) hsig7 (fun _ _ => rfl) (fun _ h => by cases h)) hmemB
              (fun rng hrng => by simp only [bgsVerifyMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
            have hpos8 : s8.getMem ADDR_POS = BitVec.ofNat 64 (decodeHMsg hmsg).pos.val := by
              rw [hmemB ADDR_POS (fun rng hrng => by
                simp only [bgsVerifyMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl
                · right; simp only [ADDR_POS]; decide
                · right; simp only [ADDR_POS]; decide
                · left; simp only [ADDR_POS, BV_SP_FRAME]; decide)]
              exact hd7.1
            have hpk8_s8 : s8.getMem 0x20#64 = (unpackNode16 pk).1 ∧ s8.getMem 0x28#64 = (unpackNode16 pk).2 := by
              constructor
              · rw [hmemB 0x20#64 (fun rng hrng => by simp only [bgsVerifyMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> (left; decide))]; exact hpk7.1
              · rw [hmemB 0x28#64 (fun rng hrng => by simp only [bgsVerifyMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> (left; decide))]; exact hpk7.2
            -- `[32]` JAL `ht_verify`
            have hfjH : fetch verifyImage s8 = some (.base (.JAL .x1 3772#21)) := by
              rw [CodeAt.fetch_at codeAt_VF_start 32 0x6bd000ef#32 rfl s8 hs8_pc']; rfl
            have hstJH := Steps.of_jal_ra hfjH
            set s8a := (s8.setReg .x1 (s8.pc + 4#64)).setPC (s8.pc + signExtend21 3772#21) with hs8a
            have hht := htVerify_spec (decodeHMsg hmsg).pos.val (decodeHMsg hmsg).pos.isLt pk rBgs (gcSig sig (hmsgC16 hmsg)) s8a
              (by change s8.pc + _ = _; rw [hs8_pc']; decide)
              (by rw [hs8a, jal_getReg_ne _ _ _ (by decide), hs8_2])
              (rodataAt_of_memEq hro8 fun _ => rfl) (hden8.of_getMem_eq fun _ _ _ => rfl) hpos8
              (SigInMem.of_memEqOutside (ranges := []) hsig8 (fun _ _ => rfl) (fun _ h => by cases h))
              hpk8_s8.1 hpk8_s8.2 hcl0 hcl8 hcl16 hcl24
            refine ((SimRun.steps_then hstJH hht).then_steps_var (M := 3)
              (Q := fun t ok c3 =>
                fetch verifyImage t = some (.base .ECALL) ∧
                t.getReg .x5 = 1#64 ∧
                t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
                (c1.add (c2.add c3)).steps ≤ 170524 ∧
                (c1.add (c2.add c3)).cycles ≤ 523195 ∧
                (c1.add (c2.add c3)).blocks ≤ VERIFY_COMPS)
              (fun s9 ok c3 hP3 _ => by
                obtain ⟨c3', ⟨hs9_pc, hs9_10, _, _, hc3_st, hc3_cyc, hc3_blk⟩, _, rfl⟩ := hP3
                have hs9_pc' : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 33) := by
                  rw [hs9_pc, hs8a, jal_getReg_x1, hs8_pc']; decide
                have hstB3 := symRun_reloc vfSymBr3 vfIndepBr3 (vfSub 33 1 vfBlkBr3 rfl (by decide)) s9 hs9_pc'
                  (by simp [Result.obligs, vfSymBr3.res, Oblig.all])
                set s10 := vfSymBr3.res.st.toState s9 (vfSymBr3.res.pc.eval s9 + ((0x1000#64 + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with hs10
                cases ok with
                | true =>
                  have hs10_pc : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 34) := by
                    rw [hs10, SymState.toState_pc]; simp only [vfSymBr3.res, E.eval, CmpOp.eval, bne, hs9_10, ↓reduceIte]; decide
                  have hstOk := symRun_reloc vfSymOk vfIndepOk (vfSub 34 2 vfBlkOk rfl (by decide)) s10 hs10_pc
                    (by simp [Result.obligs, vfSymOk.res, Oblig.all])
                  set t := vfSymOk.res.st.toState s10 (vfSymOk.res.pc.eval s10 + ((0x1000#64 + BitVec.ofNat 64 (4 * 34)) - 0x1000#64)) with ht
                  have ht_pc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 36) := by
                    rw [ht, SymState.toState_pc]; simp only [vfSymOk.res, E.eval]; decide
                  refine ⟨3, 3, t, le_rfl, Steps.of_eq (hstB3.trans hstOk) (by simp [vfSymBr3.res, vfSymOk.res]) (by simp [vfSymBr3.res, vfSymOk.res]),
                    by rw [CodeAt.fetch_at codeAt_VF_start 36 0x00000073#32 rfl t ht_pc, decode_ecall],
                    by rw [ht, SymState.toState_getReg]; simp [vfSymOk.res, RegFile.get, E.eval],
                    by rw [ht, SymState.toState_getReg]; simp [vfSymOk.res, RegFile.get, E.eval],
                    by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, vfSymBr1.res, vfSymHMsg.res, vfSymBr2.res] at hc2_st hc3_st ⊢; omega,
                    by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, vfSymBr1.res, vfSymHMsg.res, vfSymBr2.res, ORACLE_QUERY_RISCV_CYCLES, reqHMsgFolded, qBlock1, Query.blocks] at hc2_cyc hc3_cyc ⊢; omega,
                    by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc2_blk, reqHMsgFolded, qBlock1, Query.blocks, VERIFY_COMPS] at hc3_blk ⊢; omega⟩
                | false =>
                  have hs10_pc : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 37) := by
                    rw [hs10, SymState.toState_pc]; simp only [vfSymBr3.res, E.eval, CmpOp.eval, bne, hs9_10, Bool.false_eq_true, ↓reduceIte]; decide
                  obtain ⟨t, hstF, hft, ht5, ht10⟩ := hfailHalt s10 hs10_pc
                  refine ⟨3, 3, t, le_rfl, Steps.of_eq (hstB3.trans hstF) (by simp [vfSymBr3.res]) (by simp [vfSymBr3.res]),
                    hft, ht5, ht10,
                    by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, vfSymBr1.res, vfSymHMsg.res, vfSymBr2.res] at hc2_st hc3_st ⊢; omega,
                    by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, vfSymBr1.res, vfSymHMsg.res, vfSymBr2.res, ORACLE_QUERY_RISCV_CYCLES, reqHMsgFolded, qBlock1, Query.blocks] at hc2_cyc hc3_cyc ⊢; omega,
                    by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc2_blk, reqHMsgFolded, qBlock1, Query.blocks, VERIFY_COMPS] at hc3_blk ⊢; omega⟩)).conseq
              (by omega) (fun _ _ _ h _ => h))).conseq (by simp [vfSymBr2.res]; omega) (fun _ _ _ h _ => h))).conseq
        (by simp [vfSymBr1.res, vfSymHMsg.res]; omega) (fun _ _ _ h _ => h)
  exact hsim.halt (by decide : 170524 + 1 ≤ CYCLE_LIMIT) (fun t ok c hP _ => by
    obtain ⟨hf, ht5, ht10, _, hcyc, hblk⟩ := hP
    have htotal : c.cycles + 1 ≤ 523196 := Nat.succ_le_succ hcyc
    refine ⟨hf, ht5, ?_, hblk, htotal.trans (by decide : 523196 ≤ 568800), hblk, rfl⟩
    cases ok <;> simp [ht10])

theorem verify_output (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).output =
      if verifyWireF h pk msg raw then some () else none := by
  have h1 := eval_run_output submission .verify (msg, pk, raw) h
  simp only [image_verify] at h1
  obtain ⟨hexit, _, _, _, _⟩ := (verify_execSim msg pk raw).eval h
  rw [h1]; try dsimp only
  rw [hexit, evalWithAnswerFn_verifyIdeal h msg pk raw]
  cases verifyWireF h pk msg raw <;> rfl

theorem verify_calls (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    Spec.hashCalls h (submission.run .verify (msg, pk, raw)) = verifyWireCallsF h msg raw := by
  have h1 := hashCalls_run submission .verify (msg, pk, raw) h
  simp only [image_verify] at h1
  exact h1.trans (((verify_execSim msg pk raw).hashCalls_eq h).trans (hashCalls_verifyIdeal h msg pk raw))

theorem verify_compressions (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions ≤ VERIFY_COMPS := by
  have h1 := eval_run_compressions submission .verify (msg, pk, raw) h
  simp only [image_verify] at h1
  exact h1 ▸ ((verify_execSim msg pk raw).eval h).2.1

theorem verify_cycles (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).cycles ≤ 568800 := by
  have h1 := eval_run_cycles submission .verify (msg, pk, raw) h
  simp only [image_verify] at h1
  exact h1 ▸ ((verify_execSim msg pk raw).eval h).2.2.1

theorem verify_bounded (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    AllQueriesBounded (submission.run .verify (msg, pk, raw)) := by
  apply allQueriesBounded_run submission .verify (msg, pk, raw)
  simp only [image_verify]
  exact (verify_execSim msg pk raw).allQueriesBounded (verifyIdeal_bounded msg pk raw)

end ShrincsGolfCandidate.F5_2871.Machine.VerifyProof
