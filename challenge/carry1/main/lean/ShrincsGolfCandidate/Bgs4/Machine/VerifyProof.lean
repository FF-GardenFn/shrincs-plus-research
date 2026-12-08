import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.PublicScheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
import ShrincsGolfCandidate.Bgs4.Machine.UnrankWots
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.VerCarry
import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
import ShrincsGolfCandidate.Bgs4.Machine.BgsVerify
import ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
import ShrincsGolfCandidate.Bgs4.GateCarry
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable

/-!
# RV64IM verification proof for `submission.run .verify` (carry1: `S = 2,874 B`, `C = 574,800`)

Carry1: a patched copy of the accepted 2,881-byte leader's `Bgs4/Machine/VerifyProof.lean` (the organizer's
repository, Apache License 2.0). Changes: word `1` calls `cinit` (`TablesAndCtrs.cinit_spec_verify`: the leader's
`bgs_build_dp`, the `HT_PARAMS` rank fields and both WOTS DP tables); `unpack_sig` is the carry1 decoder
(`SigUnpack.unpackSig_spec`: `NARR[179]` holds the wire's `42` raw bits above the `16` gate bits, `HIDIG[178]` the
quotient digit); `vgate` ORs the gate bits into `NARR[179]` (`vgate_spec`); the HT loop is the carry1 loop
(`VerHtLoop.verHt_spec`, one probe per layer through `vdec`, whose callee contract `vdecContract_init` is
discharged here from `vdec_spec` and M1's `checkHwotsCarry_spec` / `wotsUnrank_spec_verify`). The ideal is
`Scheme.verifyIdeal` (`decodeSigW`, `verifyCore`). The `GcBits` facts the gate needs are restated in section 3
(the leader's `GcBits.lean`, minus its `gcSplice` lemmas, which carry1 does not use).

Top-level lockstep simulation (`verify_execSim`) of
`Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input)` against
`PublicScheme.publicProgram .verify input`, and the `Certificate` verification requirements derived from it:
`verify_output`, `verify_compressions`, `verify_calls`, `verify_cycles` (`≤ C_LIMIT = 574,800`),
`verify_compressionLimit` (`5024 · 2,352 ≤ 4121 · 2,874`) and `verify_termination` (`< CYCLE_LIMIT`).
The sharper `verify_execSim_tight` / `verify_cycles_tight` give `≤ VERIFY_CYCLES_MAX = 554,903` cycles.

| words | code | proof |
|---|---|---|
| `0..2` | `call init_tables`, `call cinit`, `call unpack_sig` | `vrCallInit`, `initTables_spec`, `cinit_spec_verify` (+ `bgsBuildDp_spec`), `unpackSig_spec` |
| `3` | `bnez a0, ver_fail` | `decodeSig sig = none` ↔ `a0 = 1` |
| `4..26` | `li a0, 13; call read_sig_node`, the `H_msg` block in `HBUF`, `ecall` | `readSigNode_narr`, `SimRun.of_hash` |
| `27..29` | `call vgate` (tail-calls `bgs_check_hmsg`); `beqz a0, ver_fail; call bgs_extract_ranks` | `vgate_spec`, `bgsCheckHMsg_spec`, `bgsExtractRanks_spec` |
| `30..263` | BGS FTS | `BgsVerify.verBgsFts_spec` |
| `264..328` | HT loop (one probe per layer, the top-node splice at layer 3) | `VerHtLoop.verHt_spec` |
| `329..339` | PK check, `ecall` (accept) | `verify_phase_pk` |
| `350..352` | `ver_fail` | `verFail_simRun` |

Cycle budget (accept path, worst case): `204 + 1 + (11,103 + 63,042) + 1 + 38,591 + 1` (init, `cinit`, unpack)
`+ 1 + 1 + 7 + 20 + 130` (`R`, `H_msg`) `+ 21 + 36 + 1 + 1 + 234` (gate, check, ranks) `+ 114,285 + 1 + 327,210 + 10`
(BGS, HT, PK) `+ 2` (the entry `jal` and the halting `ecall`) `= 554,903 ≤ 574,800`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.VerTree
open ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
open ShrincsGolfCandidate.Bgs4.Machine.BgsVerify
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
open ShrincsGolfCandidate.Bgs4.Machine.VerCarry
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ============================================================================
    SECTION 1: Addresses, invariants and small helpers
    ============================================================================ -/

private abbrev TP (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

private theorem top_fetch_eq (idx : Nat) (w : BitVec 32) (hw : verifyTopCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = TP idx) :
    fetch verifyImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_verifyTop idx w hw s hpc

/-- Initial `sp` (`= dataBase verifyImage = SEL_BASE`). -/
private def SP_INIT : Word := SEL_BASE

private theorem spOK_init : SpOK SP_INIT := by unfold SpOK SP_INIT; decide

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

/-- Halting post-condition: at an `ecall` with `t0 = 1` whose `a0` encodes the ideal output. -/
private def HaltOut (t : MachineState) (o : Option Unit) : Prop :=
  fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
  (if t.getReg .x10 = 0#64 then some () else none) = o

/-- All memory words below `0x1000` (`pk`, `msg`, `sig`) are unchanged from `s₀`. -/
private def InputsIntact (s₀ s : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x1000 → s.getMem a = s₀.getMem a

private theorem InputsIntact.refl (s₀ : MachineState) : InputsIntact s₀ s₀ := fun _ _ => rfl

private theorem InputsIntact.of_memEqOutside {ranges : List (Nat × Nat)} {s₀ s t : MachineState}
    (h1 : InputsIntact s₀ s) (h2 : MemEqOutside ranges s t)
    (hlo : ∀ rng ∈ ranges, 0x1000 ≤ rng.1) : InputsIntact s₀ t :=
  fun a ha => (h2 a fun rng hrng => Or.inl (lt_of_lt_of_le ha (hlo rng hrng))).trans (h1 a ha)

private theorem InputsIntact.of_memEq {s₀ s t : MachineState} (h : InputsIntact s₀ s)
    (hm : ∀ a, t.getMem a = s.getMem a) : InputsIntact s₀ t :=
  fun a ha => (hm a).trans (h a ha)

private theorem InputsIntact.getByte {s₀ s : MachineState} (h : InputsIntact s₀ s)
    (a : Word) (ha : a.toNat < 0x1000) : s.getByte a = s₀.getByte a := by
  unfold MachineState.getByte
  rw [h (alignToDword a) (by rw [alignToDword_toNat]; omega)]

private theorem memEq_jal (s : MachineState) (v p : Word) :
    ∀ a, ((s.setReg .x1 v).setPC p).getMem a = s.getMem a := fun a => by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem regs_jal (s : MachineState) (v p : Word) :
    RegsPreserved [.x1] s ((s.setReg .x1 v).setPC p) :=
  (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

private theorem jal_ra (s : MachineState) (v p : Word) : ((s.setReg .x1 v).setPC p).getReg .x1 = v := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]

private theorem jal_pc (s : MachineState) (v p : Word) : ((s.setReg .x1 v).setPC p).pc = p := rfl

private theorem jal_getReg (s : MachineState) (v p : Word) (r : Reg) (hr : r ∉ [Reg.x1]) :
    ((s.setReg .x1 v).setPC p).getReg r = s.getReg r := regs_jal s v p r hr

/-- The `H_msg` answer at `DIG[0..32)`. -/
private def DigValid (ans : BitVec 256) (s : MachineState) : Prop :=
  s.getMem ADDR_DIG = hMsgW0 ans ∧ s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans ∧
  s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans ∧ s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans

private theorem DigValid.of_memEq {ans : BitVec 256} {s t : MachineState} (h : DigValid ans s)
    (hm : ∀ a, t.getMem a = s.getMem a) : DigValid ans t := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨(hm _).trans h0, (hm _).trans h1, (hm _).trans h2, (hm _).trans h3⟩

private theorem DigValid.of_memEqOutside {ranges : List (Nat × Nat)} {ans : BitVec 256}
    {s t : MachineState} (h : DigValid ans s) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, 0x1260 ≤ rng.1 ∨ rng.2 ≤ 0x1240) : DigValid ans t := by
  have hw : ∀ k : Nat, k < 32 → t.getMem (BitVec.ofNat 64 (0x1240 + k)) = s.getMem (BitVec.ofNat 64 (0x1240 + k)) :=
    fun k hk => hm _ (fun rng hrng => by
      rw [bv_ofNat_toNat_small (by omega)]
      rcases hdisj rng hrng with h | h <;> omega)
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show ADDR_DIG = BitVec.ofNat 64 (0x1240 + 0) from rfl, hw 0 (by decide)]; exact h0
  · rw [show ADDR_DIG + 8#64 = BitVec.ofNat 64 (0x1240 + 8) from rfl, hw 8 (by decide)]; exact h1
  · rw [show ADDR_DIG + 16#64 = BitVec.ofNat 64 (0x1240 + 16) from rfl, hw 16 (by decide)]; exact h2
  · rw [show ADDR_DIG + 24#64 = BitVec.ofNat 64 (0x1240 + 24) from rfl, hw 24 (by decide)]; exact h3

private theorem ccap_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : CCapTableAt s) (hm : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1320 ∨ 0x1328 ≤ rng.1) : CCapTableAt t := by
  intro j hj
  rw [hm.getByte hal (ADDR_CCAP + BitVec.ofNat 64 j) (fun rng hrng => by
    have := hs rng hrng
    rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]
    omega)]
  exact h j hj

private theorem dp_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : BgsDpTableAt s) (hm : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1400 ∨ 0x1600 ≤ rng.1) : BgsDpTableAt t := by
  intro m hm7 rem hrem
  have hrem' : rem ≤ BGS_E := hrem
  unfold BGS_E at hrem'
  rw [hm.getHalfword hal (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)) (fun rng hrng => by
    have := hs rng hrng
    rw [show ADDR_DP = BitVec.ofNat 64 0x1400 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (n := 0x1400 + (64 * m + 2 * rem)) (by omega)]
    omega)]
  exact h m hm7 rem hrem

private theorem ccap_of_memEq {s t : MachineState} (h : CCapTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : CCapTableAt t := fun j hj => by
  unfold MachineState.getByte; rw [hm]; exact h j hj

private theorem dp_of_memEq {s t : MachineState} (h : BgsDpTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : BgsDpTableAt t := fun m hm7 rem hrem => by
  unfold MachineState.getHalfword; rw [hm]; exact h m hm7 rem hrem

private theorem ranks_of_memEq {ans : BitVec 256} {s t : MachineState} (h : RanksAt ans s)
    (hm : ∀ a, t.getMem a = s.getMem a) : RanksAt ans t := fun idx => by
  unfold MachineState.getHalfword; rw [hm]; exact h idx

/-- `pkRootOf r = pk` iff both 64-bit halves agree. -/
private theorem pkRootOf_eq_iff (r : BitVec 256) (pk : PublicKey) :
    pkRootOf r = pk ↔ r.extractLsb' 0 64 = pk.extractLsb' 0 64 ∧ r.extractLsb' 64 64 = pk.extractLsb' 64 64 := by
  unfold pkRootOf
  constructor
  · intro h; subst h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi
                     simp [BitVec.getLsbD_extractLsb', hi, show i < 128 by omega, show 64 + i < 128 by omega])
  · rintro ⟨h0, h1⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h64 : i < 64
    · have hb := congrArg (fun w : Word => w.getLsbD i) h0
      simpa [BitVec.getLsbD_extractLsb', h64, hi] using hb
    · have hb := congrArg (fun w : Word => w.getLsbD (i - 64)) h1
      simpa [BitVec.getLsbD_extractLsb', show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega, hi] using hb

/-- The wire `R` node `R.setWidth 129` in registers is the `H_msg` pair `(R[0..64), R[64..97))`. -/
private theorem rVal_hmsg_regs (r : RVal) :
    nodeLo0 (r.setWidth 129) = r.extractLsb' 0 64 ∧
    nodeLo1 (r.setWidth 129) = (r.extractLsb' 64 33).setWidth 64 ∧
    BitVec.ofNat 64 (nodeHiBit (r.setWidth 129)) = 0#64 := by
  have hr : r.toNat = rPair (r.toNat % 2 ^ 64) (r.toNat / 2 ^ 64) := by
    unfold rPair; exact (Nat.mod_add_div _ _).symm
  have hlo : r.toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hhi : r.toNat / 2 ^ 64 < 2 ^ 33 := by
    have h := r.isLt
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (lt_of_lt_of_le h (by decide))
  obtain ⟨a0, a1, a2⟩ := rPair_regs r _ _ hr hlo hhi
  obtain ⟨b0, b1⟩ := rPair_hmsg r _ _ hr hlo hhi
  exact ⟨a0.trans b0.symm, a1.trans b1.symm, a2⟩

/-- A decoded counter is below its radix `htMaxCtr l` (the `Encodable` range; `htWireRadix = htMaxCtr`): the
    decoder's remainders, so the ideal `probeHWots`'s counter test never rejects a decoded signature. -/
private theorem ctrsHt_lt {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p)
    (l : Fin D_LAYERS) : p.ctrsHt l < htMaxCtr l.val := by
  rw [← htWireRadix_eq]; exact (decodeSig_encodable h).1 l

private theorem ctrW_eq (l : Nat) : ctrW l = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
  unfold ctrW; congr 1; omega

/-! ============================================================================
    SECTION 2: Initial State Memory Layout (`initialState submission .verify`)
    ============================================================================ -/

private theorem initialState_verify_eq (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES) :
    initialState submission .verify (msg, pk, sig) =
      ((((Riscv.initialMachine.writeBytesAsWords SEL_BASE d180SelData).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 SP_INIT := by
  unfold initialState submission inputBuffers
  change ((((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) verifyImage.data).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) = _
  rw [dataBase_verify, verifyImage_data]
  rfl

/-- The D180 select table is loaded at `SEL_BASE = dataBase verifyImage`; the inputs sit below it. -/
private theorem initialState_verify_sel (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES) :
    SelTableAt (initialState submission .verify (msg, pk, sig)) := by
  rw [initialState_verify_eq]
  refine SelTableAt.setReg ?_ _ _
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_SIG, PUB_BYTES, SEL_LO])
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_PK, SEL_LO])
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_MSG, SEL_LO])
  exact SelTableAt.of_writeBytesAsWords _

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]
      rfl

private theorem initialState_verify_pc (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES) :
    (initialState submission .verify (msg, pk, sig)).pc = 0x1000#64 := by
  rw [initialState_verify_eq]
  simp only [MachineState.setReg, pc_writeBytesAsWords]
  rfl

private theorem initialState_verify_sp (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES) :
    (initialState submission .verify (msg, pk, sig)).getReg .x2 = SP_INIT := by
  rw [initialState_verify_eq, MachineState.getReg_setReg_eq (by decide)]

/-- Dword `k` of a loaded byte stream is its `k`-th 8-byte chunk (the last one zero-padded). -/
private theorem getMem_writeBytesAsWords_chunk :
    ∀ (k : Nat) (bs : List (BitVec 8)) (base : Word) (s : MachineState),
      8 * k < bs.length → base.toNat + bs.length + 8 < 2 ^ 64 →
      (s.writeBytesAsWords base bs).getMem (base + BitVec.ofNat 64 (8 * k)) =
        bytesToWordLE ((bs.drop (8 * k)).take 8) := by
  intro k
  induction k with
  | zero =>
    intro bs base s hk hbound
    cases bs with
    | nil => simp at hk
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
      rw [getMem_writeBytesAsWords_ne]
      · rw [MachineState.getMem_setMem_eq]; rfl
      · intro k hk
        simp only [List.length_drop, List.length_cons] at hk hbound
        intro heq
        have h1 := congrArg BitVec.toNat heq
        have hklt : 8 + 8 * k < bs'.length + 1 + 8 := by omega
        have hsum : base.toNat + 8 + 8 * k < 2 ^ 64 := by omega
        rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (8 : Word).toNat = 8 from rfl] at h1
        have h8k : 8 * k < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h8k, Nat.mod_eq_of_lt (by omega : 8 + 8 * k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)] at h1
        omega
  | succ k ih =>
    intro bs base s hk hbound
    cases bs with
    | nil => simp at hk
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      simp only [List.length_cons] at hk hbound
      have hbase8 : (base + 8).toNat = base.toNat + 8 := by
        rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
      have haddr : base + BitVec.ofNat 64 (8 * (k + 1)) = (base + 8) + BitVec.ofNat 64 (8 * k) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega : 8 * (k + 1) < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 8 + 8 * k < 2 ^ 64)]
        omega
      have hdd : ((b :: bs').drop 8).drop (8 * k) = (b :: bs').drop (8 * (k + 1)) := by
        rw [List.drop_drop]; congr 1; omega
      rw [haddr, ih ((b :: bs').drop 8) (base + 8) _
        (by simp only [List.length_drop, List.length_cons]; omega)
        (by rw [hbase8]; simp only [List.length_drop, List.length_cons]; omega), hdd]

/-- Bit `b` of dword `k` of a loaded buffer `v` (bits past the buffer read `false` on both sides). -/
private theorem getMem_bytes_bit {n : Nat} (s : MachineState) (base : Word) (v : Bytes n)
    (hbound : base.toNat + n + 8 < 2 ^ 64) (k b : Nat) (hk : 8 * k < n) (hb : b < 64) :
    ((s.writeBytesAsWords base (bytes v)).getMem (base + BitVec.ofNat 64 (8 * k))).getLsbD b =
      v.getLsbD (64 * k + b) := by
  have hlen : (bytes v).length = n := by simp [bytes]
  rw [getMem_writeBytesAsWords_chunk k (bytes v) base s (by rw [hlen]; exact hk) (by rw [hlen]; exact hbound)]
  have hx := extractByte_getLsbD (bytesToWordLE (((bytes v).drop (8 * k)).take 8)) (b / 8) (b % 8)
  rw [show b / 8 * 8 + b % 8 = b by omega] at hx
  simp only [show b % 8 < 8 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and] at hx
  rw [← hx, extractByte_bytesToWordLE _ (b / 8) (by omega),
    List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  by_cases hin : 8 * k + b / 8 < n
  · rw [List.getElem?_eq_getElem (by rw [hlen]; exact hin), Option.getD_some]
    simp only [bytes, List.getElem_map, List.getElem_range, BitVec.getLsbD_extractLsb']
    rw [show 8 * (8 * k + b / 8) + b % 8 = 64 * k + b by omega]
    simp [show b % 8 < 8 from Nat.mod_lt _ (by decide)]
  · rw [List.getElem?_eq_none (by rw [hlen]; omega), Option.getD_none,
      BitVec.getLsbD_of_ge v (64 * k + b) (by omega)]
    simp

/-- Bit view of the transmitted signature in the initial memory: dword `k ≤ 359` of the buffer at `SIG = 80`
    (the last dword holds two signature bytes and six zero bytes). -/
private theorem initialState_verify_sigBit (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES)
    (k b : Nat) (hk : k ≤ 359) (hb : b < 64) :
    ((initialState submission .verify (msg, pk, sig)).getMem (sigDw k)).getLsbD b =
      sig.getLsbD (64 * k + b) := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [show sigDw k = BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * k) by
    unfold sigDw; rw [bv_ofNat_add]; rfl]
  exact getMem_bytes_bit _ _ sig (by decide) k b (by unfold PUB_BYTES; omega) hb

private theorem initialState_verify_pk (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES)
    (k : Nat) (hk : k < 2) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) =
      pk.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [← bv_ofNat_add]
    refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_PK) pk (by decide) (by decide) ?_ k (by omega)
    intro i hi
    exact getByte_writeBytesAsWords_bytes _ _ pk (by decide) (by decide) i hi
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, PUB_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_PK, LAYOUT_SIG] at h1; omega

private theorem initialState_verify_msg (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES)
    (k : Nat) (hk : k < 4) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) =
      msg.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rw [← bv_ofNat_add]
      refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_MSG) msg (by decide) (by decide) ?_ k (by omega)
      intro i hi
      exact getByte_writeBytesAsWords_bytes _ _ msg (by decide) (by decide) i hi
    · intro j hj
      simp only [bytes, List.length_map, List.length_range] at hj
      rw [bv_ofNat_add]
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
          bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega)] at h1
      simp [LAYOUT_MSG, LAYOUT_PK] at h1; omega
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, PUB_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_MSG, LAYOUT_SIG] at h1; omega

/-- The WOTS DP regions `[0x40000, 0x60000)` are zero in the initial memory (only the select table at `SEL_BASE` and
    the inputs below `0x1000` are loaded). -/
private theorem initialState_verify_zeroGrp (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES)
    (a : Word) (ha1 : 0x40000 ≤ a.toNat) (ha2 : a.toNat < 0x60000) :
    (initialState submission .verify (msg, pk, sig)).getMem a = 0#64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  have hne : ∀ (b : Nat) (bs : List (BitVec 8)), b + bs.length + 8 ≤ 0x40000 → ∀ k, 8 * k < bs.length →
      a ≠ BitVec.ofNat 64 b + BitVec.ofNat 64 (8 * k) := by
    intro b bs hb k hk heq
    rw [heq, bv_ofNat_add, bv_ofNat_toNat_small (n := b + 8 * k) (by omega)] at ha1
    omega
  have hsel_len := d180SelData_length
  rw [getMem_writeBytesAsWords_ne _ _ _ a (hne LAYOUT_SIG (bytes sig) (by simp [bytes, LAYOUT_SIG, PUB_BYTES])),
    getMem_writeBytesAsWords_ne _ _ _ a (hne LAYOUT_PK (bytes pk) (by simp [bytes, LAYOUT_PK])),
    getMem_writeBytesAsWords_ne _ _ _ a (hne LAYOUT_MSG (bytes msg) (by simp [bytes, LAYOUT_MSG])),
    getMem_writeBytesAsWords_ne _ SEL_BASE d180SelData a (by
      intro k hk heq
      rw [hsel_len] at hk
      rw [heq, show SEL_BASE = BitVec.ofNat 64 0xffee00 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_small (n := 0xffee00 + 8 * k) (by omega)] at ha2
      omega)]
  rfl

/-! ============================================================================
    SECTION 3: Symbolic Basic Blocks of `_start` (words `3..28`, `329..352`)
    ============================================================================ -/

private def vrBlkPadChk  : List (BitVec 32) := (verifyTopCode.drop 3).take 1
private def vrBlkRIdx    : List (BitVec 32) := (verifyTopCode.drop 4).take 1
private def vrBlkHMsg    : List (BitVec 32) := (verifyTopCode.drop 6).take 20
private def vrBlkHMsgChk : List (BitVec 32) := (verifyTopCode.drop 28).take 1
private def vrBlkPk0     : List (BitVec 32) := (verifyTopCode.drop 329).take 5
private def vrBlkPk1     : List (BitVec 32) := (verifyTopCode.drop 334).take 3
private def vrBlkOk      : List (BitVec 32) := (verifyTopCode.drop 337).take 2
private def vrBlkFail    : List (BitVec 32) := (verifyTopCode.drop 350).take 2

shrincs_block vrSymPadChk  := symRun {} vrBlkPadChk  0x1000#64 8
shrincs_block vrSymRIdx    := symRun {} vrBlkRIdx    0x1000#64 8
shrincs_block vrSymHMsg    := symRun {} vrBlkHMsg    0x1000#64 28
shrincs_block vrSymHMsgChk := symRun {} vrBlkHMsgChk 0x1000#64 8
shrincs_block vrSymPk0     := symRun {} vrBlkPk0     0x1000#64 12
shrincs_block vrSymPk1     := symRun {} vrBlkPk1     0x1000#64 8
shrincs_block vrSymOk      := symRun {} vrBlkOk      0x1000#64 8
shrincs_block vrSymFail    := symRun {} vrBlkFail    0x1000#64 8

private theorem vrIndepPadChk  : allPcIndep vrBlkPadChk  = true := rfl
private theorem vrIndepRIdx    : allPcIndep vrBlkRIdx    = true := rfl
private theorem vrIndepHMsg    : allPcIndep vrBlkHMsg    = true := rfl
private theorem vrIndepHMsgChk : allPcIndep vrBlkHMsgChk = true := rfl
private theorem vrIndepPk0     : allPcIndep vrBlkPk0     = true := rfl
private theorem vrIndepPk1     : allPcIndep vrBlkPk1     = true := rfl
private theorem vrIndepOk      : allPcIndep vrBlkOk      = true := rfl
private theorem vrIndepFail    : allPcIndep vrBlkFail    = true := rfl

private theorem vrPresPadChk  : regFilePreserved [] vrSymPadChk.res.st.regs = true := rfl
private theorem vrPresRIdx    : regFilePreserved [.x10] vrSymRIdx.res.st.regs = true := rfl
private theorem vrPresHMsg    : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] vrSymHMsg.res.st.regs = true := rfl
private theorem vrPresHMsgChk : regFilePreserved [] vrSymHMsgChk.res.st.regs = true := rfl
private theorem vrPresPk0     : regFilePreserved [.x5, .x6, .x7] vrSymPk0.res.st.regs = true := rfl
private theorem vrPresPk1     : regFilePreserved [.x5, .x7] vrSymPk1.res.st.regs = true := rfl

private theorem vrMemNilPadChk  : vrSymPadChk.res.st.mem = [] := rfl
private theorem vrMemNilRIdx    : vrSymRIdx.res.st.mem = [] := rfl
private theorem vrMemNilHMsgChk : vrSymHMsgChk.res.st.mem = [] := rfl
private theorem vrMemNilPk0     : vrSymPk0.res.st.mem = [] := rfl
private theorem vrMemNilPk1     : vrSymPk1.res.st.mem = [] := rfl

private theorem vrCallInit : ∀ s : MachineState, s.pc = TP 0 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 1)).setPC AutoLayout.VR_PC_init_tables) :=
  Steps.of_jal_ra_code codeAt_verifyTop 0 0x584000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallCinit : ∀ s : MachineState, s.pc = TP 1 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 2)).setPC AutoLayout.VR_PC_cinit) :=
  Steps.of_jal_ra_code codeAt_verifyTop 1 0x2bc010ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallUs : ∀ s : MachineState, s.pc = TP 2 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 3)).setPC AutoLayout.VR_PC_unpack_sig) :=
  Steps.of_jal_ra_code codeAt_verifyTop 2 0x034010ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallRsn : ∀ s : MachineState, s.pc = TP 5 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 6)).setPC AutoLayout.VR_PC_read_sig_node) :=
  Steps.of_jal_ra_code codeAt_verifyTop 5 0x545000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallEr : ∀ s : MachineState, s.pc = TP 29 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 30)).setPC AutoLayout.VR_PC_bgs_extract_ranks) :=
  Steps.of_jal_ra_code codeAt_verifyTop 29 0x1f9000ef#32 _ rfl rfl _ _ rfl (by decide)

/-! ### The gate words (the leader's `GcBits.lean`, restated; its `gcSplice` lemmas are not used by carry1) -/

private theorem getLsbD_hMsgW0 (a : BitVec 256) {i : Nat} (hi : i < 64) : (hMsgW0 a).getLsbD i = a.getLsbD i := by
  simp [hMsgW0, BitVec.getLsbD_extractLsb', hi]

private theorem getLsbD_hMsgW1 (a : BitVec 256) {i : Nat} (hi : i < 64) :
    (hMsgW1 a).getLsbD i = a.getLsbD (64 + i) := by
  simp [hMsgW1, BitVec.getLsbD_extractLsb', hi]

private theorem getLsbD_seven (j : Nat) : (7#64 : BitVec 64).getLsbD j = decide (j < 3) := by
  by_cases hj : j < 3
  · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with h | h | h <;> subst h <;> decide
  · rw [decide_eq_false hj, BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp only [Bool.and_false]

/-- Clearing gate bits `24..26` in `W0`. -/
private theorem hMsgW0_gateClear (a : BitVec 256) :
    hMsgW0 (gateXor (gateC16 a) a) = hMsgW0 a ^^^ (((hMsgW0 a >>> 24) &&& 7#64) <<< 24) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_hMsgW0 _ hi, getLsbD_gateXor _ _ _ (by omega), BitVec.getLsbD_xor, getLsbD_hMsgW0 _ hi,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_seven]
  congr 1
  unfold gateMaskBit
  rw [if_neg (by omega : ¬ (115 ≤ i ∧ i < 128))]
  by_cases h1 : 24 ≤ i ∧ i < 27
  · rw [if_pos h1, testBit_gateC16, if_pos (by omega : i - 24 < 3), show 24 + (i - 24) = i by omega,
      getLsbD_hMsgW0 _ hi]
    simp only [decide_eq_true (by omega : i - 24 < 16), decide_eq_true hi, decide_eq_false (by omega : ¬ i < 24),
      decide_eq_true (by omega : i - 24 < 3), Bool.true_and, Bool.not_false, Bool.and_true]
  · rw [if_neg h1]
    by_cases h24 : i < 24
    · simp only [decide_eq_true h24, Bool.not_true, Bool.and_false, Bool.false_and]
    · simp only [decide_eq_false h24, decide_eq_false (by omega : ¬ (i - 24 < 3)), Bool.and_false]

/-- Clearing gate bits `115..127` (= `W1` bits `51..63`). -/
private theorem hMsgW1_gateClear (a : BitVec 256) :
    hMsgW1 (gateXor (gateC16 a) a) = (hMsgW1 a <<< 13) >>> 13 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_hMsgW1 _ hi, getLsbD_gateXor _ _ _ (by omega), BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  unfold gateMaskBit
  rw [if_neg (by omega : ¬ (24 ≤ 64 + i ∧ 64 + i < 27))]
  by_cases h1 : 115 ≤ 64 + i ∧ 64 + i < 128
  · rw [if_pos h1, testBit_gateC16, if_neg (by omega : ¬ (64 + i - 112 < 3)),
      show 112 + (64 + i - 112) = 64 + i by omega]
    simp only [decide_eq_true (by omega : 64 + i - 112 < 16), Bool.true_and, Bool.xor_self,
      decide_eq_false (by omega : ¬ (13 + i < 64)), Bool.false_and]
  · rw [if_neg h1, show 13 + i - 13 = i by omega, getLsbD_hMsgW1 _ hi]
    simp only [Bool.xor_false, decide_eq_true (by omega : 13 + i < 64), decide_eq_false (by omega : ¬ (13 + i < 13)),
      Bool.not_false, Bool.true_and]

/-- The carried `16` bits as assembled by `vgate`. -/
private theorem gateC16_word (a : BitVec 256) :
    ((hMsgW0 a >>> 24) &&& 7#64) ||| ((hMsgW1 a >>> 51) <<< 3) = BitVec.ofNat 64 (gateC16 a) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, testBit_gateC16, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    getLsbD_seven, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h3 : i < 3
  · rw [if_pos h3, getLsbD_hMsgW0 _ (by omega)]
    simp only [decide_eq_true h3, decide_eq_true hi, decide_eq_true (by omega : i < 16), Bool.and_true,
      Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]
  · rw [if_neg h3]
    by_cases h16 : i < 16
    · rw [getLsbD_hMsgW1 _ (by omega), show 64 + (51 + (i - 3)) = 112 + i by omega]
      simp only [decide_eq_false h3, decide_eq_true hi, decide_eq_true h16, Bool.and_false, Bool.false_or,
        Bool.not_false, Bool.true_and]
    · have hb : (hMsgW1 a).getLsbD (51 + (i - 3)) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      rw [hb]
      simp only [decide_eq_false h3, decide_eq_false h16, Bool.and_false, Bool.false_or, Bool.false_and]

/-! ### Node `179` before and after `vgate`: `raw · 2^16`, then `gate + 2^16 · raw` -/

/-- The node the HT loop reads at `NARR[179]` before the splice (`VerHtLoop.CarryAt`). -/
private def topNodeC (cin : Carry1.TopCarry) : Node := BitVec.ofNat 129 (cin.gate + 2 ^ 16 * cin.raw)

/-- `vgate`'s splice: OR-ing the carried bits into the low word of `raw · 2^16`. -/
private theorem nodeLo0_top_or {raw c : Nat} (hr : raw < 2 ^ 42) (hc : c < 2 ^ 16) :
    nodeLo0 (BitVec.ofNat 129 (raw * 2 ^ 16)) ||| BitVec.ofNat 64 c =
      nodeLo0 (BitVec.ofNat 129 (c + 2 ^ 16 * raw)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, nodeLo0_toNat, nodeLo0_toNat,
    show (BitVec.ofNat 129 (raw * 2 ^ 16)).toNat = raw * 2 ^ 16 by rw [BitVec.toNat_ofNat]; omega,
    show (BitVec.ofNat 129 (c + 2 ^ 16 * raw)).toNat = c + 2 ^ 16 * raw by rw [BitVec.toNat_ofNat]; omega,
    show (BitVec.ofNat 64 c).toNat = c by rw [BitVec.toNat_ofNat]; omega,
    Nat.mod_eq_of_lt (show raw * 2 ^ 16 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c + 2 ^ 16 * raw < 2 ^ 64 by omega)]
  have hor := nat_lor_eq_add_of_shift (a := c) (b := raw) (k := 16) hc
  rw [Nat.shiftLeft_eq] at hor
  rw [Nat.or_comm, hor]
  omega

private theorem nodeLo1_top_eq {raw c : Nat} (hr : raw < 2 ^ 42) (hc : c < 2 ^ 16) :
    nodeLo1 (BitVec.ofNat 129 (c + 2 ^ 16 * raw)) = nodeLo1 (BitVec.ofNat 129 (raw * 2 ^ 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [nodeLo1_toNat, nodeLo1_toNat,
    show (BitVec.ofNat 129 (raw * 2 ^ 16)).toNat = raw * 2 ^ 16 by rw [BitVec.toNat_ofNat]; omega,
    show (BitVec.ofNat 129 (c + 2 ^ 16 * raw)).toNat = c + 2 ^ 16 * raw by rw [BitVec.toNat_ofNat]; omega]
  omega

private theorem nodeHiBit_top_eq {raw c : Nat} (hr : raw < 2 ^ 42) (hc : c < 2 ^ 16) :
    nodeHiBit (BitVec.ofNat 129 (c + 2 ^ 16 * raw)) = nodeHiBit (BitVec.ofNat 129 (raw * 2 ^ 16)) := by
  rw [nodeHiBit_eq_div, nodeHiBit_eq_div,
    show (BitVec.ofNat 129 (raw * 2 ^ 16)).toNat = raw * 2 ^ 16 by rw [BitVec.toNat_ofNat]; omega,
    show (BitVec.ofNat 129 (c + 2 ^ 16 * raw)).toNat = c + 2 ^ 16 * raw by rw [BitVec.toNat_ofNat]; omega]
  omega

/-! ### Gate carry: `vgate` (verify word `27` → words `1165..1184`, pc `0x2234`, unchanged from the leader)

`c16 = gateC16 mAns` is read from `DIG`, cleared there (so `bgs_check_hmsg` sees `gateXor c16 mAns` and tests
`decodeHMsgLo mAns`), ORed into `NARR[179].w0`, and `bgs_check_hmsg` is tail-called. In carry1 `NARR[179]` holds
`raw · 2^16` (`unpack_sig`'s `vf179n`), so it becomes `c16 + 2^16 · raw`, the node `rsn179` completes at layer 3. -/

private def vgLit : List (BitVec 32) := (verifyCode.drop 1165).take 20
private theorem codeAt_vg : CodeAt verifyImage 0x2234#64 vgLit := CodeAt.of_take (by decide) (by decide) (by decide) rfl
shrincs_block vgSym := symRun {} vgLit 0x1000#64 28
private theorem vgIndep : allPcIndep vgLit = true := rfl
private theorem vgPres : regFilePreserved [.x5, .x6, .x7, .x11] vgSym.res.st.regs = true := rfl

private theorem vrCallVg : ∀ s : MachineState, s.pc = TP 27 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 28)).setPC 0x2234#64) :=
  Steps.of_jal_ra_code codeAt_verifyTop 27 0x1c8010ef#32 _ rfl rfl _ _ rfl (by decide)

set_option maxHeartbeats 800000 in
private theorem vgate_spec (mAns : BitVec 256) (raw : Nat) (hr : raw < 2 ^ 42)
    (s : MachineState) (hpc : s.pc = TP 27) (hdig : DigValid mAns s)
    (hn : NarrAt s 179 (BitVec.ofNat 129 (raw * 2 ^ 16))) :
    ∃ t, Steps verifyImage s 21 21 t ∧ t.pc = AutoLayout.VR_PC_bgs_check_hmsg ∧ t.getReg .x1 = TP 28 ∧
      DigValid (gateXor (gateC16 mAns) mAns) t ∧ NarrAt t 179 (BitVec.ofNat 129 (gateC16 mAns + 2 ^ 16 * raw)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x11] s t ∧
      MemEqOutside [(0x1240, 0x1250), (0x4660, 0x4668)] s t := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := hdig
  obtain ⟨hn0, hn8, hn16⟩ := hn
  have hstJ := vrCallVg s hpc
  set sJ := (s.setReg .x1 (TP 28)).setPC 0x2234#64 with hsJ
  have hmJ : ∀ a, sJ.getMem a = s.getMem a := memEq_jal s _ _
  have hobl : vgSym.res.obligs sJ := by
    (simp only [Result.obligs, vgSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]) <;> decide
  have hst := symRun_reloc vgSym vgIndep codeAt_vg sJ rfl hobl
  set t := vgSym.res.st.toState sJ (vgSym.res.pc.eval sJ + (0x2234#64 - 0x1000#64)) with ht
  have hregs : RegsPreserved [.x5, .x6, .x7, .x11] sJ t := SymState.regsPreserved vgPres sJ _
  have hm : MemEqOutside [(0x1240, 0x1250), (0x4660, 0x4668)] sJ t := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have ha1 := ha (0x1240, 0x1250) (by simp)
    have ha2 := ha (0x4660, 0x4668) (by simp)
    simp only [vgSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at ha1 ha2; revert ha1 ha2; decide)
  have hd0J : sJ.getMem 0x1240#64 = hMsgW0 mAns := (hmJ _).trans hd0
  have hd1J : sJ.getMem 0x1248#64 = hMsgW1 mAns := (hmJ _).trans hd1
  have hn0J : sJ.getMem 0x4660#64 = nodeLo0 (BitVec.ofNat 129 (raw * 2 ^ 16)) := (hmJ _).trans hn0
  have hc := gateC16_lt mAns
  refine ⟨t, Steps.of_eq (hstJ.trans hst) rfl rfl, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [ht, SymState.toState_pc, vgSym.res, E.eval]; decide
  · rw [hregs .x1 (by decide)]; exact jal_ra s _ _
  · show t.getMem 0x1240#64 = _
    simp only [ht, SymState.toState_getMem, vgSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.reduceEq, ↓reduceIte, hd0J]
    rw [hMsgW0_gateClear]; rfl
  · show t.getMem 0x1248#64 = _
    simp only [ht, SymState.toState_getMem, vgSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.reduceEq, ↓reduceIte, hd1J]
    rw [hMsgW1_gateClear]; rfl
  · rw [show ADDR_DIG + 16#64 = 0x1250#64 by decide, hm 0x1250#64 (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide),
      hmJ, show (0x1250#64 : Word) = ADDR_DIG + 16#64 by decide, hd2, hMsgW2_gateXor]
  · rw [show ADDR_DIG + 24#64 = 0x1258#64 by decide, hm 0x1258#64 (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide),
      hmJ, show (0x1258#64 : Word) = ADDR_DIG + 24#64 by decide, hd3, hMsgW3_gateXor]
  · rw [show narrW 179 0 = 0x4660#64 by decide]
    simp only [ht, SymState.toState_getMem, vgSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.reduceEq, ↓reduceIte, hn0J, hd0J, hd1J]
    rw [← nodeLo0_top_or hr hc, ← gateC16_word mAns]; rfl
  · rw [show narrW 179 8 = 0x4668#64 by decide, hm 0x4668#64 (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide),
      hmJ, show (0x4668#64 : Word) = narrW 179 8 by decide, hn8, nodeLo1_top_eq hr hc]
  · rw [show narrW 179 16 = 0x4670#64 by decide, hm 0x4670#64 (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide),
      hmJ, show (0x4670#64 : Word) = narrW 179 16 by decide, hn16, nodeHiBit_top_eq hr hc]
  · intro r hr
    rw [hregs r (fun h => hr (by simp at h ⊢; tauto)), jal_getReg s _ _ r (fun h => hr (by simp at h ⊢; tauto))]
  · intro a ha; rw [hm a ha, hmJ]

private theorem ver_fail_eq : AutoLayout.VR_PC_ver_fail = TP 350 := by decide

/-! ============================================================================
    SECTION 4: Halt / Reject Helper (`ver_fail`, words `350..352`)
    ============================================================================ -/

private theorem verFail_steps (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_ver_fail) :
    ∃ t : MachineState,
      Steps verifyImage s 2 2 t ∧
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 1#64 := by
  have hsub : CodeAt verifyImage (TP 350) vrBlkFail :=
    CodeAt.sub codeAt_verifyTop 350 2 (by rw [verifyTopCode_len]; decide)
  have hpc' : s.pc = TP 350 := hpc.trans ver_fail_eq
  have hst : Steps verifyImage s 2 2 _ := symRun_reloc vrSymFail vrIndepFail hsub s hpc' trivial
  set t := vrSymFail.res.st.toState s (vrSymFail.res.pc.eval s + (TP 350 - 0x1000#64)) with ht
  have htpc : t.pc = TP 352 := by
    simp only [ht, SymState.toState_pc, vrSymFail.res, E.eval]; decide
  refine ⟨t, hst, ?_, ?_, ?_⟩
  · rw [top_fetch_eq 352 _ rfl t htpc, decode_ecall]
  · simp [ht, vrSymFail.res, RegFile.get, E.eval]
  · simp [ht, vrSymFail.res, RegFile.get, E.eval]

private theorem verFail_simRun (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_ver_fail) :
    SimRun verifyImage s (pure (none : Option Unit)) 2
      (fun t res c => HaltOut t res ∧ res = none ∧ c = ⟨2, 2, 0, 0⟩) := by
  obtain ⟨t, hst, hf, hx5, hx10⟩ := verFail_steps s hpc
  refine (SimRun.of_steps_val (none : Option Unit) hst).conseq le_rfl ?_
  rintro u res c ⟨rfl, rfl, rfl⟩ _
  exact ⟨⟨hf, hx5, by simp [hx10]⟩, rfl, rfl⟩

/-! ============================================================================
    SECTION 5: Final PK Check (words `329..339`)
    ============================================================================ -/

private theorem verify_phase_pk (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (htRes : Option (BitVec 256)) (s : MachineState)
    (hmatch : match htRes with
      | none => s.pc = AutoLayout.VR_PC_ver_fail
      | some topRoot => s.pc = TP 329 ∧ HoutAt s topRoot ∧ InputsIntact s₀ s) :
    SimRun verifyImage s
      (match htRes with
       | none => pure none
       | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none) 10
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 10) := by
  have hsubPk0 : CodeAt verifyImage (TP 329) vrBlkPk0 :=
    CodeAt.sub codeAt_verifyTop 329 5 (by rw [verifyTopCode_len]; decide)
  have hsubPk1 : CodeAt verifyImage (TP 334) vrBlkPk1 :=
    CodeAt.sub codeAt_verifyTop 334 3 (by rw [verifyTopCode_len]; decide)
  have hsubOk : CodeAt verifyImage (TP 337) vrBlkOk :=
    CodeAt.sub codeAt_verifyTop 337 2 (by rw [verifyTopCode_len]; decide)
  cases htRes with
  | none =>
    refine (verFail_simRun s hmatch).conseq (by omega) ?_
    rintro t res c ⟨hh, rfl, rfl⟩ _
    exact ⟨hh, by simp⟩
  | some topRoot =>
    obtain ⟨hpc, ⟨hH0, hH8, _, _⟩, hinp⟩ := hmatch
    have hpk0 : s.getMem 32#64 = pk.extractLsb' 0 64 := by
      rw [hinp 32#64 (by decide)]; simpa [LAYOUT_PK] using hpk₀ 0 (by decide)
    have hpk1 : s.getMem 40#64 = pk.extractLsb' 64 64 := by
      rw [hinp 40#64 (by decide)]; simpa [LAYOUT_PK] using hpk₀ 1 (by decide)
    have hh0 : s.getMem 4608#64 = topRoot.extractLsb' 0 64 := by
      rw [show (4608#64 : Word) = ADDR_HOUT by decide]; exact hH0
    have hh8 : s.getMem 4616#64 = topRoot.extractLsb' 64 64 := by
      rw [show (4616#64 : Word) = ADDR_HOUT + 8#64 by decide]; exact hH8
    have hstPk0 : Steps verifyImage s 5 5 _ := symRun_reloc vrSymPk0 vrIndepPk0 hsubPk0 s hpc trivial
    set s1 := vrSymPk0.res.st.toState s (vrSymPk0.res.pc.eval s + (TP 329 - 0x1000#64)) with hs1_def
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilPk0 s _
    have hs1_6 : s1.getReg .x6 = 0x1200#64 := by simp [hs1_def, vrSymPk0.res, RegFile.get, E.eval]
    have hpk1' : s1.getMem 40#64 = pk.extractLsb' 64 64 := by rw [hmem1, hpk1]
    have hh8' : s1.getMem 4616#64 = topRoot.extractLsb' 64 64 := by rw [hmem1, hh8]
    have ha8 : (0x1200#64 : Word) + 8#64 = 4616#64 := by decide
    by_cases hlo0 : topRoot.extractLsb' 0 64 = pk.extractLsb' 0 64
    · have hpc1 : s1.pc = TP 334 := by
        simp only [hs1_def, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval, BinOp.eval, hh0, hpk0, hlo0,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        decide
      have hoblPk1 : vrSymPk1.res.obligs s1 := by
        simp only [Result.obligs, vrSymPk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_6]
        decide
      have hstPk1 : Steps verifyImage s1 3 3 _ := symRun_reloc vrSymPk1 vrIndepPk1 hsubPk1 s1 hpc1 hoblPk1
      set s2 := vrSymPk1.res.st.toState s1 (vrSymPk1.res.pc.eval s1 + (TP 334 - 0x1000#64)) with hs2_def
      by_cases hlo1 : topRoot.extractLsb' 64 64 = pk.extractLsb' 64 64
      · have hpk_eq : pkRootOf topRoot = pk := (pkRootOf_eq_iff topRoot pk).mpr ⟨hlo0, hlo1⟩
        simp only [hpk_eq, ↓reduceIte]
        have hpc2 : s2.pc = TP 337 := by
          simp only [hs2_def, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval, BinOp.eval, hs1_6,
            ha8, hh8', hpk1', hlo1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          decide
        have hstOk : Steps verifyImage s2 2 2 _ := symRun_reloc vrSymOk vrIndepOk hsubOk s2 hpc2 trivial
        set s3 := vrSymOk.res.st.toState s2 (vrSymOk.res.pc.eval s2 + (TP 337 - 0x1000#64)) with hs3_def
        have hpc3 : s3.pc = TP 339 := by
          simp only [hs3_def, SymState.toState_pc, vrSymOk.res, E.eval]; decide
        have hOkSteps : Steps verifyImage s 10 10 s3 :=
          Steps.of_eq ((hstPk0.trans hstPk1).trans hstOk) rfl rfl
        refine (SimRun.of_steps_val (some ()) hOkSteps).conseq le_rfl ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨⟨by rw [top_fetch_eq 339 _ rfl s3 hpc3, decode_ecall],
          by simp [hs3_def, vrSymOk.res, RegFile.get, E.eval],
          by simp [hs3_def, vrSymOk.res, RegFile.get, E.eval]⟩, by simp⟩
      · have hpk_ne : pkRootOf topRoot ≠ pk := fun h => hlo1 ((pkRootOf_eq_iff topRoot pk).mp h).2
        simp only [hpk_ne, ↓reduceIte]
        have hpc2 : s2.pc = AutoLayout.VR_PC_ver_fail := by
          simp only [hs2_def, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval, BinOp.eval, hs1_6,
            ha8, hh8', hpk1', bne_iff_ne.mpr hlo1, ↓reduceIte]
          decide
        have hP01 : Steps verifyImage s 8 8 s2 := Steps.of_eq (hstPk0.trans hstPk1) rfl rfl
        refine (SimRun.steps_then hP01 (verFail_simRun s2 hpc2)).conseq (by omega) ?_
        rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
        exact ⟨hh, by simp [ExecCost.add]⟩
    · have hpk_ne : pkRootOf topRoot ≠ pk := fun h => hlo0 ((pkRootOf_eq_iff topRoot pk).mp h).1
      simp only [hpk_ne, ↓reduceIte]
      have hpc1 : s1.pc = AutoLayout.VR_PC_ver_fail := by
        simp only [hs1_def, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval, BinOp.eval, hh0, hpk0,
          bne_iff_ne.mpr hlo0, ↓reduceIte]
        decide
      refine (SimRun.steps_then hstPk0 (verFail_simRun s1 hpc1)).conseq (by omega) ?_
      rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
      exact ⟨hh, by simp [ExecCost.add]⟩

/-! ============================================================================
    SECTION 6: the invariant after `unpack_sig`, `vdec`'s callees, BGS FTS (words `30..263`) + HT loop
    (words `264..328`) + PK check
    ============================================================================ -/

/-- `vdec`'s callee tables (written by `cinit`): the `HT_PARAMS` rank fields and the two WOTS DP tables. -/
private def VdecInv (s : MachineState) : Prop :=
  UnrankWots.HtRankParamsAt s ∧ UnrankWots.WotsDpTableAt 0 s ∧ UnrankWots.WotsDpTableAt 1 s

private theorem VdecInv.of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState} (h : VdecInv s)
    (hm : MemEqOutside rs s t)
    (hd : ∀ r ∈ rs, (r.2 ≤ 0x2c00 ∨ 0x2e00 ≤ r.1) ∧ (r.2 ≤ 0x40000 ∨ 0x60000 ≤ r.1)) : VdecInv t := by
  have e0 : UnrankWots.wotsGrpDpBase 0 = 0x40000 := by decide
  have e0' : UnrankWots.wotsGrpEnd 0 = 0x4f060 := by decide
  have e1 : UnrankWots.wotsGrpDpBase 1 = 0x50000 := by decide
  have e1' : UnrankWots.wotsGrpEnd 1 = 0x5ccb0 := by decide
  refine ⟨h.1.of_frame (fun a h1 h2 => hm a (fun r hr => by have := (hd r hr).1; omega)),
    h.2.1.of_memEqOutside hm (fun r hr => by have := (hd r hr).2; rw [e0, e0']; omega),
    h.2.2.of_memEqOutside hm (fun r hr => by have := (hd r hr).2; rw [e1, e1']; omega)⟩

/-- `HT_PARAMS`, the DP tables and the low memory of the verifier's stack frames are apart. -/
private theorem vdecInv_verHt : ∀ u v : MachineState, VdecInv u → MemEqOutside (verHtMem SP_INIT) u v →
    VdecInv v := fun u v h hm => h.of_memEqOutside hm (by unfold verHtMem SP_INIT; decide)

/-- `check_hwots_carry` from `vdec` (M1's `checkHwotsCarry_spec`), in the form `vdec_spec` takes. -/
private theorem vdec_chk (l : Nat) (hl : l < 4) (ans : BitVec 256) (u : MachineState)
    (hsp : u.getReg .x2 = SP_INIT) (hH : HoutAt u ans) (hV : VdecInv u) :
    ∀ u' : MachineState, u'.pc = AutoLayout.VR_PC_check_hwots_carry →
      u'.getReg .x10 = BitVec.ofNat 64 l →
      MemEqOutside [((u.getReg .x2).toNat - 16, (u.getReg .x2).toNat)] u u' →
      ∃ (k c : Nat) (t : MachineState), k ≤ 44 ∧ c ≤ 62 ∧ Steps verifyImage u' k c t ∧
        t.pc = u'.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved vdecClob u' t ∧ (∀ a, t.getMem a = u'.getMem a) ∧
        match Carry1.decodePairC l ans with
        | none => t.getReg .x10 = 0#64
        | some (v, d) => t.getReg .x10 = 1#64 ∧ t.getReg .x12 = BitVec.ofNat 64 d ∧
            ∃ rank, rank < N_HTX l ∧ Carry1.unrankWots l rank = v ∧
              t.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) ∧
              t.getReg .x13 = BitVec.ofNat 64 (rank / 2 ^ 64) := by
  intro u' hpc' ha0' hm'
  have hsp' : (u.getReg .x2).toNat = 0xffee00 := by rw [hsp]; rfl
  have hfr : ∀ r ∈ [((u.getReg .x2).toNat - 16, (u.getReg .x2).toNat)], 0x10000 ≤ r.1 := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega
  have hrank : UnrankWots.HtRankParamsAt u' :=
    hV.1.of_frame (fun a h1 h2 => hm' a (fun r hr => by have := hfr r hr; omega))
  have hH' : HoutAt u' ans := HoutAt.of_memEqOutside hm' (fun r hr => by have := hfr r hr; omega) hH
  obtain ⟨k, c, t, hk, hc, hst, hpcT, ha0T, hok, hregs, hmem⟩ :=
    UnrankWots.checkHwotsCarry_spec codeAt_checkHwotsCarry_verify l hl ans u' hpc' ha0' hrank
      hH'.1 hH'.2.1 hH'.2.2.1
  refine ⟨k, c, t, ?_, ?_, hst, hpcT, ?_, hmem, ?_⟩
  · split_ifs at hk <;> omega
  · split_ifs at hc <;> omega
  · intro r hr
    exact hregs r (by simpa [UnrankWots.checkHwotsCarryClob, vdecClob] using hr)
  · by_cases hok' : UnrankWots.hwotsCarryOk l ans
    · rw [if_pos hok'] at ha0T
      have h3 := hok hok'
      dsimp only at h3
      obtain ⟨h11, h12, h13⟩ := h3
      have hN : 0 < N_HTX l := by
        rcases Nat.eq_zero_or_pos (N_HTX l) with h0 | h0
        · unfold UnrankWots.hwotsCarryOk at hok'; rw [h0, Nat.mul_zero] at hok'
          exact absurd hok' (Nat.not_lt_zero _)
        · exact h0
      have hd : Carry1.decodePairC l ans = some (Carry1.unrankWots l (Carry1.hwX ans % N_HTX l),
          Carry1.hwX ans / N_HTX l % Carry1.htDigitRadix l) := by
        rw [Carry1.decodePairC_eq_some_iff]
        exact ⟨hok', rfl, rfl⟩
      rw [hd]
      exact ⟨ha0T, h12, Carry1.hwX ans % N_HTX l, Nat.mod_lt _ hN, rfl, h11, h13⟩
    · rw [if_neg hok'] at ha0T
      have hd : Carry1.decodePairC l ans = none := by
        cases h : Carry1.decodePairC l ans with
        | none => rfl
        | some x => exact absurd ((UnrankWots.decodePairC_isSome_iff_ok l ans).mp (by rw [h]; rfl)) hok'
      rw [hd]; exact ha0T

/-- `wots_unrank` from `vdec` (M1's `wotsUnrank_spec_verify`), in the form `vdec_spec` takes. -/
private theorem vdec_unr (l : Nat) (hl : l < 4) (u : MachineState)
    (hsp : u.getReg .x2 = SP_INIT) (hV : VdecInv u) :
    ∀ (rank : Nat) (u' : MachineState), rank < N_HTX l → u'.pc = AutoLayout.VR_PC_wots_unrank →
      u'.getReg .x10 = BitVec.ofNat 64 l → u'.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) →
      u'.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) → u'.getReg .x2 = u.getReg .x2 + 0xfffffffffffffff0#64 →
      MemEqOutside [((u.getReg .x2).toNat - 16, (u.getReg .x2).toNat), (0x2ec0 + 8 * l, 0x2ec8 + 8 * l)] u u' →
      ∃ (k c : Nat) (t : MachineState), k ≤ vdecU l ∧ c ≤ vdecU l ∧ Steps verifyImage u' k c t ∧
        t.pc = u'.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved vdecClob u' t ∧
        MemEqOutside [(0x1300, 0x1318), ((u'.getReg .x2).toNat - 96, (u'.getReg .x2).toNat)] u' t ∧
        t.getReg .x10 = BitVec.ofNat 64 (step1Idx l (Carry1.unrankWots l rank)) ∧
        ∀ ci < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = wotsNat (Carry1.unrankWots l rank) ci := by
  intro rank u' hrank hpc' ha0 ha1 ha2 hsp2 hm'
  have hsp' : (u.getReg .x2).toNat = 0xffee00 := by rw [hsp]; rfl
  have hd : ∀ r ∈ [((u.getReg .x2).toNat - 16, (u.getReg .x2).toNat), (0x2ec0 + 8 * l, 0x2ec8 + 8 * l)],
      (r.2 ≤ 0x2c00 ∨ 0x2e00 ≤ r.1) ∧ (r.2 ≤ 0x40000 ∨ 0x60000 ≤ r.1) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> (dsimp only; omega)
  have hV' := hV.of_memEqOutside hm' hd
  have hsp2' : (u'.getReg .x2).toNat = 0xffedf0 := by rw [hsp2, hsp]; decide
  have hgrp : UnrankWots.WotsDpTableAt (UnrankWots.wotsGrpOfLayer l) u' := by
    unfold UnrankWots.wotsGrpOfLayer
    split_ifs
    · exact hV'.2.1
    · exact hV'.2.2
  have hrp := hV'.1 l hl
  dsimp only at hrp
  obtain ⟨hN0, hN1, -, -, -⟩ := hrp
  obtain ⟨k, c, t, hk, hc, hst, hpcT, ha0T, hregs, hmem, hdig⟩ :=
    UnrankWots.wotsUnrank_spec_verify l rank hl hrank u' hpc' hgrp
      (by unfold UnrankWots.SpWotsUnrankOk; rw [hsp2']; decide) hN0 hN1 ha0 ha1 ha2
  refine ⟨k, c, t, hk, hc, hst, hpcT,
    fun r hr => hregs r (by simpa [UnrankWots.wotsUnrankClob, vdecClob] using hr), hmem, ha0T, fun ci hci => ?_⟩
  have h24 : ci < 24 := lt_of_lt_of_le hci (htL_le_24 l)
  rw [hdig ci hci, BitVec.toNat_ofNat]
  unfold wotsNat
  rw [dif_pos h24]
  exact Nat.mod_eq_of_lt (lt_trans (Carry1.unrankWots l rank ⟨ci, h24⟩).isLt (by norm_num))

/-- **`vdec`'s contract** at the verifier's stack (`VerHtLoop.VdecContract`), from `VerCarry.vdec_spec` and the two
    callee specs. -/
private theorem vdecContract_init : VdecContract SP_INIT VdecInv := by
  intro l ans u hl hpc hgp ha0 hsp hH hV
  have hsp' : (u.getReg .x2).toNat = 0xffee00 := by rw [hsp]; rfl
  obtain ⟨k, c, t, hk, hc, hst, hpcT, hregs, hmem, hmatch⟩ := vdec_spec l hl ans (vdecU l) u hpc hgp ha0
    (by rw [hsp']; try decide) (by rw [hsp']; try decide) (by rw [hsp']; try decide)
    (vdec_chk l hl ans u hsp hH hV) (vdec_unr l hl u hsp hV)
  refine ⟨k, c, t, by omega, by omega, hst, hpcT, hregs, ?_, hmatch⟩
  rw [hsp] at hmem; exact hmem

/-- What the phases after `unpack_sig` keep: the wire nodes in `NARR` with node `179` = `n`, `HT_PARAMS`'s layer
    fields, the HT counters, the quotient digit at `HIDIG[178]` and `vdec`'s callee tables. -/
private def PostInv (p : ParsedSig) (n : Node) (sq : Nat) (s : MachineState) : Prop :=
  NarrSigAt s (topFillSig p n) ∧ HtLayerParamsAt s ∧ CtrsHtAt p s ∧
  s.getByte 0x49b2#64 = BitVec.ofNat 8 sq ∧ VdecInv s

/-- Ranges that avoid what `PostInv` reads. -/
private def PostSafe (ranges : List (Nat × Nat)) : Prop :=
  HtSafe ranges ∧ ∀ rng ∈ ranges, (rng.2 ≤ 0x49b0 ∨ 0x49b8 ≤ rng.1) ∧ (rng.2 ≤ 0x40000 ∨ 0x60000 ≤ rng.1)

private theorem sqByte_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {sq : Nat}
    (h : s.getByte 0x49b2#64 = BitVec.ofNat 8 sq) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ 0x49b0 ∨ 0x49b8 ≤ rng.1) : t.getByte 0x49b2#64 = BitVec.ofNat 8 sq := by
  have h0 : t.getMem 0x49b0#64 = s.getMem 0x49b0#64 := hm _ (fun rng hrng => by
    have := hr rng hrng; rw [show (0x49b0#64 : Word).toNat = 0x49b0 from rfl]; omega)
  rw [← h]
  unfold MachineState.getByte
  rw [show alignToDword 0x49b2#64 = 0x49b0#64 by decide, h0]

private theorem PostInv.of_memEqOutside {ranges : List (Nat × Nat)} {p : ParsedSig} {n : Node} {sq : Nat}
    {s t : MachineState} (h : PostInv p n sq s) (hm : MemEqOutside ranges s t) (hs : PostSafe ranges) :
    PostInv p n sq t := by
  obtain ⟨hn, hpar, hctr, hq, hv⟩ := h
  exact ⟨fun i hi => NarrAt.of_memEqOutside hi hm (fun rng hrng => (hs.1 rng hrng).2.2) (hn i hi),
    htParams_of_memEqOutside hpar hm (fun rng hrng => (hs.1 rng hrng).2.1),
    ctrsHt_of_memEqOutside hctr hm (fun rng hrng => (hs.1 rng hrng).1),
    sqByte_of_memEqOutside hq hm (fun rng hrng => (hs.2 rng hrng).1),
    hv.of_memEqOutside hm (fun rng hrng => ⟨(hs.1 rng hrng).2.1, (hs.2 rng hrng).2⟩)⟩

private theorem PostInv.of_memEq {p : ParsedSig} {n : Node} {sq : Nat} {s t : MachineState}
    (h : PostInv p n sq s) (hm : ∀ a, t.getMem a = s.getMem a) : PostInv p n sq t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- Every wire node but `179` is `p`'s. -/
private theorem narrExcept_of_fill {s : MachineState} {p : ParsedSig} {n : Node}
    (h : NarrSigAt s (topFillSig p n)) : NarrExcept s p := fun i hi hne => by
  have h' := h i hi
  rwa [narrNodeOf_topFillSig, if_neg (show ¬ (i = 179) from hne)] at h'

private theorem narr179_of_fill {s : MachineState} {p : ParsedSig} {n : Node}
    (h : NarrSigAt s (topFillSig p n)) : NarrAt s 179 n := by
  have h' := h 179 (by decide)
  rwa [narrNodeOf_topFillSig, if_pos rfl] at h'

private theorem postSafe_bgs : PostSafe verBgsFtsMem := by unfold PostSafe HtSafe verBgsFtsMem; decide
private theorem postSafe_er : PostSafe bgsExtractRanksMem := by
  unfold PostSafe HtSafe bgsExtractRanksMem; decide
private theorem postSafe_hbuf : PostSafe [(0x1000, 0x1040)] := by unfold PostSafe HtSafe; decide
private theorem postSafe_dig : PostSafe [(0x1240, 0x1260)] := by unfold PostSafe HtSafe; decide

/-- Steps / cycles of the tail (BGS FTS, `li gp, 0`, the HT loop, the PK check). -/
private def TAIL_STEPS : Nat := 103287
private def TAIL_CYCLES : Nat := 441506

private theorem verify_tail (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (p : ParsedSig) (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val)
    (cin : Carry1.TopCarry) (hcg : cin.gate < 2 ^ 16) (hcr : cin.raw < 2 ^ 42) (hcs : cin.sq < 64)
    (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (s : MachineState) (hpc : s.pc = TP 30) (hsp : s.getReg .x2 = SP_INIT)
    (hdig : DigValid ans s) (hinv : PostInv p (topNodeC cin) cin.sq s) (hccap : CCapTableAt s)
    (hdp : BgsDpTableAt s) (hranks : RanksAt ans s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s
      (do
        let children ← bgsVerifyFtsM gd (bgsNodesOf p)
        let topRes ← verifyHtLoop p cin D_LAYERS gd.pos.toNat children []
        match topRes with
        | none => pure none
        | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none)
      TAIL_STEPS
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ TAIL_CYCLES) := by
  have hfts := verBgsFts_spec ans gd hdec (topFillSig p (topNodeC cin)) s hpc hdig.1 hdig.2.1 hinv.1 hccap hdp
    hranks
  rw [bgsNodesOf_topFillSig] at hfts
  have hsp_al : SP_INIT.toNat % 8 = 0 := spOK_init.1
  have hsp_lo : 0x6000 ≤ SP_INIT.toNat := spOK_init.2.1
  have hsp_hi : SP_INIT.toNat ≤ MEMORY_BYTES := spOK_init.2.2
  have hframe_ht : ∀ rng ∈ verHtMem SP_INIT, 0x1000 ≤ rng.1 := by
    unfold verHtMem SP_INIT; decide
  have hframe_bgs : ∀ rng ∈ verBgsFtsMem, 0x1000 ≤ rng.1 := by
    unfold verBgsFtsMem; decide
  obtain ⟨hmS, hmC⟩ := bgsFtsMax_eq
  obtain ⟨hhS, hhC⟩ := htLoopMax_four
  refine (SimRun.bind hfts (m₂ := 1 + htLoopMaxSteps 4 0 + 10)
    (P₂ := fun _ _ _ t o c => HaltOut t o ∧ c.cycles ≤ 1 + htLoopMaxCycles 4 0 + 10)
    (fun s1 ch c1 ⟨hpc1, hC1, hx4, hrg1, hm1, _, _⟩ _ => by
      have hinv1 : PostInv p (topNodeC cin) cin.sq s1 := hinv.of_memEqOutside hm1 postSafe_bgs
      have hinp1 : InputsIntact s₀ s1 := hinp.of_memEqOutside hm1 hframe_bgs
      have hsp1 : s1.getReg .x2 = SP_INIT := by
        rw [hrg1 .x2 (by unfold verBgsLayerClob; decide), hsp]
      obtain ⟨hn1, hpar1, hctr1, hq1, hv1⟩ := hinv1
      have hht := verHt_spec p cin SP_INIT hsp_al hsp_lo hsp_hi VdecInv vdecContract_init vdecInv_verHt hctrs
        hcg hcr hcs gd.pos.toNat ch s1 gd.pos.isLt hpc1 hsp1 hx4 hC1 ⟨narrExcept_of_fill hn1, hpar1, hctr1⟩
        ⟨narr179_of_fill hn1, hq1, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ hv1
      exact (SimRun.bind hht (m₂ := 10) (P₂ := fun _ _ _ t o c => HaltOut t o ∧ c.cycles ≤ 10)
        (fun s2 res c2 ⟨_, _, hmatch⟩ _ =>
          verify_phase_pk s₀ pk hpk₀ res s2 (by
            cases res with
            | none => exact hmatch
            | some r => exact ⟨hmatch.1, hmatch.2.1, hinp1.of_memEqOutside hmatch.2.2.1 hframe_ht⟩))).conseq
        le_rfl (by
          rintro t o c ⟨s2, res, c2, c3, ⟨_, hcy2, _⟩, _, ⟨hh, hcy3⟩, _, rfl⟩ _
          exact ⟨hh, by simp only [ExecCost.add]; omega⟩))).conseq
    (by unfold TAIL_STEPS; omega) ?_
  rintro t o c ⟨s1, ch, c1, c2, ⟨_, _, _, _, _, _, hcy1⟩, _, ⟨hh, hcy2⟩, _, rfl⟩ _
  exact ⟨hh, by simp only [ExecCost.add]; unfold TAIL_CYCLES; omega⟩

/-! ============================================================================
    SECTION 7: `check_hmsg` / `extract_ranks` (words `27..29`), then the tail
    ============================================================================ -/

private theorem verify_phase2_chk (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (p : ParsedSig) (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val)
    (cin : Carry1.TopCarry) (hcg : cin.gate < 2 ^ 16) (hcr : cin.raw < 2 ^ 42) (hcs : cin.sq < 64)
    (mAns : BitVec 256)
    (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_bgs_check_hmsg) (hra : s.getReg .x1 = TP 28)
    (hsp : s.getReg .x2 = SP_INIT)
    (hdig : DigValid mAns s) (hinv : PostInv p (topNodeC cin) cin.sq s) (hccap : CCapTableAt s)
    (hdp : BgsDpTableAt s) (hsel : SelTableAt s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s
      (match decodeHMsg mAns with
       | none => pure none
       | some gd => do
           let children ← bgsVerifyFtsM gd (bgsNodesOf p)
           let topRes ← verifyHtLoop p cin D_LAYERS gd.pos.toNat children []
           match topRes with
           | none => pure none
           | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none)
      (TAIL_STEPS + 212)
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ TAIL_CYCLES + 272) := by
  have hsubChk : CodeAt verifyImage (TP 28) vrBlkHMsgChk :=
    CodeAt.sub codeAt_verifyTop 28 1 (by rw [verifyTopCode_len]; decide)
  obtain ⟨hd0, hd1, hd2, hd3⟩ := hdig
  obtain ⟨kCh, cCh, sC1, hkCh, hcCh, hstCh, hpcC1, hsC1_a0, hregsCh, hmemCh⟩ :=
    bgsCheckHMsg_spec codeAt_bgsCheckHMsg_verify mAns s hpc hd0 hd1 hd2 hd3
  have hpcC1' : sC1.pc = TP 28 := by rw [hpcC1, hra]; decide
  have hmemC1 : ∀ a, sC1.getMem a = s.getMem a := fun a => hmemCh a
  have hspC1 : sC1.getReg .x2 = SP_INIT :=
    (hregsCh .x2 (by unfold bgsCheckHMsgClob; decide)).trans hsp
  have hstChk : Steps verifyImage sC1 1 1 _ :=
    symRun_reloc vrSymHMsgChk vrIndepHMsgChk hsubChk sC1 hpcC1' trivial
  set s7 := vrSymHMsgChk.res.st.toState sC1
    (vrSymHMsgChk.res.pc.eval sC1 + (TP 28 - 0x1000#64)) with hs7_def
  have hregs7 : RegsPreserved [] sC1 s7 := SymState.regsPreserved vrPresHMsgChk sC1 _
  have hmem7 : ∀ a, s7.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vrMemNilHMsgChk sC1 _ a).trans (hmemC1 a)
  have hChkAll : Steps verifyImage s (kCh + 1) (cCh + 1) s7 :=
    Steps.of_eq (hstCh.trans hstChk) (by omega) (by omega)
  have hiff := decodeHMsg_isSome_iff_gateOk mAns
  cases hdm : decodeHMsg mAns with
  | none =>
    have hg : ¬ hmsgGateOk mAns := fun hg => by
      have h1 := hiff.mpr hg
      rw [hdm] at h1; simp at h1
    have hsC1_a0' : sC1.getReg .x10 = 0#64 := by rw [hsC1_a0, if_neg hg]
    have hpc7 : s7.pc = AutoLayout.VR_PC_ver_fail := by
      simp only [hs7_def, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        beq_self_eq_true, ↓reduceIte]
      decide
    refine (SimRun.steps_then hChkAll (verFail_simRun s7 hpc7)).conseq (by unfold TAIL_STEPS; omega) ?_
    rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
    exact ⟨hh, by simp [ExecCost.add]; unfold TAIL_CYCLES; omega⟩
  | some gd =>
    have hg : hmsgGateOk mAns := hiff.mp (by rw [hdm]; rfl)
    have hsC1_a0' : sC1.getReg .x10 = 1#64 := by rw [hsC1_a0, if_pos hg]
    have hpc7 : s7.pc = TP 29 := by
      simp only [hs7_def, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
      decide
    have hstJE := vrCallEr s7 hpc7
    set s8 := (s7.setReg .x1 (TP 30)).setPC AutoLayout.VR_PC_bgs_extract_ranks with hs8
    have hmem8 : ∀ a, s8.getMem a = s.getMem a := fun a => (memEq_jal s7 _ _ a).trans (hmem7 a)
    have hsel8 : SelTableAt s8 := hsel.of_getMem_eq (fun a _ => hmem8 a)
    obtain ⟨s9, hst9, hpc9, hranks9, hregs9, hmem9⟩ :=
      bgsExtractRanks_spec codeAt_bgsExtractRanks_verify mAns s8 (jal_pc s7 _ _)
        (by rw [hmem8]; exact hd2) (by rw [hmem8]; exact hd3) hsel8
    have hra8 : s8.getReg .x1 = TP 30 := jal_ra s7 _ _
    have hpc9' : s9.pc = TP 30 := by rw [hpc9, hra8]; decide
    have hm9 : MemEqOutside bgsExtractRanksMem s s9 := fun a ha => (hmem9 a ha).trans (hmem8 a)
    have hal_er : ∀ rng ∈ bgsExtractRanksMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
      unfold bgsExtractRanksMem; decide
    have hsp9 : s9.getReg .x2 = SP_INIT :=
      (hregs9 .x2 (by unfold bgsExtractRanksClob; decide)).trans
        ((jal_getReg s7 _ _ .x2 (by decide)).trans ((hregs7 .x2 (by decide)).trans hspC1))
    have hdig9 : DigValid mAns s9 :=
      DigValid.of_memEqOutside ⟨hd0, hd1, hd2, hd3⟩ hm9 (by unfold bgsExtractRanksMem; decide)
    have hPre : Steps verifyImage s (kCh + 1 + 1 + 174) (cCh + 1 + 1 + 234) s9 :=
      Steps.of_eq ((hChkAll.trans hstJE).trans hst9) (by omega) (by omega)
    refine (SimRun.steps_then hPre
      (verify_tail s₀ pk hpk₀ p hctrs cin hcg hcr hcs mAns gd hdm s9 hpc9' hsp9 hdig9
        (hinv.of_memEqOutside hm9 postSafe_er)
        (ccap_of_memEqOutside hccap hm9 hal_er (by unfold bgsExtractRanksMem; decide))
        (dp_of_memEqOutside hdp hm9 hal_er (by unfold bgsExtractRanksMem; decide))
        hranks9
        (hinp.of_memEqOutside hm9 (by unfold bgsExtractRanksMem; decide)))).conseq (by omega) ?_
    rintro t res c ⟨c', ⟨hh, hcy⟩, _, rfl⟩ _
    exact ⟨hh, by simp only [ExecCost.add]; omega⟩

set_option maxRecDepth 100000 in
/-- Phase 2 from word `27` (gate carry): `vgate` ORs `c16 = gateC16 mAns` into `NARR[179]` (`raw · 2^16` becomes
    `c16 + 2^16 · raw`) and clears it in `DIG`, then `verify_phase2_chk` on `gateXor c16 mAns` (`decodeHMsgLo mAns`)
    with the carry `⟨c16, raw, sq⟩`. -/
private theorem verify_phase2 (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (p : ParsedSig) (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val)
    (raw sq : Nat) (hr : raw < 2 ^ 42) (hsq : sq < 64)
    (mAns : BitVec 256)
    (s : MachineState) (hpc : s.pc = TP 27) (hsp : s.getReg .x2 = SP_INIT)
    (hdig : DigValid mAns s) (hinv : PostInv p (BitVec.ofNat 129 (raw * 2 ^ 16)) sq s) (hccap : CCapTableAt s)
    (hdp : BgsDpTableAt s) (hsel : SelTableAt s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s
      (match decodeHMsgLo mAns with
       | none => pure none
       | some gd => do
           let children ← bgsVerifyFtsM gd (bgsNodesOf p)
           let topRes ← verifyHtLoop p ⟨gateC16 mAns, raw, sq⟩ D_LAYERS gd.pos.toNat children []
           match topRes with
           | none => pure none
           | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none)
      (TAIL_STEPS + 212 + 21)
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ TAIL_CYCLES + 272 + 21) := by
  have hc := gateC16_lt mAns
  obtain ⟨hn, hpar, hctr, hq, hv⟩ := hinv
  obtain ⟨t, hst, hpcT, hraT, hdigT, hnT, hregsT, hm⟩ := vgate_spec mAns raw hr s hpc hdig (narr179_of_fill hn)
  have hal : ∀ rng ∈ [((0x1240 : Nat), (0x1250 : Nat)), (0x4660, 0x4668)], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
    decide
  have hnarrT : NarrSigAt t (topFillSig p (BitVec.ofNat 129 (gateC16 mAns + 2 ^ 16 * raw))) := by
    intro i hi
    by_cases h179 : i = 179
    · subst h179
      rw [narrNodeOf_topFillSig, if_pos rfl]
      exact hnT
    · have hprev := hn i hi
      rw [narrNodeOf_topFillSig, if_neg h179] at hprev ⊢
      have hiN : i < 180 := hi
      have hsame : ∀ off < 24, t.getMem (narrW i off) = s.getMem (narrW i off) := fun off hoff => by
        have hN : (narrW i off).toNat = 0x3000 + 32 * i + off := narrW_toNat (by unfold N_NARR; omega) (by omega)
        exact hm (narrW i off) (by
          intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (dsimp only; omega))
      exact ⟨(hsame 0 (by norm_num)).trans hprev.1, (hsame 8 (by norm_num)).trans hprev.2.1,
        (hsame 16 (by norm_num)).trans hprev.2.2⟩
  have hinvT : PostInv p (topNodeC ⟨gateC16 mAns, raw, sq⟩) sq t :=
    ⟨hnarrT,
     htParams_of_memEqOutside hpar hm (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega),
     ctrsHt_of_memEqOutside hctr hm (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega),
     sqByte_of_memEqOutside hq hm (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega),
     hv.of_memEqOutside hm (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)⟩
  refine (SimRun.steps_then hst (verify_phase2_chk s₀ pk hpk₀ p hctrs ⟨gateC16 mAns, raw, sq⟩ hc hr hsq
      (gateXor (gateC16 mAns) mAns) t hpcT hraT
      (by rw [hregsT .x2 (by decide), hsp]) hdigT hinvT
      (ccap_of_memEqOutside hccap hm hal (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega))
      (dp_of_memEqOutside hdp hm hal (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega))
      (hsel.of_memEqOutside hm (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                   rcases hr with rfl | rfl <;> (unfold SEL_LO; decide)))
      (hinp.of_memEqOutside hm (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)))).conseq (by omega) ?_
  rintro t' res c ⟨c', ⟨hh, hcy⟩, _, rfl⟩ _
  exact ⟨hh, by simp only [ExecCost.add]; omega⟩

/-! ============================================================================
    SECTION 8: `R` and `H_msg` (words `4..26`), then phase 2
    ============================================================================ -/

private theorem htSafe_hbuf : HtSafe [(0x1000, 0x1040)] := by unfold HtSafe; decide
private theorem htSafe_dig : HtSafe [(0x1240, 0x1260)] := by unfold HtSafe; decide

private theorem writeHash_memEqOutside_dig (s : MachineState) (mAns : BitVec 256)
    (hs12 : s.getReg .x12 = ADDR_DIG) :
    MemEqOutside [(0x1240, 0x1260)] s (writeHash s mAns) := by
  apply writeHash_memEqOutside s mAns
  intro k hk addr haddr
  rw [hs12]
  have ha := haddr (0x1240, 0x1260) List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide

/-- Phase 1 from word `4`: the `R` node, the `H_msg` query, then phase 2. The ideal is `Scheme.verifyCore` on the
    wire signature `⟨p, raw, sq⟩`. -/
private theorem verify_phase1 (s₀ : MachineState) (msg : Message) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64)
    (p : ParsedSig) (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val)
    (raw sq : Nat) (hr : raw < 2 ^ 42) (hsq : sq < 64)
    (s : MachineState) (hpc : s.pc = TP 4) (hsp : s.getReg .x2 = SP_INIT)
    (hinv : PostInv p (BitVec.ofNat 129 (raw * 2 ^ 16)) sq s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s)
    (hsel : SelTableAt s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s (verifyCore msg pk ⟨p, raw, sq⟩)
      (TAIL_STEPS + 212 + 21 + 30)
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ TAIL_CYCLES + 272 + 21 + 159) := by
  unfold verifyCore carryOfW
  dsimp only
  have hsubRI : CodeAt verifyImage (TP 4) vrBlkRIdx :=
    CodeAt.sub codeAt_verifyTop 4 1 (by rw [verifyTopCode_len]; decide)
  have hsubHM : CodeAt verifyImage (TP 6) vrBlkHMsg :=
    CodeAt.sub codeAt_verifyTop 6 20 (by rw [verifyTopCode_len]; decide)
  -- li a0, 13 (word 4)
  have hst1 : Steps verifyImage s 1 1 _ := symRun_reloc vrSymRIdx vrIndepRIdx hsubRI s hpc trivial
  set s1 := vrSymRIdx.res.st.toState s (vrSymRIdx.res.pc.eval s + (TP 4 - 0x1000#64)) with hs1_def
  have hpc1 : s1.pc = TP 5 := by simp only [hs1_def, SymState.toState_pc, vrSymRIdx.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved vrPresRIdx s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilRIdx s _
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 13 := by simp [hs1_def, vrSymRIdx.res, RegFile.get, E.eval]
  -- call read_sig_node (word 5): `R` node = `NARR[13]`
  have hstJ := vrCallRsn s1 hpc1
  set s2 := (s1.setReg .x1 (TP 6)).setPC AutoLayout.VR_PC_read_sig_node with hs2_def
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (memEq_jal s1 _ _ a).trans (hmem1 a)
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 13 := (jal_getReg s1 _ _ .x10 (by decide)).trans hs1_10
  have hnarr2 : NarrAt s2 13 (narrNodeOf (topFillSig p (BitVec.ofNat 129 (raw * 2 ^ 16))) 13) := by
    have h := hinv.1 13 (by decide)
    exact ⟨(hmem2 _).trans h.1, (hmem2 _).trans h.2.1, (hmem2 _).trans h.2.2⟩
  obtain ⟨s3, hst3, hpc3, h14, h15, h16, hmem3, hregs3⟩ :=
    readSigNode_narr codeAt_readSigNode_verify s2 (jal_pc s1 _ _) 13 (by decide) hs2_10 _ hnarr2
  have hR : narrNodeOf (topFillSig p (BitVec.ofNat 129 (raw * 2 ^ 16))) 13 = p.r.setWidth 129 := by
    rw [narrNodeOf_topFillSig, if_neg (by decide)]; exact narrNodeOf_R p
  rw [hR] at h14 h15 h16
  obtain ⟨hr0, hr1, hr2⟩ := rVal_hmsg_regs p.r
  rw [hr0] at h14; rw [hr1] at h15; rw [hr2] at h16
  have hra2 : s2.getReg .x1 = TP 6 := jal_ra s1 _ _
  have hpc3' : s3.pc = TP 6 := by rw [hpc3, hra2]; decide
  have hmem3' : ∀ a, s3.getMem a = s.getMem a := fun a => (hmem3 a).trans (hmem2 a)
  have hsp3 : s3.getReg .x2 = SP_INIT :=
    (hregs3 .x2 (by unfold readSigNodeClob; decide)).trans
      ((jal_getReg s1 _ _ .x2 (by decide)).trans ((hregs1 .x2 (by decide)).trans hsp))
  -- H_msg block (words 6..25)
  have hst4 : Steps verifyImage s3 20 20 _ := symRun_reloc vrSymHMsg vrIndepHMsg hsubHM s3 hpc3' trivial
  set s4 := vrSymHMsg.res.st.toState s3 (vrSymHMsg.res.pc.eval s3 + (TP 6 - 0x1000#64)) with hs4_def
  have hregs4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s3 s4 :=
    SymState.regsPreserved vrPresHMsg s3 _
  have hpc4 : s4.pc = TP 26 := by simp only [hs4_def, SymState.toState_pc, vrSymHMsg.res, E.eval]; decide
  have hs4_5 : s4.getReg .x5 = 0#64 := by simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval]
  have hs4_10 : s4.getReg .x10 = ADDR_HBUF := by
    simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval]
  have hs4_12 : s4.getReg .x12 = ADDR_DIG := by
    simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval, ADDR_DIG]
  have hm4 : MemEqOutside [(0x1000, 0x1040)] s3 s4 := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have ha' := ha (0x1000, 0x1040) List.mem_cons_self
    simp only [vrSymHMsg.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide)
  have hfEcall : fetch verifyImage s4 = some (.base .ECALL) := by
    rw [top_fetch_eq 26 _ rfl s4 hpc4, decode_ecall]
  have hvalid : hashArgumentsValid s4 = true :=
    hashArgumentsValid_of s4 ADDR_HBUF ADDR_DIG 1 hs4_10 hs4_11 hs4_12 le_rfl (by decide) (by decide)
      (by decide) (by decide)
  have hinp3 : InputsIntact s₀ s3 := hinp.of_memEq hmem3'
  have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have hquery : hashInput s4 = wireHMsg p.r msg := by
    rw [hashInput_eq_mkQuery s4 ADDR_HBUF 1 le_rfl hs4_10 hs4_11 (by decide) (by decide)]
    unfold wireHMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, h16, hsh8, ↓reduceIte]
      decide
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact h14
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact h15
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 48#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 0 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 56#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 1 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 64#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 2 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 72#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 3 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
  -- invariants at s4
  have hinv3 : PostInv p (BitVec.ofNat 129 (raw * 2 ^ 16)) sq s3 := hinv.of_memEq hmem3'
  have hinv4 : PostInv p (BitVec.ofNat 129 (raw * 2 ^ 16)) sq s4 := hinv3.of_memEqOutside hm4 postSafe_hbuf
  have hal_hbuf : ∀ rng ∈ [((0x1000 : Nat), (0x1040 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by decide
  have hccap4 : CCapTableAt s4 :=
    ccap_of_memEqOutside (ccap_of_memEq hccap hmem3') hm4 hal_hbuf (by decide)
  have hdp4 : BgsDpTableAt s4 := dp_of_memEqOutside (dp_of_memEq hdp hmem3') hm4 hal_hbuf (by decide)
  have hsel4 : SelTableAt s4 :=
    (hsel.of_getMem_eq (fun a _ => hmem3' a)).of_memEqOutside hm4 (by unfold SEL_LO; decide)
  have hinp4 : InputsIntact s₀ s4 := hinp3.of_memEqOutside hm4 (by decide)
  have hsp4 : s4.getReg .x2 = SP_INIT := by rw [hregs4 .x2 (by decide), hsp3]
  have hPre : Steps verifyImage s (1 + 1 + 7 + 20) (1 + 1 + 7 + 20) s4 :=
    Steps.of_eq (((hst1.trans hstJ).trans hst3).trans hst4) (by omega) (by omega)
  have hHMsgRun := SimRun.steps_then hPre (SimRun.of_hash hfEcall hs4_5 hvalid hquery)
  refine (SimRun.bind hHMsgRun (m₂ := TAIL_STEPS + 212 + 21)
    (P₂ := fun _ _ _ t o c => HaltOut t o ∧ c.cycles ≤ TAIL_CYCLES + 272 + 21)
    (fun sHash mAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
      subst hsHash_eq
      have hpcH : (writeHash s4 mAns).pc = TP 27 := by rw [writeHash_pc, hpc4]; decide
      have hspH : (writeHash s4 mAns).getReg .x2 = SP_INIT := by rw [writeHash_getReg, hsp4]
      have hwDig := writeHash_getMem_words s4 mAns
      rw [hs4_12] at hwDig
      have hdigH : DigValid mAns (writeHash s4 mAns) :=
        ⟨hwDig.1, hwDig.2.1, hwDig.2.2.1, hwDig.2.2.2⟩
      have hmH := writeHash_memEqOutside_dig s4 mAns hs4_12
      have hal_dig : ∀ rng ∈ [((0x1240 : Nat), (0x1260 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
        decide
      exact verify_phase2 s₀ pk hpk₀ p hctrs raw sq hr hsq mAns (writeHash s4 mAns) hpcH hspH hdigH
        (hinv4.of_memEqOutside hmH postSafe_dig)
        (ccap_of_memEqOutside hccap4 hmH hal_dig (by decide))
        (dp_of_memEqOutside hdp4 hmH hal_dig (by decide))
        (hsel4.of_memEqOutside hmH (by unfold SEL_LO; decide))
        (hinp4.of_memEqOutside hmH (by decide)))).conseq (by omega) ?_
  rintro t idealOut cost ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hh, hcy2⟩, _, rfl⟩ _
  refine ⟨hh, ?_⟩
  simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES] at hcy2 ⊢
  omega

/-! ============================================================================
    SECTION 9: Tables, `cinit`, `unpack_sig` (words `0..3`) and the master `SimRun`
    ============================================================================ -/

/-- Proved worst-case `verify` cycle count (accept path; every reject path is cheaper):
    `204 + 1 + (11,103 + 63,042) + 1 + 38,591 + 1` (`init_tables`, `call cinit`, `cinit` with `bgs_build_dp`,
    `call unpack_sig`, `unpack_sig`, `bnez`) `+ 159` (`R`, `H_msg` block and compression) `+ 21 + 272` (`vgate`,
    `check_hmsg`, `beqz`, `extract_ranks`) `+ 114,285 + 1 + 327,210 + 10` (BGS FTS, `li gp, 0`, HT loop, PK check)
    `+ 2` (the entry `jal` and the halting `ecall`). -/
def VERIFY_CYCLES_MAX : Nat := 554903

/-- Proved worst-case `verify` step count (including the entry `jal` and the halting `ecall`). -/
def VERIFY_STEPS_MAX : Nat := 200549

theorem verify_cycles_max_le : VERIFY_CYCLES_MAX ≤ C_LIMIT := by decide

/-- `BgsDpTableAt` depends only on `[0x1400, 0x1600)`. -/
private theorem bgsDp_frame {u v : MachineState} (hu : BgsDpTableAt u)
    (h : ∀ a : Word, 0x1400 ≤ a.toNat → a.toNat < 0x1600 → v.getMem a = u.getMem a) : BgsDpTableAt v :=
  dp_of_memEqOutside (ranges := [(0, 0x1400), (0x1600, 2 ^ 64)]) hu
    (fun a ha => h a (by have := ha (0, 0x1400) (by simp); dsimp only at this; omega)
      (by have := ha (0x1600, 2 ^ 64) (by simp); dsimp only at this; have := a.isLt; omega))
    (by decide) (by decide)

/-- `HtParamsTableAt` (the leader's twelve fields, true after `init_tables`) only reads memory. -/
private theorem htParamsTable_of_memEq {s t : MachineState} (h : HtParamsTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : HtParamsTableAt t := by
  intro l hl
  simpa only [hm] using h l hl

/-- Master `SimRun` from an abstract state `s₀` at the entry of `init_tables` with `ra = _start + 4`
    (keeps `initialState` out of the kernel) and the `2,874 B` wire `sig` in the signature buffer. -/
private theorem verify_simRun_aux (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (s₀ : MachineState)
    (hpc₀ : s₀.pc = AutoLayout.VR_PC_init_tables)
    (hra₀ : s₀.getReg .x1 = TP 1)
    (hsp₀ : s₀.getReg .x2 = SP_INIT)
    (hsel₀ : SelTableAt s₀)
    (hsig₀ : SigBitsAt s₀ sig)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64)
    (hz₀ : ∀ a : Word, 0x40000 ≤ a.toNat → a.toNat < 0x60000 → s₀.getMem a = 0#64) :
    SimRun verifyImage s₀ (verifyIdeal (msg, pk, sig))
      (VERIFY_STEPS_MAX - 2)
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles + 2 ≤ VERIFY_CYCLES_MAX) := by
  -- (a) init_tables (204 steps, 204 cycles)
  obtain ⟨s1, hst1, hpc1, hccap1, hpar1, hregs1, hmem1⟩ :=
    initTables_spec codeAt_initTables_verify s₀ hpc₀
  have hpc1' : s1.pc = TP 1 := by rw [hpc1, hra₀]; decide
  -- (b) jal cinit + cinit (`bgs_build_dp`, the rank fields, both WOTS DP tables)
  have hstJ2 := vrCallCinit s1 hpc1'
  set sB := (s1.setReg .x1 (TP 2)).setPC AutoLayout.VR_PC_cinit with hsB
  have hmB : ∀ a, sB.getMem a = s1.getMem a := memEq_jal s1 _ _
  have hccapB : CCapTableAt sB := ccap_of_memEq hccap1 hmB
  have hparB : HtParamsTableAt sB := htParamsTable_of_memEq hpar1 hmB
  have hspB : sB.getReg .x2 = SP_INIT :=
    (jal_getReg s1 _ _ .x2 (by decide)).trans ((hregs1 .x2 (by unfold initTablesClob; decide)).trans hsp₀)
  have hinit_lo : ∀ rng ∈ initTablesMem, rng.2 ≤ 0x40000 := by unfold initTablesMem; decide
  have hzB : ∀ a : Word, 0x40000 ≤ a.toNat → a.toNat < 0x60000 → sB.getMem a = 0#64 := fun a h1 h2 => by
    rw [hmB, hmem1 a (fun rng hrng => by have := hinit_lo rng hrng; omega), hz₀ a h1 h2]
  have hzg : ∀ g, g < 2 → UnrankWots.WotsDpZeroed g sB := by
    intro g hg a h1 h2 _
    apply hzB a
    · rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> simp [UnrankWots.wotsGrpDpBase] at h1 <;> omega
    · rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> simp [UnrankWots.wotsGrpEnd] at h2 <;> omega
  obtain ⟨kCi, cCi, s2, hkCi, hcCi, hst2, hpc2, hdp2, hccap2, hcarry2, hwd0, hwd1, hregs2, hmem2⟩ :=
    TablesAndCtrs.cinit_spec_verify BgsDpTableAt 11103 11103
      (fun s1 h1 h2 => bgsBuildDp_spec codeAt_bgsBuildDp_verify s1 h1 h2) (fun u v hu h => bgsDp_frame hu h)
      sB rfl hccapB hparB (by rw [hspB]; unfold TablesAndCtrs.SpCinitOk SP_INIT; decide)
      (hzg 0 (by norm_num)) (hzg 1 (by norm_num))
  rw [hspB] at hmem2
  have hraB : sB.getReg .x1 = TP 2 := jal_ra s1 _ _
  have hpc2' : s2.pc = TP 2 := by rw [hpc2, hraB]; decide
  -- (c) jal unpack_sig + unpack_sig (`US_STEPS` / `US_CYCLES`)
  have hstJ3 := vrCallUs s2 hpc2'
  set sC := (s2.setReg .x1 (TP 3)).setPC AutoLayout.VR_PC_unpack_sig with hsC
  have hmC : ∀ a, sC.getMem a = s2.getMem a := memEq_jal s2 _ _
  have hm0A : ∀ a, s₀.getMem a = s₀.getMem a := fun _ => rfl
  have hci_lo : ∀ rng ∈ TablesAndCtrs.cinitMem SP_INIT, 0x1000 ≤ rng.1 := by
    unfold TablesAndCtrs.cinitMem SP_INIT; decide
  have hinpC : InputsIntact s₀ sC := by
    have h1 : InputsIntact s₀ s1 :=
      ((InputsIntact.refl s₀).of_memEq hm0A).of_memEqOutside hmem1 (by unfold initTablesMem; decide)
    have h2 : InputsIntact s₀ s2 := (h1.of_memEq hmB).of_memEqOutside hmem2 hci_lo
    exact h2.of_memEq hmC
  have hspC : sC.getReg .x2 = SP_INIT :=
    (jal_getReg s2 _ _ .x2 (by decide)).trans
      ((hregs2 .x2 (by unfold TablesAndCtrs.cinitClob; decide)).trans hspB)
  have hccapC : CCapTableAt sC := ccap_of_memEq hccap2 hmC
  have hdpC : BgsDpTableAt sC := dp_of_memEq hdp2 hmC
  have hcarryC : HtParamsCarryAt sC := hcarry2.of_frame (fun a _ _ => hmC a)
  have hwd0C : UnrankWots.WotsDpTableAt 0 sC := hwd0.of_getMem_eq (fun a _ _ => hmC a)
  have hwd1C : UnrankWots.WotsDpTableAt 1 sC := hwd1.of_getMem_eq (fun a _ _ => hmC a)
  have hselC : SelTableAt sC := by
    have h1 := (hsel₀.of_getMem_eq (fun a _ => hm0A a)).of_memEqOutside hmem1
      (by unfold initTablesMem SEL_LO; decide)
    have h2 := (h1.of_getMem_eq (fun a _ => hmB a)).of_memEqOutside hmem2
      (by unfold TablesAndCtrs.cinitMem SP_INIT SEL_LO; decide)
    exact h2.of_getMem_eq (fun a _ => hmC a)
  have hsigC : SigBitsAt sC sig := fun i hi => by
    rw [hinpC (sigDw (i / 64)) (by
      unfold sigDw
      rw [bv_ofNat_toNat_small (by unfold S_BYTES at hi; omega)]; unfold S_BYTES at hi; omega)]
    exact hsig₀ i hi
  have hctrR : CtrRadixAt sC := fun l hl => by
    have h := hcarryC.1 l hl
    dsimp only at h
    exact h.2.2.2.2.1
  obtain ⟨s3, k3, c3, hst3, hk3, hc3, hpc3, hregs3, hmem3, hnone3, hsome3⟩ :=
    unpackSig_spec sC (jal_pc s2 _ _) sig hsigC hctrR (by rw [hspC]; exact spOK_init)
  rw [hspC] at hmem3
  have hraC : sC.getReg .x1 = TP 3 := jal_ra s2 _ _
  have hpc3' : s3.pc = TP 3 := by rw [hpc3, hraC]; decide
  have hsp3 : s3.getReg .x2 = SP_INIT := by rw [hregs3 .x2 (by unfold unpackSigClob; decide), hspC]
  have hus_lo : ∀ rng ∈ usMem SP_INIT, 0x1000 ≤ rng.1 := by unfold usMem usRegions SP_INIT; decide
  have hinp3 : InputsIntact s₀ s3 := hinpC.of_memEqOutside hmem3 hus_lo
  have hal_us : ∀ rng ∈ usMem SP_INIT, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
    unfold usMem usRegions SP_INIT; decide
  have hccap3 : CCapTableAt s3 :=
    ccap_of_memEqOutside hccapC hmem3 hal_us (by unfold usMem usRegions SP_INIT; decide)
  have hdp3 : BgsDpTableAt s3 :=
    dp_of_memEqOutside hdpC hmem3 hal_us (by unfold usMem usRegions SP_INIT; decide)
  have hcarry3 : HtParamsCarryAt s3 :=
    hcarryC.of_memEqOutside hmem3 (by unfold usMem usRegions SP_INIT; decide)
  have hv3 : VdecInv s3 := VdecInv.of_memEqOutside ⟨hcarryC.2, hwd0C, hwd1C⟩ hmem3
    (by unfold usMem usRegions SP_INIT; decide)
  have hsel3 : SelTableAt s3 := hselC.of_memEqOutside hmem3 (by unfold usMem usRegions SP_INIT SEL_LO; decide)
  -- (c') bnez a0, ver_fail (word 3)
  have hsubPad : CodeAt verifyImage (TP 3) vrBlkPadChk :=
    CodeAt.sub codeAt_verifyTop 3 1 (by rw [verifyTopCode_len]; decide)
  have hstPad : Steps verifyImage s3 1 1 _ := symRun_reloc vrSymPadChk vrIndepPadChk hsubPad s3 hpc3' trivial
  set s3b := vrSymPadChk.res.st.toState s3 (vrSymPadChk.res.pc.eval s3 + (TP 3 - 0x1000#64)) with hs3b
  have hregs3b : RegsPreserved [] s3 s3b := SymState.regsPreserved vrPresPadChk s3 _
  have hmem3b : ∀ a, s3b.getMem a = s3.getMem a := SymState.memEq_of_nil vrMemNilPadChk s3 _
  have hPre3 : Steps verifyImage s₀ (204 + 1 + kCi + 1 + k3 + 1) (204 + 1 + cCi + 1 + c3 + 1) s3b :=
    Steps.of_eq (((((hst1.trans hstJ2).trans hst2).trans hstJ3).trans hst3).trans hstPad)
      (by omega) (by omega)
  have hCI : TablesAndCtrs.CINIT_STEPS = 57734 ∧ TablesAndCtrs.CINIT_CYCLES = 63042 := by decide
  obtain ⟨hCIs, hCIc⟩ := hCI
  unfold verifyIdeal
  dsimp only
  cases hdec : decodeSig sig with
  | none =>
    rw [decodeSigW_eq_none hdec]
    dsimp only
    have ha0 : s3.getReg .x10 = 1#64 := hnone3 hdec
    have hpc3b : s3b.pc = AutoLayout.VR_PC_ver_fail := by
      simp only [hs3b, SymState.toState_pc, vrSymPadChk.res, E.eval, CmpOp.eval, ha0]
      decide
    refine (SimRun.steps_then hPre3 (verFail_simRun s3b hpc3b)).conseq
      (by unfold US_STEPS at hk3; unfold VERIFY_STEPS_MAX; omega) ?_
    rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
    refine ⟨hh, ?_⟩
    simp only [ExecCost.add, VERIFY_CYCLES_MAX]; unfold US_CYCLES at hc3; omega
  | some p =>
    have hW : decodeSigW sig = some (wireOf p) := by simp only [decodeSigW, hdec]
    rw [hW]
    dsimp only
    obtain ⟨hk3e, hc3e, ha0, hnarr3, hsq3, hctr3⟩ := hsome3 p hdec
    obtain ⟨hrawR, hsqR⟩ := decodeSigW_range hW
    have hraw : (wireOf p).raw < 2 ^ 42 := by unfold Carry1.TOP_RAW_R Carry1.TOP_RAW_BITS at hrawR; exact hrawR
    have hsq : (wireOf p).sq < 64 := by unfold Carry1.TOP_SQ_RADIX at hsqR; exact hsqR
    have hpc3b : s3b.pc = TP 4 := by
      simp only [hs3b, SymState.toState_pc, vrSymPadChk.res, E.eval, CmpOp.eval, ha0]
      decide
    have hpar3 : HtLayerParamsAt s3 := fun l hl => by
      have h := hcarry3.1 l hl
      dsimp only at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    have hq3 : s3.getByte 0x49b2#64 = BitVec.ofNat 8 (wireOf p).sq := by
      have hsq3' : (s3.getByte (hidigA 178)).toNat = (wireOf p).sq := hsq3
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, show (0x49b2#64 : Word) = hidigA 178 from rfl, hsq3']
      omega
    have hinv3b : PostInv p (BitVec.ofNat 129 ((wireOf p).raw * 2 ^ 16)) (wireOf p).sq s3b :=
      PostInv.of_memEq ⟨hnarr3, hpar3, fun l => by rw [← ctrW_eq]; exact hctr3 l, hq3, hv3⟩ hmem3b
    refine (SimRun.steps_then hPre3
      (verify_phase1 s₀ msg pk hpk₀ hmsg₀ p (ctrsHt_lt hdec) (wireOf p).raw (wireOf p).sq hraw hsq s3b hpc3b
        (by rw [hregs3b .x2 (by decide), hsp3]) hinv3b
        (ccap_of_memEq hccap3 hmem3b) (dp_of_memEq hdp3 hmem3b)
        (hsel3.of_getMem_eq (fun a _ => hmem3b a)) (hinp3.of_memEq hmem3b))).conseq
      (by unfold US_STEPS at hk3; unfold VERIFY_STEPS_MAX TAIL_STEPS; omega) ?_
    rintro t res c ⟨c', ⟨hh, hcy⟩, _, rfl⟩ _
    refine ⟨hh, ?_⟩
    simp only [ExecCost.add, VERIFY_CYCLES_MAX]; unfold US_CYCLES at hc3; unfold TAIL_CYCLES at hcy; omega

/-! ============================================================================
    SECTION 10: Entry Adapter, `verify_execSim` & Certificate Theorems
    ============================================================================ -/

/-- **Entry step**: from the contract's initial state on a `2,874 B` signature `w`, word `0` (`jal init_tables`)
    enters `init_tables` in `1` step with `ra = _start + 4`, `SigBitsAt` (`PublicWire.widen w = w`), everything
    else as loaded, and the WOTS DP regions zero. -/
private theorem entry_spec (msg : Message) (pk : PublicKey) (w : Bytes PUB_BYTES) :
    ∃ sA : MachineState,
      Steps verifyImage (initialState submission .verify (msg, pk, w)) 1 1 sA ∧
      sA.pc = AutoLayout.VR_PC_init_tables ∧ sA.getReg .x1 = TP 1 ∧ sA.getReg .x2 = SP_INIT ∧
      SelTableAt sA ∧ SigBitsAt sA (PublicWire.widen w) ∧
      (∀ k < 2, sA.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64) ∧
      (∀ k < 4, sA.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64) ∧
      (∀ a : Word, 0x40000 ≤ a.toNat → a.toNat < 0x60000 → sA.getMem a = 0#64) := by
  set s₀ := initialState submission .verify (msg, pk, w)
  have hst := vrCallInit s₀ (initialState_verify_pc msg pk w)
  set sA := (s₀.setReg .x1 (TP 1)).setPC AutoLayout.VR_PC_init_tables
  refine ⟨sA, hst, rfl, jal_ra s₀ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [jal_getReg s₀ _ _ .x2 (by decide)]; exact initialState_verify_sp msg pk w
  · exact (initialState_verify_sel msg pk w).of_getMem_eq (fun a _ => memEq_jal s₀ _ _ a)
  · intro i hi
    have hi' : i < 8 * S_BYTES := hi
    have hk : i / 64 ≤ 359 := by unfold S_BYTES at hi'; omega
    have hb : i % 64 < 64 := Nat.mod_lt _ (by decide)
    rw [PublicWire.widen_getLsbD, memEq_jal s₀ _ _,
      initialState_verify_sigBit msg pk w (i / 64) (i % 64) hk hb,
      show 64 * (i / 64) + i % 64 = i by omega]
  · intro k hk
    rw [memEq_jal s₀ _ _]
    exact initialState_verify_pk msg pk w k hk
  · intro k hk
    rw [memEq_jal s₀ _ _]
    exact initialState_verify_msg msg pk w k hk
  · intro a h1 h2
    rw [memEq_jal s₀ _ _]
    exact initialState_verify_zeroGrp msg pk w a h1 h2

/-- Entry adapter from `initialState submission .verify`: `jal init_tables`, then the abstract-state master
    simulation. -/
private theorem verify_simRun (msg : Message) (pk : PublicKey) (w : Bytes PUB_BYTES) :
    SimRun verifyImage (initialState submission .verify (msg, pk, w))
      (verifyIdeal (msg, pk, PublicWire.widen w)) (VERIFY_STEPS_MAX - 1)
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles + 1 ≤ VERIFY_CYCLES_MAX) := by
  obtain ⟨sA, hst, hpcA, hraA, hspA, hselA, hsigA, hpkA, hmsgA, hzA⟩ := entry_spec msg pk w
  refine (SimRun.steps_then hst
    (verify_simRun_aux msg pk (PublicWire.widen w) sA hpcA hraA hspA hselA hsigA hpkA hmsgA hzA)).conseq
    (by unfold VERIFY_STEPS_MAX; omega) ?_
  rintro t o c ⟨c', ⟨hh, hcy⟩, _, rfl⟩ _
  exact ⟨hh, by simp only [ExecCost.add]; omega⟩

/-- Lockstep simulation with the proved worst-case cycle count `VERIFY_CYCLES_MAX = 554,903`. -/
theorem verify_execSim_tight (input : Input submission.sizes .verify) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ VERIFY_CYCLES_MAX)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input))
      (PublicScheme.publicProgram .verify input) := by
  rcases input with ⟨msg, pk, w⟩
  refine (verify_simRun msg pk w).halt (by unfold VERIFY_STEPS_MAX; decide : VERIFY_STEPS_MAX - 1 + 1 ≤ CYCLE_LIMIT) ?_
  intro t idealOut c ⟨⟨hf, hx5, hout⟩, hcy⟩ _
  refine ⟨hf, hx5, ?_, rfl, hcy⟩
  by_cases h0 : t.getReg .x10 = 0#64
  · simpa [h0] using hout
  · simpa [h0] using hout

/-- Master exact lockstep simulation theorem for `verifyImage` under `CYCLE_LIMIT` fuel. -/
theorem verify_execSim (input : Input submission.sizes .verify) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ C_LIMIT)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input))
      (PublicScheme.publicProgram .verify input) :=
  (verify_execSim_tight input).conseq fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, le_trans h3 verify_cycles_max_le⟩

/-! ### Exported `Certificate` Verification Requirements

Field lemmas for `Submission.run` are stated for an abstract `sub`, so no defeq check ever
unfolds the concrete RISC-V execution of `submission`. -/

private theorem run_verify_eval_fields (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    let e := evalWithAnswerFn h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input))
    (evalWithAnswerFn h (sub.run .verify input)).output = (if e.exit = .success then some () else none) ∧
    (evalWithAnswerFn h (sub.run .verify input)).compressions = e.compressions ∧
    (evalWithAnswerFn h (sub.run .verify input)).cycles = e.cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact ⟨rfl, rfl, rfl⟩

private theorem calls_run_verify (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    calls h (sub.run .verify input) =
      hashCalls h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input)) := by
  unfold Submission.run
  rw [Security.FiniteTable.calls_bind]
  simp only [Security.FiniteTable.calls_pure, Nat.add_zero]
  rfl

private theorem image_verify : submission.image .verify = verifyImage := rfl

theorem verify_output (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).output =
      evalWithAnswerFn h (PublicScheme.publicProgram .verify input) := by
  rw [(run_verify_eval_fields h submission input).1, image_verify]
  exact ((verify_execSim input).eval h).1

theorem verify_compressions (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).compressions =
      compBlocks h (PublicScheme.publicProgram .verify input) := by
  rw [(run_verify_eval_fields h submission input).2.1, image_verify]
  exact ((verify_execSim input).eval h).2.1

theorem verify_calls (h : Hash) (input : Input submission.sizes .verify) :
    calls h (PublicScheme.publicProgram .verify input) ≤ calls h (submission.run .verify input) := by
  rw [calls_run_verify, image_verify]
  exact le_of_eq ((verify_execSim input).hashCalls_eq h).symm

/-- Sharper than the certificate needs: `≤ 483,500` cycles (`83.85 %` of `C_LIMIT`). -/
theorem verify_cycles_tight : submission.VerificationCycles VERIFY_CYCLES_MAX := by
  intro h input
  rw [(run_verify_eval_fields h submission input).2.2, image_verify]
  exact ((verify_execSim_tight input).eval h).2.2

/-- The certificate's cycle requirement at `C_LIMIT = 574,800` (`= 2,874 · 200`). -/
theorem verify_cycles : submission.VerificationCycles C_LIMIT :=
  fun h input => le_trans (verify_cycles_tight h input) verify_cycles_max_le

theorem verify_compressionLimit : submission.VerificationCompressionLimit := by
  intro h input
  rw [verify_compressions h input]
  rcases input with ⟨msg, pk, w⟩
  have hle : compBlocks h (verifyIdeal (msg, pk, PublicWire.widen w)) ≤ VERIFY_MAX_BLOCKS :=
    compBlocks_verifyIdeal_le h _
  exact le_trans (Nat.mul_le_mul_left VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR hle)
    verify_blocks_le

theorem verify_termination (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt (verify_cycles h input) (by unfold C_LIMIT; decide)

end ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
