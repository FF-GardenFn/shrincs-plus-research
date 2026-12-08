import ShrincsGolfCandidate.Tail7.Machine.SearchLemmas

/-!
# Tail7 `match_search`: the straight-line blocks (package M-search)

Kernel-checked symbolic execution (`shrincs_block`) of the eight straight-line pieces of `matchSearchCode`,
relocated to any `base` with `CodeAt image base matchSearchCode` (`symRun_reloc`; no piece contains an
AUIPC, JAL or JALR, the two `ret`s and the three ECALLs are stepped separately):

| piece | words | content |
|---|---|---|
| `msBlkSetup` | `0..41` | cache reads, the three frames, the loop constants |
| `msBlkA` | `42..43` | `B1.w1 = c`, `a0 = B1` (ECALL at `44`) |
| `msBlkB` | `45..55` | `p = merkleNodeOf a` into `B2.w4/5`, `a0 = B2` (ECALL at `56`) |
| `msBlkC` | `57..67` | `q = merkleNodeOf b` into `B3.w4/5`, `a0 = B3` (ECALL at `68`) |
| `msBlkD` | `69..73` | the `f7` test and `beq` |
| `msBlkE` | `74..75` | `c + 1` and `bltu` |
| `msBlkX` | `76` | `a0 = 1` (`ret` at `77`) |
| `msBlkF` | `78..92` | the six cache writes, `a0 = 0` (`ret` at `93`) |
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

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! ### Relocation arithmetic and memory-frame helpers -/

theorem msReloc (base X : Word) (k k' : Nat)
    (h : X + BitVec.ofNat 64 (4 * k) - 0x1000#64 = BitVec.ofNat 64 (4 * k')) :
    X + (base + BitVec.ofNat 64 (4 * k) - 0x1000#64) = base + BitVec.ofNat 64 (4 * k') := by
  rw [← h]
  apply BitVec.eq_of_toNat_eq
  have hX := X.isLt
  have hb := base.isLt
  have hk := (BitVec.ofNat 64 (4 * k)).isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  generalize (BitVec.ofNat 64 (4 * k)).toNat = K at *
  generalize X.toNat = x at *
  generalize base.toNat = b at *
  have h4 : (0x1000#64 : Word).toNat = 4096 := rfl
  rw [h4]
  omega

/-- A symbolic memory whose keys are all constant addresses inside `[lo, hi)` changes nothing outside. -/
theorem ms_memEqOutside_of_constKeys {st : SymState} {lo hi : Nat}
    (hkeys : ∀ kv ∈ st.mem, kv.1.base.isNone = true ∧ lo ≤ kv.1.off.toNat ∧ kv.1.off.toNat < hi)
    (s : MachineState) (pc : Word) : MemEqOutside [(lo, hi)] s (st.toState s pc) := by
  apply SymState.memEqOutside s pc
  intro kv hkv a ha heq
  obtain ⟨hb, h1, h2⟩ := hkeys kv hkv
  have h0 := ha (lo, hi) (by simp)
  rw [Option.isNone_iff_eq_none] at hb
  simp only [Addr.eval, hb] at heq
  rw [heq] at h0
  simp only at h0
  omega

/-! ### The pieces -/

def msBlkSetup : List (BitVec 32) := (matchSearchCode.drop 0).take 42
def msBlkA : List (BitVec 32) := (matchSearchCode.drop 42).take 2
def msBlkB : List (BitVec 32) := (matchSearchCode.drop 45).take 11
def msBlkC : List (BitVec 32) := (matchSearchCode.drop 57).take 11
def msBlkD : List (BitVec 32) := (matchSearchCode.drop 69).take 5
def msBlkE : List (BitVec 32) := (matchSearchCode.drop 74).take 2
def msBlkX : List (BitVec 32) := (matchSearchCode.drop 76).take 1
def msBlkF : List (BitVec 32) := (matchSearchCode.drop 78).take 15

shrincs_block msSymSetup := symRun {} msBlkSetup 0x1000#64 50
shrincs_block msSymA := symRun {} msBlkA 0x1000#64 6
shrincs_block msSymB := symRun {} msBlkB 0x1000#64 14
shrincs_block msSymC := symRun {} msBlkC 0x1000#64 14
shrincs_block msSymD := symRun {} msBlkD 0x1000#64 8
shrincs_block msSymE := symRun {} msBlkE 0x1000#64 6
shrincs_block msSymX := symRun {} msBlkX 0x1000#64 4
shrincs_block msSymF := symRun {} msBlkF 0x1000#64 18

theorem msIndepSetup : allPcIndep msBlkSetup = true := rfl
theorem msIndepA : allPcIndep msBlkA = true := rfl
theorem msIndepB : allPcIndep msBlkB = true := rfl
theorem msIndepC : allPcIndep msBlkC = true := rfl
theorem msIndepD : allPcIndep msBlkD = true := rfl
theorem msIndepE : allPcIndep msBlkE = true := rfl
theorem msIndepX : allPcIndep msBlkX = true := rfl
theorem msIndepF : allPcIndep msBlkF = true := rfl

theorem msPresSetup : regFilePreserved matchSearchClob msSymSetup.res.st.regs = true := rfl
theorem msPresA : regFilePreserved [.x10] msSymA.res.st.regs = true := rfl
theorem msPresB : regFilePreserved [.x6, .x7, .x10, .x30] msSymB.res.st.regs = true := rfl
theorem msPresC : regFilePreserved [.x10, .x28, .x29, .x30] msSymC.res.st.regs = true := rfl
theorem msPresD : regFilePreserved [.x30, .x31] msSymD.res.st.regs = true := rfl
theorem msPresE : regFilePreserved [.x13] msSymE.res.st.regs = true := rfl
theorem msPresX : regFilePreserved [.x10] msSymX.res.st.regs = true := rfl
theorem msPresF : regFilePreserved [.x10, .x30, .x31] msSymF.res.st.regs = true := rfl

theorem msMemNilD : msSymD.res.st.mem = [] := rfl
theorem msMemNilE : msSymE.res.st.mem = [] := rfl
theorem msMemNilX : msSymX.res.st.mem = [] := rfl

theorem msKeysSetup : ∀ kv ∈ msSymSetup.res.st.mem,
    kv.1.base.isNone = true ∧ 0x1000 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 0x10c0 := by decide

theorem msOblSetup (s : MachineState) : msSymSetup.res.obligs s := by
  simp [Result.obligs, msSymSetup.res, Oblig.all]

theorem msStepsSetup : msSymSetup.res.steps = 42 ∧ msSymSetup.res.cycles = 42 := by decide
theorem msStepsA : msSymA.res.steps = 2 ∧ msSymA.res.cycles = 2 := by decide
theorem msStepsB : msSymB.res.steps = 11 ∧ msSymB.res.cycles = 14 := by decide
theorem msStepsC : msSymC.res.steps = 11 ∧ msSymC.res.cycles = 14 := by decide
theorem msStepsD : msSymD.res.steps = 5 ∧ msSymD.res.cycles = 5 := by decide
theorem msStepsE : msSymE.res.steps = 2 ∧ msSymE.res.cycles = 2 := by decide
theorem msStepsX : msSymX.res.steps = 1 ∧ msSymX.res.cycles = 1 := by decide
theorem msStepsF : msSymF.res.steps = 15 ∧ msSymF.res.cycles = 18 := by decide

/-! ### Fetch facts for the ECALLs and the `ret`s -/

theorem msWord44 : matchSearchCode[44]? = some 0x00000073#32 := rfl
theorem msWord56 : matchSearchCode[56]? = some 0x00000073#32 := rfl
theorem msWord68 : matchSearchCode[68]? = some 0x00000073#32 := rfl
theorem msWord77 : matchSearchCode[77]? = some 0x00008067#32 := rfl
theorem msWord93 : matchSearchCode[93]? = some 0x00008067#32 := rfl

/-! ### Block specifications -/

section Blocks

variable {image : Image} {base : Word} (hcode : CodeAt image base matchSearchCode)
include hcode

set_option maxHeartbeats 4000000 in
/-- Words `0..41`: read the five cache dwords, build the three frames, set the loop constants. -/
theorem msSetup_spec (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState, Steps image s 42 42 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 42) ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1200#64 ∧
      t.getReg .x13 = 0#64 ∧ t.getReg .x14 = 28672#64 ∧ t.getReg .x15 = 130#64 ∧
      t.getReg .x16 = s.getMem 0x80048#64 ∧ t.getReg .x17 = 0x1000#64 ∧
      t.getMem 0x1000#64 = 0x50073200#64 ∧
      t.getMem 0x1010#64 = s.getMem 0x803c0#64 ∧ t.getMem 0x1018#64 = s.getMem 0x803c8#64 ∧
      t.getMem 0x1020#64 = s.getMem 0x803e0#64 ∧ t.getMem 0x1028#64 = s.getMem 0x803e8#64 ∧
      t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
      t.getMem 0x1040#64 = 0x60033200#64 ∧ t.getMem 0x1048#64 = 0#64 ∧
      t.getMem 0x1050#64 = s.getMem 0x801c0#64 ∧ t.getMem 0x1058#64 = s.getMem 0x801c8#64 ∧
      t.getMem 0x1070#64 = 0#64 ∧ t.getMem 0x1078#64 = 0#64 ∧
      t.getMem 0x1080#64 = 0x70013200#64 ∧ t.getMem 0x1088#64 = 0#64 ∧
      t.getMem 0x1090#64 = s.getMem 0x800c0#64 ∧ t.getMem 0x1098#64 = s.getMem 0x800c8#64 ∧
      t.getMem 0x10b0#64 = 0#64 ∧ t.getMem 0x10b8#64 = 0#64 ∧
      RegsPreserved matchSearchClob s t ∧
      MemEqOutside [(0x1000, 0x10c0)] s t := by
  have hsub : CodeAt image base msBlkSetup := by
    have h := CodeAt.sub hcode 0 42 (by decide)
    simpa [msBlkSetup] using h
  have hst := symRun_reloc msSymSetup msIndepSetup hsub s hpc (msOblSetup s)
  refine ⟨_, Steps.of_eq hst msStepsSetup.1 msStepsSetup.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved msPresSetup s _, ms_memEqOutside_of_constKeys msKeysSetup s _⟩
  · simp only [SymState.toState_pc, msSymSetup.res, E.eval]
    have h0 : base = base + BitVec.ofNat 64 (4 * 0) := by simp
    conv_lhs => rw [h0]
    exact msReloc base _ 0 42 (by decide)
  all_goals simp [msSymSetup.res, RegFile.get, E.eval, BinOp.eval, memEval, Addr.eval]

/-- Words `42..43`: `B1.w1 = a3`, `a0 = a7`. -/
theorem msBlkA_spec (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * 42))
    (h17 : u.getReg .x17 = 0x1000#64) :
    ∃ t : MachineState, Steps image u 2 2 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 44) ∧
      t.getReg .x10 = 0x1000#64 ∧ t.getMem 0x1008#64 = u.getReg .x13 ∧
      (∀ a : Word, a ≠ 0x1008#64 → t.getMem a = u.getMem a) ∧
      RegsPreserved [.x10] u t := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) msBlkA := CodeAt.sub hcode 42 2 (by decide)
  have hobl : msSymA.res.obligs u := by
    simp [Result.obligs, msSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h17] <;> decide
  have hst := symRun_reloc msSymA msIndepA hsub u hpc hobl
  refine ⟨_, Steps.of_eq hst msStepsA.1 msStepsA.2, ?_, ?_, ?_, ?_, SymState.regsPreserved msPresA u _⟩
  · simp only [SymState.toState_pc, msSymA.res, E.eval]
    exact msReloc base _ 42 44 (by decide)
  · simp [msSymA.res, RegFile.get, E.eval, BinOp.eval, h17]
  · simp [msSymA.res, memEval, Addr.eval, E.eval, BinOp.eval, h17]
  · intro a ha
    simp [msSymA.res, memEval, Addr.eval, E.eval, BinOp.eval, h17, ha]

/-- Words `45..55`: `t1, t2 = lo0, lo1` of `merkleNodeOf HOUT` (register form), stored at `B2.w4/5`,
    `a0 = B2`. -/
theorem msBlkB_spec (v : MachineState) (hpc : v.pc = base + BitVec.ofNat 64 (4 * 45))
    (h12 : v.getReg .x12 = 0x1200#64) (h15 : v.getReg .x15 = 130#64) (h17 : v.getReg .x17 = 0x1000#64) :
    ∃ t : MachineState, Steps image v 11 14 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 56) ∧
      t.getReg .x6 = v.getMem 0x1200#64 ∧
      t.getReg .x7 = ((v.getMem 0x1208#64 <<< 8) >>> 8) |||
        (rv64_remu (v.getMem 0x1210#64) 130#64 <<< 56) ∧
      t.getReg .x10 = 0x1040#64 ∧
      t.getMem 0x1060#64 = v.getMem 0x1200#64 ∧
      t.getMem 0x1068#64 = ((v.getMem 0x1208#64 <<< 8) >>> 8) |||
        (rv64_remu (v.getMem 0x1210#64) 130#64 <<< 56) ∧
      (∀ a : Word, a ≠ 0x1060#64 → a ≠ 0x1068#64 → t.getMem a = v.getMem a) ∧
      RegsPreserved [.x6, .x7, .x10, .x30] v t := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) msBlkB := CodeAt.sub hcode 45 11 (by decide)
  have hobl : msSymB.res.obligs v := by
    simp [Result.obligs, msSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12, h17] <;> decide
  have hst := symRun_reloc msSymB msIndepB hsub v hpc hobl
  refine ⟨_, Steps.of_eq hst msStepsB.1 msStepsB.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved msPresB v _⟩
  · simp only [SymState.toState_pc, msSymB.res, E.eval]
    exact msReloc base _ 45 56 (by decide)
  · simp [msSymB.res, RegFile.get, E.eval, BinOp.eval, h12]
  · simp [msSymB.res, RegFile.get, E.eval, BinOp.eval, h12, h15]
  · simp [msSymB.res, RegFile.get, E.eval, BinOp.eval, h17]
  · simp [msSymB.res, memEval, Addr.eval, E.eval, BinOp.eval, h12, h17]
  · simp [msSymB.res, memEval, Addr.eval, E.eval, BinOp.eval, h12, h15, h17]
  · intro a ha1 ha2
    simp [msSymB.res, memEval, Addr.eval, E.eval, BinOp.eval, h17, ha1, ha2]

/-- Words `57..67`: `t3, t4 = lo0, lo1` of `merkleNodeOf HOUT`, stored at `B3.w4/5`, `a0 = B3`. -/
theorem msBlkC_spec (v : MachineState) (hpc : v.pc = base + BitVec.ofNat 64 (4 * 57))
    (h12 : v.getReg .x12 = 0x1200#64) (h15 : v.getReg .x15 = 130#64) (h17 : v.getReg .x17 = 0x1000#64) :
    ∃ t : MachineState, Steps image v 11 14 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 68) ∧
      t.getReg .x28 = v.getMem 0x1200#64 ∧
      t.getReg .x29 = ((v.getMem 0x1208#64 <<< 8) >>> 8) |||
        (rv64_remu (v.getMem 0x1210#64) 130#64 <<< 56) ∧
      t.getReg .x10 = 0x1080#64 ∧
      t.getMem 0x10a0#64 = v.getMem 0x1200#64 ∧
      t.getMem 0x10a8#64 = ((v.getMem 0x1208#64 <<< 8) >>> 8) |||
        (rv64_remu (v.getMem 0x1210#64) 130#64 <<< 56) ∧
      (∀ a : Word, a ≠ 0x10a0#64 → a ≠ 0x10a8#64 → t.getMem a = v.getMem a) ∧
      RegsPreserved [.x10, .x28, .x29, .x30] v t := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 57)) msBlkC := CodeAt.sub hcode 57 11 (by decide)
  have hobl : msSymC.res.obligs v := by
    simp [Result.obligs, msSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12, h17] <;> decide
  have hst := symRun_reloc msSymC msIndepC hsub v hpc hobl
  refine ⟨_, Steps.of_eq hst msStepsC.1 msStepsC.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved msPresC v _⟩
  · simp only [SymState.toState_pc, msSymC.res, E.eval]
    exact msReloc base _ 57 68 (by decide)
  · simp [msSymC.res, RegFile.get, E.eval, BinOp.eval, h12]
  · simp [msSymC.res, RegFile.get, E.eval, BinOp.eval, h12, h15]
  · simp [msSymC.res, RegFile.get, E.eval, BinOp.eval, h17]
  · simp [msSymC.res, memEval, Addr.eval, E.eval, BinOp.eval, h12, h17]
  · simp [msSymC.res, memEval, Addr.eval, E.eval, BinOp.eval, h12, h15, h17]
  · intro a ha1 ha2
    simp [msSymC.res, memEval, Addr.eval, E.eval, BinOp.eval, h17, ha1, ha2]

/-- Words `69..73`: `t5 = y.w1`, the test, `beq` to `78` on a match, else on to `74`. -/
theorem msBlkD_spec (w : MachineState) (hpc : w.pc = base + BitVec.ofNat 64 (4 * 69))
    (h12 : w.getReg .x12 = 0x1200#64) :
    ∃ t : MachineState, Steps image w 5 5 t ∧
      t.pc = (if msTestWord (w.getMem 0x1208#64) (w.getReg .x16) = 0#64 then base + BitVec.ofNat 64 (4 * 78)
        else base + BitVec.ofNat 64 (4 * 74)) ∧
      t.getReg .x30 = w.getMem 0x1208#64 ∧
      (∀ a : Word, t.getMem a = w.getMem a) ∧
      RegsPreserved [.x30, .x31] w t := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 69)) msBlkD := CodeAt.sub hcode 69 5 (by decide)
  have hobl : msSymD.res.obligs w := by
    simp [Result.obligs, msSymD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12] <;> decide
  have hst := symRun_reloc msSymD msIndepD hsub w hpc hobl
  refine ⟨_, Steps.of_eq hst msStepsD.1 msStepsD.2, ?_, ?_, SymState.memEq_of_nil msMemNilD w _,
    SymState.regsPreserved msPresD w _⟩
  · have hE : msSymD.res.pc.eval w =
        if msTestWord (w.getMem 0x1208#64) (w.getReg .x16) = 0#64 then 0x1024#64 else 0x1014#64 := by
      simp [msSymD.res, E.eval, CmpOp.eval, BinOp.eval, msTestWord, h12] <;> rfl
    rw [SymState.toState_pc, hE]
    rcases em (msTestWord (w.getMem 0x1208#64) (w.getReg .x16) = 0#64) with hX | hX
    · rw [if_pos hX, if_pos hX]; exact msReloc base _ 69 78 (by decide)
    · rw [if_neg hX, if_neg hX]; exact msReloc base _ 69 74 (by decide)
  · simp [msSymD.res, RegFile.get, E.eval, BinOp.eval, h12]

/-- Words `74..75`: `c = c + 1`, `bltu` back to `42` while `c < a4`, else on to `76`. -/
theorem msBlkE_spec (w : MachineState) (hpc : w.pc = base + BitVec.ofNat 64 (4 * 74)) :
    ∃ t : MachineState, Steps image w 2 2 t ∧
      t.pc = (if BitVec.ult (w.getReg .x13 + 1#64) (w.getReg .x14) = true then base + BitVec.ofNat 64 (4 * 42)
        else base + BitVec.ofNat 64 (4 * 76)) ∧
      t.getReg .x13 = w.getReg .x13 + 1#64 ∧
      (∀ a : Word, t.getMem a = w.getMem a) ∧
      RegsPreserved [.x13] w t := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 74)) msBlkE := CodeAt.sub hcode 74 2 (by decide)
  have hst := symRun_reloc msSymE msIndepE hsub w hpc trivial
  refine ⟨_, Steps.of_eq hst msStepsE.1 msStepsE.2, ?_, ?_, SymState.memEq_of_nil msMemNilE w _,
    SymState.regsPreserved msPresE w _⟩
  · have hE : msSymE.res.pc.eval w =
        if BitVec.ult (w.getReg .x13 + 1#64) (w.getReg .x14) = true then 0xf80#64 else 0x1008#64 := by
      simp [msSymE.res, E.eval, CmpOp.eval, BinOp.eval] <;> rfl
    rw [SymState.toState_pc, hE]
    rcases em (BitVec.ult (w.getReg .x13 + 1#64) (w.getReg .x14) = true) with hX | hX
    · rw [if_pos hX, if_pos hX]; exact msReloc base _ 74 42 (by decide)
    · rw [if_neg hX, if_neg hX]; exact msReloc base _ 74 76 (by decide)
  · simp [msSymE.res, RegFile.get, E.eval, BinOp.eval]

/-- Word `76`: `a0 = 1`. -/
theorem msBlkX_spec (w : MachineState) (hpc : w.pc = base + BitVec.ofNat 64 (4 * 76)) :
    ∃ t : MachineState, Steps image w 1 1 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 77) ∧
      t.getReg .x10 = 1#64 ∧
      (∀ a : Word, t.getMem a = w.getMem a) ∧
      RegsPreserved [.x10] w t := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 76)) msBlkX := CodeAt.sub hcode 76 1 (by decide)
  have hst := symRun_reloc msSymX msIndepX hsub w hpc trivial
  refine ⟨_, Steps.of_eq hst msStepsX.1 msStepsX.2, ?_, ?_, SymState.memEq_of_nil msMemNilX w _,
    SymState.regsPreserved msPresX w _⟩
  · simp only [SymState.toState_pc, msSymX.res, E.eval]
    exact msReloc base _ 76 77 (by decide)
  · simp [msSymX.res, RegFile.get, E.eval, BinOp.eval]

/-- Words `78..92`: `t5, t6 = lo1, lo0` of `merkleNodeOf HOUT`, the six cache writes, `a0 = 0`. -/
theorem msBlkF_spec (w : MachineState) (hpc : w.pc = base + BitVec.ofNat 64 (4 * 78))
    (h12 : w.getReg .x12 = 0x1200#64) (h15 : w.getReg .x15 = 130#64) :
    ∃ t : MachineState, Steps image w 15 18 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 93) ∧
      t.getReg .x10 = 0#64 ∧
      t.getMem 0x801e0#64 = w.getReg .x6 ∧ t.getMem 0x801e8#64 = w.getReg .x7 ∧
      t.getMem 0x800e0#64 = w.getReg .x28 ∧ t.getMem 0x800e8#64 = w.getReg .x29 ∧
      t.getMem 0x80060#64 = w.getMem 0x1200#64 ∧
      t.getMem 0x80068#64 = ((w.getReg .x30 <<< 8) >>> 8) |||
        (rv64_remu (w.getMem 0x1210#64) 130#64 <<< 56) ∧
      (∀ a : Word, a ≠ 0x801e0#64 → a ≠ 0x801e8#64 → a ≠ 0x800e0#64 → a ≠ 0x800e8#64 →
        a ≠ 0x80060#64 → a ≠ 0x80068#64 → t.getMem a = w.getMem a) ∧
      RegsPreserved [.x10, .x30, .x31] w t := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 78)) msBlkF := CodeAt.sub hcode 78 15 (by decide)
  have hobl : msSymF.res.obligs w := by
    simp [Result.obligs, msSymF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12] <;> decide
  have hst := symRun_reloc msSymF msIndepF hsub w hpc hobl
  refine ⟨_, Steps.of_eq hst msStepsF.1 msStepsF.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved msPresF w _⟩
  · simp only [SymState.toState_pc, msSymF.res, E.eval]
    exact msReloc base _ 78 93 (by decide)
  · simp [msSymF.res, RegFile.get, E.eval, BinOp.eval]
  · simp [msSymF.res, memEval, Addr.eval, E.eval, BinOp.eval]
  · simp [msSymF.res, memEval, Addr.eval, E.eval, BinOp.eval]
  · simp [msSymF.res, memEval, Addr.eval, E.eval, BinOp.eval]
  · simp [msSymF.res, memEval, Addr.eval, E.eval, BinOp.eval]
  · simp [msSymF.res, memEval, Addr.eval, E.eval, BinOp.eval, h12]
  · simp [msSymF.res, memEval, Addr.eval, E.eval, BinOp.eval, h12, h15]
  · intro a ha1 ha2 ha3 ha4 ha5 ha6
    simp [msSymF.res, memEval, Addr.eval, E.eval, BinOp.eval, ha1, ha2, ha3, ha4, ha5, ha6]

end Blocks

end ShrincsGolfCandidate.Tail7.Machine
