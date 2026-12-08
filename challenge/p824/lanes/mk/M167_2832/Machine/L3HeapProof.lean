-- Derived from the file of the same name in submission c5cfe450 (Apache 2.0) for the 2,822-byte entry (lane MK); only the
-- simulated ideal is renamed.
import ShrincsGolfCandidate.M167_2832.Machine.L3HeapLevels

/-!
# `M167_2832` Upfront L3 Merkle Heap Proof (`L3HeapProof.lean`)

2,822 entry: the routine `build_l3_heap` is byte-identical; its ideal is the ORDINARY builder
`SgIdealInv.buildL3HeapOrdM` (the live `buildL3HeapM` body). `Scheme.buildL3HeapM` composes it
with the top search `searchPadM 3 0` and the frozen root (`SgIdealInv.buildL3HeapM_eq_ord`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.L3HeapProof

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
open ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapLevels
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

private def bl3Pro      : List (BitVec 32) := CODE_build_l3_heap.take 13
private def bl3LvlInit2 : List (BitVec 32) := (CODE_build_l3_heap.drop 34).take 2
private def bl3RootChk  : List (BitVec 32) := (CODE_build_l3_heap.drop 66).take 1
private def bl3RootPrep : List (BitVec 32) := (CODE_build_l3_heap.drop 67).take 14
private def bl3Ep       : List (BitVec 32) := (CODE_build_l3_heap.drop 82).take 8

shrincs_block bl3ProSym      := symRun {} bl3Pro      0x1000#64 20
shrincs_block bl3LvlInit2Sym := symRun {} bl3LvlInit2 0x1000#64 5
shrincs_block bl3RootChkSym  := symRun {} bl3RootChk  0x1000#64 5
shrincs_block bl3RootPrepSym := symRun {} bl3RootPrep 0x1000#64 20
shrincs_block bl3EpSym       := symRun {} bl3Ep       0x1000#64 15

private theorem bl3IndepPro      : allPcIndep bl3Pro      = true := rfl
private theorem bl3IndepLvlInit2 : allPcIndep bl3LvlInit2 = true := rfl
private theorem bl3IndepRootChk  : allPcIndep bl3RootChk  = true := rfl
private theorem bl3IndepRootPrep : allPcIndep bl3RootPrep = true := rfl
private theorem bl3IndepEp       : allPcIndep bl3Ep       = true := rfl

private def bl3ProRegs : List Reg := [.x2, .x8, .x9, .x18, .x19, .x20]
private def bl3EpRegs  : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21]

private theorem bl3PresPro      : regFilePreserved bl3ProRegs  bl3ProSym.res.st.regs      = true := rfl
private theorem bl3PresLvlInit2 : regFilePreserved [.x9, .x18] bl3LvlInit2Sym.res.st.regs = true := rfl
private theorem bl3PresRootChk  : regFilePreserved []          bl3RootChkSym.res.st.regs  = true := rfl
private theorem bl3PresRootPrep : regFilePreserved callerClob  bl3RootPrepSym.res.st.regs = true := rfl
private theorem bl3PresEp       : regFilePreserved bl3EpRegs   bl3EpSym.res.st.regs       = true := rfl

private theorem bl3MemLvlInit2 : bl3LvlInit2Sym.res.st.mem = [] := rfl
private theorem bl3MemRootChk  : bl3RootChkSym.res.st.mem  = [] := rfl
private theorem bl3MemRootPrep : bl3RootPrepSym.res.st.mem = [] := rfl
private theorem bl3MemEp       : bl3EpSym.res.st.mem       = [] := rfl

/-! ### Top-Level `buildL3Heap_spec` -/

theorem buildL3Heap_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (skSeed : BitVec 128) (computeRoot : Bool)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100100 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s : MachineState)
    (hpc : s.pc = baseHnm + 0x520#64)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = (if computeRoot then 1#64 else 0#64))
    (hsk : SkSeedInMem s skSeed) :
    SimRun image s (buildL3HeapOrdM skSeed computeRoot) BL3_MAX_STEPS
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        (L3HeapInMem t res.1 ∧ L3HeapInMerkle res.1) ∧
        (computeRoot = true → ∃ pk, res.2 = some pk ∧
          t.getMem ADDR_HOUT = pk.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = pk.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = pk.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = pk.extractLsb' 192 64) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (bl3Range sp) s t ∧
        c.steps ≤ BL3_MAX_STEPS ∧
        c.cycles ≤ BL3_MAX_CYCLES ∧
        c.blocks = (if computeRoot then 392639 else 392638) ∧
        c.calls = (if computeRoot then 390079 else 390078)) := by
  set base := baseHnm + 0x520#64 with hbase
  have hcode : CodeAt image base CODE_build_l3_heap := hc.bl3
  -- Stack offset helpers (`sp - 64 .. sp - 16`)
  have hsp64 : sp + 0xffffffffffffffc0#64 = BitVec.ofNat 64 (sp.toNat - 64) :=
    bv_add_neg_const sp _ 64 hspHi (by omega) (by decide)
  have hsp56 : sp + 0xffffffffffffffc8#64 = BitVec.ofNat 64 (sp.toNat - 56) :=
    bv_add_neg_const sp _ 56 hspHi (by omega) (by decide)
  have hsp48 : sp + 0xffffffffffffffd0#64 = BitVec.ofNat 64 (sp.toNat - 48) :=
    bv_add_neg_const sp _ 48 hspHi (by omega) (by decide)
  have hsp40 : sp + 0xffffffffffffffd8#64 = BitVec.ofNat 64 (sp.toNat - 40) :=
    bv_add_neg_const sp _ 40 hspHi (by omega) (by decide)
  have hsp32 : sp + 0xffffffffffffffe0#64 = BitVec.ofNat 64 (sp.toNat - 32) :=
    bv_add_neg_const sp _ 32 hspHi (by omega) (by decide)
  have hsp24 : sp + 0xffffffffffffffe8#64 = BitVec.ofNat 64 (sp.toNat - 24) :=
    bv_add_neg_const sp _ 24 hspHi (by omega) (by decide)
  have hsp16 : sp + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (sp.toNat - 16) :=
    bv_add_neg_const sp _ 16 hspHi (by omega) (by decide)
  have hsp64_back : BitVec.ofNat 64 (sp.toNat - 64) + 64#64 = sp := by
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, show sp.toNat - 64 + 64 = sp.toNat by omega]
    exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt sp.isLt)
  have hspOff : ∀ k : Nat, k ≤ 6 →
      BitVec.ofNat 64 (sp.toNat - 64) + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (sp.toNat - 64 + 8 * k) :=
    fun k _ => by rw [bv_ofNat_add]
  have hspValid : ∀ k : Nat, 8 ≤ k → k ≤ 64 → k % 8 = 0 →
      accessValid (BitVec.ofNat 64 (sp.toNat - k)) 8 = true := fun k hk0 hk hk8 =>
    accessValid_of_nat _ 8
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  -- 1. Prologue (`0..12`, 13 steps)
  have hsubPro : CodeAt image base bl3Pro := by
    simpa [bl3Pro] using CodeAt.sub hcode 0 13 (by decide)
  have hoblPro : bl3ProSym.res.obligs s := by
    dsimp only [Result.obligs, bl3ProSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    rw [hsp, hsp16, hsp24, hsp32, hsp40, hsp48, hsp56, hsp64]
    exact ⟨hspValid 16 (by decide) (by omega) (by decide), hspValid 24 (by decide) (by omega) (by decide),
      hspValid 32 (by decide) (by omega) (by decide), hspValid 40 (by decide) (by omega) (by decide),
      hspValid 48 (by decide) (by omega) (by decide), hspValid 56 (by decide) (by omega) (by decide),
      hspValid 64 (by decide) (by omega) (by decide)⟩
  have hstPro := symRun_reloc bl3ProSym bl3IndepPro hsubPro s hpc hoblPro
  set u0 := bl3ProSym.res.st.toState s (bl3ProSym.res.pc.eval s + (base - 0x1000#64)) with hu0
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 13) := by
    rw [hu0, SymState.toState_pc]; dsimp only [bl3ProSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregPro : RegsPreserved bl3ProRegs s u0 := SymState.regsPreserved bl3PresPro s _
  have hmemPro : MemEqOutside [(sp.toNat - 64, sp.toNat - 8)] s u0 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (sp.toNat - 64, sp.toNat - 8) (by simp)
    dsimp only [bl3ProSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have htn := congrArg BitVec.toNat heq;
       dsimp only [Addr.eval, E.eval, BinOp.eval] at htn; rw [hsp] at htn;
       first | rw [hsp16] at htn | rw [hsp24] at htn | rw [hsp32] at htn | rw [hsp40] at htn
             | rw [hsp48] at htn | rw [hsp56] at htn | rw [hsp64] at htn;
       rw [bv_ofNat_toNat_of_lt (by omega)] at htn; omega)
  have hu0_slots_eq : bl3ProSym.res.st.mem.map (fun p => (p.1.eval s, p.2.eval s)) =
      ([(16, s.getReg .x21), (24, s.getReg .x20), (32, s.getReg .x19), (40, s.getReg .x18),
        (48, s.getReg .x9), (56, s.getReg .x8), (64, s.getReg .x1)] : List (Nat × Word)).map
        (fun q => (BitVec.ofNat 64 (sp.toNat - q.1), q.2)) := by
    dsimp only [bl3ProSym.res, List.map, Addr.eval, E.eval, BinOp.eval]
    rw [hsp, hsp16, hsp24, hsp32, hsp40, hsp48, hsp56, hsp64]
  have hu0_sv : ∀ k v, (k, v) ∈ ([(16, s.getReg .x21), (24, s.getReg .x20), (32, s.getReg .x19),
      (40, s.getReg .x18), (48, s.getReg .x9), (56, s.getReg .x8), (64, s.getReg .x1)] : List (Nat × Word)) →
      u0.getMem (BitVec.ofNat 64 (sp.toNat - k)) = v := fun k v hmem => by
    rw [hu0, SymState.toState_getMem]
    exact memEval_sp_slot (by omega) hspHi hu0_slots_eq (by dsimp only [List.map]; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)) hmem
  -- 2. Leaf loop (`512` leaves)
  have hleaves := bl3LeafLoop_spec hc skSeed sp hsp8 hspLo hspHi 511 [] u0 le_rfl rfl hu0pc
    (by rw [hu0, SymState.toState_getReg]; dsimp only [bl3ProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp, hsp64])
    (by rw [hu0, SymState.toState_getReg]; rfl)
    (by rw [hu0, SymState.toState_getReg]; rfl)
    (by rw [hu0, SymState.toState_getReg]; rfl)
    (by rw [hu0, SymState.toState_getReg]; rfl)
    (hsk.of_memEqOutside hmemPro
      (fun r hr => by simp at hr; subst hr; left; omega)
      (fun r hr => by simp at hr; subst hr; left; omega))
    (fun j hj => by omega)
  have hrun1 := SimRun.steps_then hstPro hleaves
  -- 3. Bind `lvl0` -> `bl3LvlInit` (`34..36`) -> `bl3LvlLoop` -> optional top root + epilogue
  unfold buildL3HeapOrdM
  have hbind1 := hrun1.bind
    (ideal₂ := fun lvl0 => do
      let lvls ← buildL3LevelsM 8 0 lvl0 [lvl0]
      let hp : L3Heap := ⟨lvls⟩
      if computeRoot then do
        let pk ← hQuery (wireH 3 0 0 8 hp.topLeft hp.topRight)
        pure (hp, some pk)
      else pure (hp, none))
    (m₂ := 510 * 58 + 90)
    (P₂ := fun u1 _ _ t res c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (L3HeapInMem t res.1 ∧ L3HeapInMerkle res.1) ∧
      (computeRoot = true → ∃ pk, res.2 = some pk ∧
        t.getMem ADDR_HOUT = pk.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = pk.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = pk.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = pk.extractLsb' 192 64) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x50000, 0x50000 + 32 * 512)] u1 t ∧
      c2.steps ≤ 510 * 58 + 90 ∧
      c2.cycles ≤ 510 * (62 + ORACLE_QUERY_RISCV_CYCLES) + 90 + ORACLE_QUERY_RISCV_CYCLES ∧
      c2.blocks = 510 + (if computeRoot then 1 else 0) ∧
      c2.calls = 510 + (if computeRoot then 1 else 0))
    (fun u1 lvl0 _ hP1 _ => by
      obtain ⟨c1', ⟨hu1pc, hlvl0L, hlvl0M, hreg1, hmem1, _, _, _, _⟩, _, rfl⟩ := hP1
      -- `bl3LvlInit2` (`34..35` = 2 insns, lands at `36` = `bl3_lvl_loop`)
      have hsubLI2 : CodeAt image (base + BitVec.ofNat 64 (4 * 34)) bl3LvlInit2 := by
        simpa [bl3LvlInit2] using CodeAt.sub hcode 34 2 (by decide)
      have hstLI0 := symRun_reloc bl3LvlInit2Sym bl3IndepLvlInit2 hsubLI2 u1 hu1pc
        (by dsimp only [Result.obligs, bl3LvlInit2Sym.res, Oblig.all])
      set u2 := bl3LvlInit2Sym.res.st.toState u1 (bl3LvlInit2Sym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 34)) - 0x1000#64)) with hu2
      have hstLI : Steps image u1 2 2 u2 := Steps.of_eq hstLI0 rfl rfl
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 36) := by
        rw [hu2, SymState.toState_pc]; dsimp only [bl3LvlInit2Sym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hu2_9 : u2.getReg .x9 = 0#64 := by rw [hu2, SymState.toState_getReg]; rfl
      have hu2_18 : u2.getReg .x18 = 256#64 := by rw [hu2, SymState.toState_getReg]; rfl
      have hregLI : RegsPreserved [.x9, .x18] u1 u2 := SymState.regsPreserved bl3PresLvlInit2 u1 _
      have hmemLI : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil bl3MemLvlInit2 u1 _
      have hlvls := bl3LvlLoop_spec hc 7 0 lvl0 [lvl0] u2 rfl (by simpa using hlvl0L) rfl hu2pc
        hu2_9 hu2_18 (by rw [hregLI .x20 (by decide), hreg1 .x20 (by decide), hu0, SymState.toState_getReg]; rfl)
        (fun j hj => by
          have h0 := (hlvl0M j hj).1
          exact ⟨(hmemLI _).trans h0.1, (hmemLI _).trans h0.2.1, (hmemLI _).trans h0.2.2⟩)
        (fun k hk => by
          have hk0 : k = 0 := by omega
          subst hk0
          exact ⟨by simpa using hlvl0L, fun j hj => by
            have h0 := (hlvl0M j hj).1
            exact ⟨⟨(hmemLI _).trans h0.1, (hmemLI _).trans h0.2.1, (hmemLI _).trans h0.2.2⟩, (hlvl0M j hj).2⟩⟩)
      have hrun2 := SimRun.steps_then hstLI hlvls
      have hsubRC : CodeAt image (base + BitVec.ofNat 64 (4 * 66)) bl3RootChk := by
        simpa [bl3RootChk] using CodeAt.sub hcode 66 1 (by decide)
      have hsubRP : CodeAt image (base + BitVec.ofNat 64 (4 * 67)) bl3RootPrep := by
        simpa [bl3RootPrep] using CodeAt.sub hcode 67 14 (by decide)
      have hsubEp : CodeAt image (base + BitVec.ofNat 64 (4 * 82)) bl3Ep := by
        simpa [bl3Ep] using CodeAt.sub hcode 82 8 (by decide)
      -- Epilogue helper (`82..90`)
      have hEpRun : ∀ (u : MachineState) (hupc : u.pc = base + BitVec.ofNat 64 (4 * 82))
          (husp : u.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 64))
          (hslot : ∀ k ≤ 6, u.getMem (BitVec.ofNat 64 (sp.toNat - 64 + 8 * k)) =
            u0.getMem (BitVec.ofNat 64 (sp.toNat - 64 + 8 * k)))
          (hreg034 : ∀ r ∈ ([Reg.x0, Reg.x3, Reg.x4, Reg.x22, Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27] : List Reg),
            u.getReg r = s.getReg r),
          ∃ t : MachineState, Steps image u 9 9 t ∧
            t.pc = s.getReg .x1 &&& ~~~1#64 ∧
            RegsPreserved callerClob s t ∧
            ∀ a, t.getMem a = u.getMem a := by
        intro u hupc husp hslot hreg034
        have hoblEp : bl3EpSym.res.obligs u := by
          dsimp only [Result.obligs, bl3EpSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
          rw [husp]
          have hv : ∀ k ≤ 6, accessValid (BitVec.ofNat 64 (sp.toNat - 64) + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk => by
            rw [hspOff k hk]
            exact accessValid_of_nat _ 8
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          exact ⟨hv 6 (by decide), hv 5 (by decide), hv 4 (by decide), hv 3 (by decide),
            hv 2 (by decide), hv 1 (by decide), by simpa using hv 0 (by decide)⟩
        have hstEp := symRun_reloc bl3EpSym bl3IndepEp hsubEp u hupc hoblEp
        set u' := bl3EpSym.res.st.toState u (bl3EpSym.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 82)) - 0x1000#64)) with hu'
        have hu'pc : u'.pc = base + BitVec.ofNat 64 (4 * 90) := by
          rw [hu', SymState.toState_pc]; dsimp only [bl3EpSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hret := Steps.of_ret hcode 90 rfl u' hu'pc
        have hregEp : RegsPreserved bl3EpRegs u u' := SymState.regsPreserved bl3PresEp u _
        have hmemEp : ∀ a, u'.getMem a = u.getMem a := SymState.memEq_of_nil bl3MemEp u _
        refine ⟨_, Steps.of_eq (hstEp.trans hret) rfl rfl, ?_, ?_, fun a => by rw [MachineState.getMem_setPC, hmemEp]⟩
        · change u'.getReg .x1 &&& ~~~1#64 = _
          rw [hu', SymState.toState_getReg]; dsimp only [bl3EpSym.res, RegFile.get, E.eval, Addr.eval]
          rw [husp, show BitVec.ofNat 64 (sp.toNat - 64) = BitVec.ofNat 64 (sp.toNat - 64 + 8 * 0) from by simp,
            hslot 0 (by decide), show sp.toNat - 64 + 8 * 0 = sp.toNat - 64 by omega, hu0_sv 64 (s.getReg .x1) (by simp)]
        · intro r hr
          rw [MachineState.getReg_setPC]
          have hrest : ∀ (r' : Reg) (k : Nat), k ≤ 6 →
              u'.getReg r' = u.getMem (BitVec.ofNat 64 (sp.toNat - 64) + BitVec.ofNat 64 (8 * k)) →
              u0.getMem (BitVec.ofNat 64 (sp.toNat - 64 + 8 * k)) = s.getReg r' →
              u'.getReg r' = s.getReg r' := fun r' k hk h1 h2 => by rw [h1, hspOff k hk, hslot k hk, h2]
          cases r with
          | x0 | x3 | x4 | x22 | x23 | x24 | x25 | x26 | x27 => rw [hregEp _ (by decide), hreg034 _ (by simp)]
          | x2 =>
            rw [hu', SymState.toState_getReg]; dsimp only [bl3EpSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [husp, hsp64_back, hsp]
          | x8  => exact hrest .x8  1 (by decide) (by rw [hu', SymState.toState_getReg]; dsimp only [bl3EpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [husp]) (by rw [show sp.toNat - 64 + 8 * 1 = sp.toNat - 56 by omega]; exact hu0_sv 56 (s.getReg .x8) (by simp))
          | x9  => exact hrest .x9  2 (by decide) (by rw [hu', SymState.toState_getReg]; dsimp only [bl3EpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [husp]) (by rw [show sp.toNat - 64 + 8 * 2 = sp.toNat - 48 by omega]; exact hu0_sv 48 (s.getReg .x9) (by simp))
          | x18 => exact hrest .x18 3 (by decide) (by rw [hu', SymState.toState_getReg]; dsimp only [bl3EpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [husp]) (by rw [show sp.toNat - 64 + 8 * 3 = sp.toNat - 40 by omega]; exact hu0_sv 40 (s.getReg .x18) (by simp))
          | x19 => exact hrest .x19 4 (by decide) (by rw [hu', SymState.toState_getReg]; dsimp only [bl3EpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [husp]) (by rw [show sp.toNat - 64 + 8 * 4 = sp.toNat - 32 by omega]; exact hu0_sv 32 (s.getReg .x19) (by simp))
          | x20 => exact hrest .x20 5 (by decide) (by rw [hu', SymState.toState_getReg]; dsimp only [bl3EpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [husp]) (by rw [show sp.toNat - 64 + 8 * 5 = sp.toNat - 24 by omega]; exact hu0_sv 24 (s.getReg .x20) (by simp))
          | x21 => exact hrest .x21 6 (by decide) (by rw [hu', SymState.toState_getReg]; dsimp only [bl3EpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [husp]) (by rw [show sp.toNat - 64 + 8 * 6 = sp.toNat - 16 by omega]; exact hu0_sv 16 (s.getReg .x21) (by simp))
          | _ => exact absurd (by decide) hr
      -- Bind `lvls` -> optional top root (`66..81`) + epilogue (`82..90`)
      have hbind2 := hrun2.bind
        (ideal₂ := fun lvls =>
          let hp : L3Heap := ⟨lvls⟩
          if computeRoot then do
            let pk ← hQuery (wireH 3 0 0 8 hp.topLeft hp.topRight)
            pure (hp, some pk)
          else pure (hp, none))
        (m₂ := 45)
        (P₂ := fun u3 lvls _ t res c3 =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          (L3HeapInMem t res.1 ∧ L3HeapInMerkle res.1) ∧
          (computeRoot = true → ∃ pk, res.2 = some pk ∧
            t.getMem ADDR_HOUT = pk.extractLsb' 0 64 ∧
            t.getMem (ADDR_HOUT + 8#64) = pk.extractLsb' 64 64 ∧
            t.getMem (ADDR_HOUT + 16#64) = pk.extractLsb' 128 64 ∧
            t.getMem (ADDR_HOUT + 24#64) = pk.extractLsb' 192 64) ∧
          RegsPreserved callerClob s t ∧
          MemEqOutside [(0x1000, 0x1060)] u3 t ∧
          c3.steps ≤ 45 ∧
          c3.cycles ≤ 48 + ORACLE_QUERY_RISCV_CYCLES ∧
          c3.blocks = (if computeRoot then 1 else 0) ∧
          c3.calls = (if computeRoot then 1 else 0))
        (fun u3 lvls _ hP2 _ => by
          obtain ⟨c2', ⟨hu3pc, ⟨hhp3, hhpM3⟩, hreg2, hmem2, _, _, _, _⟩, _, rfl⟩ := hP2
          have hu3_sp : u3.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 64) := by
            rw [hreg2 .x2 (by decide), hregLI .x2 (by decide), hreg1 .x2 (by decide), hu0, SymState.toState_getReg]
            dsimp only [bl3ProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp, hsp64]
          have hu3_8 : u3.getReg .x8 = (if computeRoot then 1#64 else 0#64) := by
            rw [hreg2 .x8 (by decide), hregLI .x8 (by decide), hreg1 .x8 (by decide), hu0, SymState.toState_getReg]
            exact ha0
          have hu3_20 : u3.getReg .x20 = ADDR_L3_HEAP := by
            rw [hreg2 .x20 (by decide), hregLI .x20 (by decide), hreg1 .x20 (by decide), hu0, SymState.toState_getReg]; rfl
          have hu3_slot : ∀ k ≤ 6, u3.getMem (BitVec.ofNat 64 (sp.toNat - 64 + 8 * k)) =
              u0.getMem (BitVec.ofNat 64 (sp.toNat - 64 + 8 * k)) := fun k hk => by
            rw [hmem2 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                        rcases hr with rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
              hmemLI,
              hmem1 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                      rcases hr with rfl | rfl | rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
          have hu3_unt : ∀ r ∈ ([Reg.x0, Reg.x3, Reg.x4, Reg.x22, Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27] : List Reg),
              u3.getReg r = s.getReg r := fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              rw [hreg2 _ (by decide), hregLI _ (by decide), hreg1 _ (by decide), hregPro _ (by decide)]
          have hstRC := symRun_reloc bl3RootChkSym bl3IndepRootChk hsubRC u3 hu3pc
            (by dsimp only [Result.obligs, bl3RootChkSym.res, Oblig.all])
          set u4 := bl3RootChkSym.res.st.toState u3 (bl3RootChkSym.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 66)) - 0x1000#64)) with hu4
          have hregRC : RegsPreserved [] u3 u4 := SymState.regsPreserved bl3PresRootChk u3 _
          have hmemRC : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil bl3MemRootChk u3 _
          cases computeRoot
          · simp only [Bool.false_eq_true, ↓reduceIte] at hu3_8 ⊢
            have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 82) := by
              rw [hu4, SymState.toState_pc]; dsimp only [bl3RootChkSym.res, E.eval, CmpOp.eval]
              simp only [hu3_8, beq_self_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
            obtain ⟨t, hstEp, htpc, hregEp, hmemEp⟩ := hEpRun u4 hu4pc
              (by rw [hregRC .x2 (by simp), hu3_sp])
              (fun k hk => by rw [hmemRC]; exact hu3_slot k hk)
              (fun r hr => by rw [hregRC r (by simp)]; exact hu3_unt r hr)
            refine (SimRun.of_steps_val ((⟨lvls⟩ : L3Heap), (none : Option (BitVec 256)))
              (Steps.of_eq (hstRC.trans hstEp) rfl rfl)).conseq (m₂ := 45) (by dsimp only [bl3RootChkSym.res]; decide) ?_
            rintro t' res c3 ⟨rfl, rfl, rfl⟩ _
            exact ⟨htpc,
              ⟨⟨hhp3.1, fun k hk => ⟨(hhp3.2 k hk).1, fun j hj =>
                let h0 := (hhp3.2 k hk).2 j hj
                ⟨(hmemEp _).trans ((hmemRC _).trans h0.1), (hmemEp _).trans ((hmemRC _).trans h0.2.1),
                 (hmemEp _).trans ((hmemRC _).trans h0.2.2)⟩⟩⟩, hhpM3⟩,
              (fun h => by cases h), hregEp, fun a _ => (hmemEp a).trans (hmemRC a),
              (by dsimp only [bl3RootChkSym.res]; decide), (by dsimp only [bl3RootChkSym.res]; omega), rfl, rfl⟩
          · simp only [↓reduceIte] at hu3_8 ⊢
            have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 67) := by
              rw [hu4, SymState.toState_pc]; dsimp only [bl3RootChkSym.res, E.eval, CmpOp.eval]
              simp only [hu3_8, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
            have hu4_20 : u4.getReg .x20 = ADDR_L3_HEAP := by rw [hregRC .x20 (by simp), hu3_20]
            have hoblRP : bl3RootPrepSym.res.obligs u4 := by
              dsimp only [Result.obligs, bl3RootPrepSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
              rw [hu4_20]
              refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
            have hstRP := symRun_reloc bl3RootPrepSym bl3IndepRootPrep hsubRP u4 hu4pc hoblRP
            set u5 := bl3RootPrepSym.res.st.toState u4 (bl3RootPrepSym.res.pc.eval u4 + ((base + BitVec.ofNat 64 (4 * 67)) - 0x1000#64)) with hu5
            have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 81) := by
              rw [hu5, SymState.toState_pc]; dsimp only [bl3RootPrepSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
            have hregRP : RegsPreserved callerClob u4 u5 := SymState.regsPreserved bl3PresRootPrep u4 _
            have hmemRP : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil bl3MemRootPrep u4 _
            have hf_hcallM : fetch image u5 = some (.base (.JAL .x1 0x1ff9d0#21)) := by
              rw [CodeAt.fetch_at hcode 81 0x9d1ff0ef#32 rfl u5 hu5pc]; rfl
            have hcallM := Steps.of_jal_ra hf_hcallM
            set u6 := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 0x1ff9d0#21) with hu6
            have hu6pc : u6.pc = baseHnm + 0x34#64 := by
              change u5.pc + signExtend21 0x1ff9d0#21 = baseHnm + 0x34#64
              rw [hu5pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
              exact congrArg (baseHnm + ·) (by decide)
            have htopL : NodeAt u4 (ADDR_L3_HEAP + 64#64) (L3Heap.topLeft ⟨lvls⟩) := by
              have h0 := (hhp3.2 8 (by decide)).2 0 (by decide)
              exact ⟨(hmemRC _).trans h0.1, (hmemRC _).trans h0.2.1, (hmemRC _).trans h0.2.2⟩
            have htopR : NodeAt u4 (ADDR_L3_HEAP + 96#64) (L3Heap.topRight ⟨lvls⟩) := by
              have h0 := (hhp3.2 8 (by decide)).2 1 (by decide)
              exact ⟨(hmemRC _).trans h0.1, (hmemRC _).trans h0.2.1, (hmemRC _).trans h0.2.2⟩
            have hhdr8 : packHdr0 0 KIND_H_HT 3 0 8 0 0 = 2147496448#64 := by decide
            have hmerge := hashMergeM_spec hc.hmm u6 hu6pc KIND_H_HT 3 0 0 8
              (L3Heap.topLeft ⟨lvls⟩) (L3Heap.topRight ⟨lvls⟩)
              (by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  hu5, SymState.toState_getReg, hhdr8]; rfl)
              (by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  hu5, SymState.toState_getReg]; rfl)
              (by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  hu5, SymState.toState_getReg]; dsimp only [bl3RootPrepSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
                  rw [hu4_20]; exact htopL.1)
              (by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  hu5, SymState.toState_getReg]; dsimp only [bl3RootPrepSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
                  rw [hu4_20, show (ADDR_L3_HEAP + 72#64 : Word) = (ADDR_L3_HEAP + 64#64) + 8#64 from by decide]; exact htopL.2.1)
              (by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  hu5, SymState.toState_getReg]; dsimp only [bl3RootPrepSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
                  rw [hu4_20, show (ADDR_L3_HEAP + 80#64 : Word) = (ADDR_L3_HEAP + 64#64) + 16#64 from by decide]; exact htopL.2.2)
              (by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  hu5, SymState.toState_getReg]; dsimp only [bl3RootPrepSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
                  rw [hu4_20]; exact htopR.1)
              (by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  hu5, SymState.toState_getReg]; dsimp only [bl3RootPrepSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
                  rw [hu4_20, show (ADDR_L3_HEAP + 104#64 : Word) = (ADDR_L3_HEAP + 96#64) + 8#64 from by decide]; exact htopR.2.1)
              (by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  hu5, SymState.toState_getReg]; dsimp only [bl3RootPrepSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
                  rw [hu4_20, show (ADDR_L3_HEAP + 112#64 : Word) = (ADDR_L3_HEAP + 96#64) + 16#64 from by decide]; exact htopR.2.2)
            have hrunM := SimRun.steps_then ((hstRC.trans hstRP).trans hcallM) hmerge
            have hfinM := SimRun.then_exists_steps hrunM (k := 9)
              (Q := fun t pk c3 =>
                t.pc = s.getReg .x1 &&& ~~~1#64 ∧
                L3HeapInMem t ⟨lvls⟩ ∧
                t.getMem ADDR_HOUT = pk.extractLsb' 0 64 ∧
                t.getMem (ADDR_HOUT + 8#64) = pk.extractLsb' 64 64 ∧
                t.getMem (ADDR_HOUT + 16#64) = pk.extractLsb' 128 64 ∧
                t.getMem (ADDR_HOUT + 24#64) = pk.extractLsb' 192 64 ∧
                RegsPreserved callerClob s t ∧
                MemEqOutside [(0x1000, 0x1060)] u3 t ∧
                c3.steps ≤ 45 ∧ c3.cycles ≤ 48 + ORACLE_QUERY_RISCV_CYCLES ∧
                c3.blocks = 1 ∧ c3.calls = 1)
              (fun u7 pk c3 hP3 _ => by
                obtain ⟨c3', ⟨hu7pc, ho0, ho8, ho16, ho24, hregM, hmemM, rfl⟩, _, rfl⟩ := hP3
                have hu7pc' : u7.pc = base + BitVec.ofNat 64 (4 * 82) := by
                  rw [hu7pc, hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu5pc,
                    BitVec.add_assoc, show BitVec.ofNat 64 (4 * 81) + 4#64 = BitVec.ofNat 64 (4 * 82) from by decide,
                    bv_ret_align hcode 82]
                have hmem_u3_u7 : MemEqOutside [(0x1000, 0x1060)] u3 u7 := fun a ha => by
                  rw [hmemM a (fun r hr => by simp only [hashBufRange, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha (0x1000, 0x1060) (by simp)),
                    hu6, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemRP, hmemRC]
                have hreg_u3_u7 : RegsPreserved callerClob u3 u7 := fun r hr => by
                  have hr1 : Reg.x1 ≠ r := fun h => hr (by subst h; decide)
                  have hrM : r ∉ hashMergeMClob := fun h => hr (by
                    simp only [hashMergeMClob, List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
                  rw [hregM r hrM, hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr1,
                    hregRP r hr, hregRC r (by simp)]
                obtain ⟨t, hstEp, htpc, hregEp, hmemEp⟩ := hEpRun u7 hu7pc'
                  (by rw [hreg_u3_u7 .x2 (by decide), hu3_sp])
                  (fun k hk => by
                    rw [hmem_u3_u7 _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
                    exact hu3_slot k hk)
                  (fun r hr => by
                    have hrc : r ∉ callerClob := by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                    rw [hreg_u3_u7 r hrc]; exact hu3_unt r hr)
                have hmem_u3_t : MemEqOutside [(0x1000, 0x1060)] u3 t := fun a ha => (hmemEp a).trans (hmem_u3_u7 a ha)
                refine ⟨t, 9, 9, le_rfl, hstEp, htpc, ?_,
                  (hmemEp _).trans ho0, (hmemEp _).trans ho8, (hmemEp _).trans ho16, (hmemEp _).trans ho24,
                  hregEp, hmem_u3_t,
                  (by dsimp only [ExecCost.add, bl3RootChkSym.res, bl3RootPrepSym.res]; decide),
                  (by dsimp only [ExecCost.add, bl3RootChkSym.res, bl3RootPrepSym.res]; omega),
                  rfl, rfl⟩
                refine ⟨hhp3.1, fun k hk => ⟨(hhp3.2 k hk).1, fun j hj => ?_⟩⟩
                have hpow_le : 2 ^ (9 - k) ≤ 512 := by
                  show 2 ^ (9 - k) ≤ 2 ^ 9; exact Nat.pow_le_pow_right (by decide) (by omega)
                have hslot_eq : ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j)) =
                    BitVec.ofNat 64 (0x50000 + 32 * (2 ^ (9 - k) + j)) := by
                  rw [show ADDR_L3_HEAP = BitVec.ofNat 64 0x50000 from rfl, bv_ofNat_add]
                exact ((hhp3.2 k hk).2 j hj).of_memEqOutside hmem_u3_t
                  (fun r hr => by simp at hr; subst hr; right; rw [hslot_eq, bv_ofNat_toNat_of_lt (by omega)]; omega)
                  (fun r hr => by simp at hr; subst hr; right
                                  rw [hslot_eq, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
                  (fun r hr => by simp at hr; subst hr; right
                                  rw [hslot_eq, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
            have hbindP := hfinM.bind (ideal₂ := fun pk => pure ((⟨lvls⟩ : L3Heap), some pk)) (m₂ := 0)
              (P₂ := fun t pk _ t' res c0 => t' = t ∧ res = (⟨lvls⟩, some pk) ∧ c0 = ExecCost.zero)
              (fun t pk _ _ _ => SimRun.of_steps_val _ (Steps.refl t))
            refine hbindP.conseq (m₂ := 45) (by dsimp only [bl3RootChkSym.res, bl3RootPrepSym.res]; decide) ?_
            rintro t' res c3 ⟨t, pk, c3a, c0, ⟨htpc, hhp, ho0, ho8, ho16, ho24, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
            exact ⟨htpc, ⟨hhp, hhpM3⟩, fun _ => ⟨pk, rfl, ho0, ho8, ho16, ho24⟩,
              hreg, hmem,
              (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
              (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
              (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
              (by dsimp only [ExecCost.add, ExecCost.zero]; omega)⟩)
      refine hbind2.conseq (by decide) ?_
      rintro t res c2 ⟨u3, lvls, c2a, c2b, ⟨c2', ⟨_, _, _, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩, _,
        ⟨htpc, hhp, hout, hreg, hmem3, hst3, hcyc3, hblk3, hcal3⟩, _, rfl⟩ _
      refine ⟨htpc, hhp, hout, hreg, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmem3 a (fun r hr => by simp at hr; subst hr; exact ha (0x1000, 0x1060) (by simp)),
          hmem2 a (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                  rcases hr with rfl | rfl
                                  · exact ha (0x1000, 0x1060) (by simp)
                                  · exact ha (0x50000, 0x50000 + 32 * 512) (by simp)),
          hmemLI]
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]; omega)
  refine hbind1.conseq (by dsimp only [bl3ProSym.res, BL3_MAX_STEPS]; omega) ?_
  rintro t res c ⟨u1, lvl0, c1, c2, ⟨c1', ⟨_, _, _, _, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _, rfl⟩, _,
    ⟨htpc, hhp, hout, hreg, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
  refine ⟨htpc, hhp, hout, hreg, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem2 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ha (0x1000, 0x1060) (by simp [bl3Range])
          · have h := ha (0x50000, 0x58000) (by simp [bl3Range]); rcases h with h | h <;> [left; right] <;> omega),
      hmem1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact ha (0x1000, 0x1060) (by simp [bl3Range])
          · exact ha (0x1600, 0x1780) (by simp [bl3Range])
          · have h := ha (0x50000, 0x58000) (by simp [bl3Range]); rcases h with h | h <;> [left; right] <;> omega
          · have h := ha (sp.toNat - 256, sp.toNat) (by simp [bl3Range]); rcases h with h | h <;> [left; right] <;> omega),
      hmemPro a (fun r hr => by
          simp at hr; subst hr
          have h := ha (sp.toNat - 256, sp.toNat) (by simp [bl3Range]); rcases h with h | h <;> [left; right] <;> omega)]
  · dsimp only [ExecCost.add, bl3ProSym.res, BL3_MAX_STEPS]; omega
  · dsimp only [ExecCost.add, bl3ProSym.res, BL3_MAX_CYCLES]; omega
  · dsimp only [ExecCost.add]; rw [l3LeafBlocks_512] at hblk1; cases computeRoot <;> simp at hblk2 ⊢ <;> omega
  · dsimp only [ExecCost.add]; rw [l3LeafCalls_512] at hcal1; cases computeRoot <;> simp at hcal2 ⊢ <;> omega


end ShrincsGolfCandidate.M167_2832.Machine.L3HeapProof
