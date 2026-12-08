import ShrincsGolfCandidate.Bgs4.Machine.VerHtLoopPre
-- Tail7: `verify_tail` (the callee of verify word 352) and the ideal `Tail7.verifyHtLoop7`.
import ShrincsGolfCandidate.Tail7.Machine.VerifyTail

/-!
# Wave 9B Hypertree Verification Loop (`VerHtLoop.lean`)

Top-level lockstep simulation of `verify`'s `d = 4` hypertree loop (`ver_ht_loop`,
`_start` words `[270..357)`) against `Scheme.verifyHtLoop`, using:
- `VerHtLoopPre.htPre_spec` (`TP 271..321`)
- `UnrankWots.checkHwotsCarry_spec` (`TP 323`, `≤ 44` steps / `≤ 62` cycles)
- `VerHtLoopPre.htCarrySplice_spec` (`TP 325..340`, `30` steps / `33` cycles)
- `UnrankWots.wotsUnrank_spec_verify` (`TP 344`, `≤ 5200 / 4400` cycles, 96-byte stack)
- `VerTree.htVerTree_spec` (`TP 352`)

Tail7: verify word 352 calls `verify_tail` (`Tail7.Machine.VerifyTail.vw_spec`), and the loop is simulated against
`Tail7.verifyHtLoop7` (the top layer climbs by `Tail7.topClimb7`); the per-layer bounds use `vwMaxSteps` /
`vwMaxCycles` (`+3` on layers `0..2`, the parent's bound on layer `3`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Machine.VerTree
open ShrincsGolfCandidate.Bgs4.Machine.UnrankWots
open ShrincsGolfCandidate.Bgs4.Machine.VerHtLoopPre
-- Tail7:
open ShrincsGolfCandidate.Tail7.Machine.VerifyTail (vw_spec vwM vwMaxSteps vwMaxCycles vwClob)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

private abbrev TP (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

/-- All memory written anywhere inside `ver_ht_loop` (`HBUF`, `HOUT`, `DIGITS`, `CTRS[6]`, `WOTS_BUF`,
    `CHILD`, `NARR[0..181)` for carried `auth[l][0]` reconstruction, and 96-byte stack). -/
def verHtMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1380, 0x1388), (0x2800, 0x2980),
    (0x2a40, 0x2a78), (0x3000, 0x46a0), (sp.toNat - 96, sp.toNat)]

/-- Per-layer step bound: `144` (`51` pre-hash + `H_wots`, `47` `check_hwots_carry`, `30` carry splice,
    `16` glue) + `wotsUnrankMaxCycles l` + `ht_ver_tree` at `sumV = htV l`. -/
def htLayerMaxSteps (l : Nat) : Nat :=
  -- Tail7: `verify_tail`'s bound in place of `ht_ver_tree`'s.
  144 + wotsUnrankMaxCycles l + vwMaxSteps l (htL l) (htV l)

/-- Per-layer cycle bound: `294` (`50` + `130` `H_wots`, `65` `check_hwots_carry`, `33` carry splice,
    `16` glue) + `wotsUnrankMaxCycles l` + `ht_ver_tree`. -/
def htLayerMaxCycles (l : Nat) : Nat :=
  -- Tail7: `verify_tail`'s bound in place of `ht_ver_tree`'s.
  294 + wotsUnrankMaxCycles l + vwMaxCycles l (htL l) (htV l)

def htLoopMaxSteps : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxSteps l + htLoopMaxSteps rem (l + 1)

def htLoopMaxCycles : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxCycles l + htLoopMaxCycles rem (l + 1)

private theorem htLayerMaxSteps_ge (l : Nat) : 144 ≤ htLayerMaxSteps l := by
  unfold htLayerMaxSteps; omega

private theorem htLayerMaxCycles_ge (l : Nat) : 294 ≤ htLayerMaxCycles l := by
  unfold htLayerMaxCycles; omega

private theorem cover_one {r : Nat × Nat} {rs : List (Nat × Nat)} (h : r ∈ rs) :
    ∀ rng ∈ [r], ∃ rng' ∈ rs, rng'.1 ≤ rng.1 ∧ rng.2 ≤ rng'.2 := by
  intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
  subst hrng; exact ⟨rng, h, le_rfl, le_rfl⟩

private theorem cover_hbuf (sp : Word) :
    ∀ rng ∈ [(0x1000, 0x1040)], ∃ rng' ∈ verHtMem sp, rng'.1 ≤ rng.1 ∧ rng.2 ≤ rng'.2 := by
  intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
  exact ⟨(0x1000, 0x11c0), by simp [verHtMem], by omega, by omega⟩

private theorem cover_unr (sp : Word) :
    ∀ rng ∈ [(0x1300, 0x1318), (sp.toNat - 96, sp.toNat)],
      ∃ rng' ∈ verHtMem sp, rng'.1 ≤ rng.1 ∧ rng.2 ≤ rng'.2 := by
  intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl
  · exact ⟨(0x1300, 0x1318), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(sp.toNat - 96, sp.toNat), by simp [verHtMem], le_rfl, le_rfl⟩

private theorem cover_vt (sp : Word) :
    ∀ rng ∈ htVerTreeMem sp, ∃ rng' ∈ verHtMem sp, rng'.1 ≤ rng.1 ∧ rng.2 ≤ rng'.2 := by
  intro rng hrng; simp only [htVerTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2800, 0x2980), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2a40, 0x2a78), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(sp.toNat - 96, sp.toNat), by simp [verHtMem], by omega, le_rfl⟩

private theorem htSafe_unr {sp : Word} (hsp : 0x5d000 + 96 ≤ sp.toNat) :
    HtSafe [(0x1300, 0x1318), (sp.toNat - 96, sp.toNat)] := by
  intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl <;> omega

private theorem bv_ofNat_add_neg1 {n : Nat} (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 (n + 1)).toNat = n + 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have h2 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h3 : (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 := rfl
  rw [BitVec.toNat_add, h1, h2, h3]
  omega

private theorem wotsDp_of_htInv {l : Nat} {p : ParsedSig} {s : MachineState}
    (hinv : HtInvFrom (l + 1) p s) : WotsDpTableAt (wotsGrpOfLayer l) s := by
  unfold wotsGrpOfLayer
  split_ifs
  · exact hinv.2.2.2.1
  · exact hinv.2.2.2.2

set_option maxHeartbeats 1600000 in
/-- **`ver_ht_loop` spec**: exact lockstep simulation of the `d = 4` hypertree loop of `verify`'s
    `_start` against `Scheme.verifyHtLoop p rem remPos cur` (`cur` = ordered merged-root children at
    `CHILD`, `p` = post-`auth[3][8]` signature satisfying `Auth0Carried p`). -/
theorem verHtLoop_spec (p : ParsedSig) (hauth0 : Auth0Carried p) (sp : Word)
    (hsp_ok : SpWotsUnrankOk sp)
    (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24) :
    ∀ (rem l remPos : Nat) (cur : Node × Node) (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 37 →
      s.pc = AutoLayout.VR_PC_ver_ht_loop →
      s.getReg .x2 = sp →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      ChildAt s cur → HtInvFrom l p s →
      -- Tail7: against `verifyHtLoop7`.
      SimRun verifyImage s (Tail7.verifyHtLoop7 p rem remPos cur) (htLoopMaxSteps rem l)
        (fun t res cost =>
          MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
          cost.steps ≤ htLoopMaxSteps rem l ∧ cost.cycles ≤ htLoopMaxCycles rem l ∧
          match res with
          | none => t.pc = AutoLayout.VR_PC_ver_fail
          | some topRoot => t.pc = TP 357 ∧ HoutAt t topRoot) := by
  have hsubDw : CodeAt verifyImage (TP 322) vrBlkHtDw :=
    CodeAt.sub codeAt_verifyTop 322 1 (by rw [verifyTopCode_len]; decide)
  have hsubChk : CodeAt verifyImage (TP 324) vrBlkHtChk :=
    CodeAt.sub codeAt_verifyTop 324 1 (by rw [verifyTopCode_len]; decide)
  have hsubUnrPre : CodeAt verifyImage (TP 341) vrBlkHtUnrPre :=
    CodeAt.sub codeAt_verifyTop 341 3 (by rw [verifyTopCode_len]; decide)
  have hsubPreA : CodeAt verifyImage (TP 345) vrBlkHtPreA :=
    CodeAt.sub codeAt_verifyTop 345 3 (by rw [verifyTopCode_len]; decide)
  have hsubPreB : CodeAt verifyImage (TP 348) vrBlkHtPreB :=
    CodeAt.sub codeAt_verifyTop 348 4 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (TP 353) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 353 4 (by rw [verifyTopCode_len]; decide)
  have hsp_al : sp.toNat % 8 = 0 := hsp_ok.2.2
  have hsp_lo : 0x6000 ≤ sp.toNat := by have := hsp_ok.1; omega
  have hsp_lo_vt : 0x5d000 + 32 ≤ sp.toNat := by have := hsp_ok.1; omega
  have hsp_lo_unr : 0x5d000 + 96 ≤ sp.toNat := by have := hsp_ok.1; omega
  have hsp_hi : sp.toNat ≤ MEMORY_BYTES := by have := hsp_ok.2.1; unfold SEL_LO MEMORY_BYTES at *; omega
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro l remPos cur s _ hlrem hremPos hpc hs2 hs3 hs4 hC hinv
    have hlD : l < D_LAYERS := by omega
    have hl4 : l < 4 := by unfold D_LAYERS at hlD; exact hlD
    have hldef : D_LAYERS - (rem' + 1) = l := by omega
    have hpc271 : s.pc = TP 271 := hpc
    obtain ⟨s4, hst4, hpc4, hIn4, hVal4, h5_4, h12_4, hs4_8, hs4_18, hs4_19, hs4_20, hs4_21,
      hs4_26, hregs4, hmem4⟩ :=
      htPre_spec p l remPos cur s hl4 hlD hremPos (hctrs ⟨l, hlD⟩) hpc271 hs3 hs4 hC hinv
    have hinv4 : HtInvFrom l p s4 := hinv.of_memEqOutside hmem4 htSafe_hbuf
    have hs4_2 : s4.getReg .x2 = sp := (hregs4 .x2 (by decide)).trans hs2
    have hs4_3 : s4.getReg .x3 = BitVec.ofNat 64 l := (hregs4 .x3 (by decide)).trans hs3
    have hfetch4 : fetch verifyImage s4 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_verifyTop 321 _ rfl s4 hpc4, decode_ecall]
    have hHashRun : SimRun verifyImage s (hQuery (wireHWots l (remPos / 2 ^ htHeight l)
        (remPos % 2 ^ htHeight l) (p.ctrsHt ⟨l, hlD⟩) cur.1 cur.2)) 51
        (fun u ans c => u = writeHash s4 ans ∧
          c = ⟨51, 50 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
      have hQ := SimRun.of_hash hfetch4 h5_4 hVal4 hIn4
      refine (SimRun.steps_then hst4 hQ).conseq (by decide) ?_
      rintro u ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
      refine ⟨rfl, ?_⟩
      simp only [ExecCost.add, blocks_wireHWots, Nat.mul_one]
    have hhl_ge : 1 ≤ htHeight l := by interval_cases l <;> decide
    have hhl_lt : htHeight l < 32 := by interval_cases l <;> decide
    have hleaf_lt : remPos % 2 ^ htHeight l < 4096 :=
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (by interval_cases l <;> decide)
    have hob : (13 + htOthBase l) + htL l ≤ N_NARR := by interval_cases l <;> decide
    have hab : (141 + htAuthBase l) + htHeight l ≤ N_NARR := by interval_cases l <;> decide
    have hab_lt : 141 + htAuthBase l < N_NARR := by omega
    have hw1 : 1 ≤ htW l := by interval_cases l <;> decide
    -- Unfold one iteration of `verifyHtLoop7` (Tail7)
    unfold Tail7.verifyHtLoop7; dsimp only
    simp only [hldef]
    let Ptail : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
      MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
      c.steps ≤ htLoopMaxSteps (rem' + 1) l - 51 ∧
      c.cycles ≤ htLoopMaxCycles (rem' + 1) l - (50 + ORACLE_QUERY_RISCV_CYCLES) ∧
      match res with
      | none => t.pc = AutoLayout.VR_PC_ver_fail
      | some topRoot => t.pc = TP 357 ∧ HoutAt t topRoot
    refine (SimRun.bind hHashRun (m₂ := htLoopMaxSteps (rem' + 1) l - 51) (P₂ := fun _ _ _ => Ptail)
      (fun u wAns _ ⟨huEq, _⟩ _ => by
        subst huEq
        set u := writeHash s4 wAns with huDef
        have hpcU : u.pc = TP 322 := by rw [huDef, writeHash_pc, hpc4]; decide
        have hregsU : ∀ r, u.getReg r = s4.getReg r := fun r => by
          rw [huDef, writeHash_getReg]
        have hmemU : MemEqOutside [(0x1200, 0x1220)] s4 u := by
          apply writeHash_memEqOutside s4 wAns
          intro k hk addr haddr
          rw [h12_4]
          have ha := haddr (0x1200, 0x1220) List.mem_cons_self
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide
        have hinvU : HtInvFrom l p u := hinv4.of_memEqOutside hmemU htSafe_hout
        have hmem_s_u : MemEqOutside (verHtMem sp) s u := by
          have h4' := MemEqOutside.mono hmem4 (cover_hbuf sp)
          have hu' : MemEqOutside (verHtMem sp) s4 u := MemEqOutside.mono hmemU (cover_one (by simp [verHtMem]))
          intro a ha; rw [hu' a ha, h4' a ha]
        -- [322] addi a0, gp, 0
        have hst5 : Steps verifyImage u 1 1 _ := symRun_reloc vrSymHtDw vrIndepHtDw hsubDw u hpcU trivial
        set s5 := vrSymHtDw.res.st.toState u (vrSymHtDw.res.pc.eval u + (TP 322 - 0x1000#64)) with hs5d
        have hpc5 : s5.pc = TP 323 := by simp only [hs5d, SymState.toState_pc, vrSymHtDw.res, E.eval]; decide
        have hregs5 : RegsPreserved [.x10] u s5 := SymState.regsPreserved vrPresHtDw u _
        have hmem5 : ∀ a, s5.getMem a = u.getMem a := SymState.memEq_of_nil vrMemNilHtDw u _
        have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 l := by
          simp only [hs5d, SymState.toState_getReg, vrSymHtDw.res, RegFile.get, E.eval, BinOp.eval, hregsU, hs4_3, BitVec.add_zero]
        -- [323] call check_hwots_carry
        have hstJ1 := vrCallChc s5 hpc5
        set s6 := (s5.setReg .x1 (TP 324)).setPC AutoLayout.VR_PC_check_hwots_carry with hs6d
        have hregsJ1 : RegsPreserved [.x1] s5 s6 :=
          (setReg_regsPreserved (by decide) s5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hmem6 : ∀ a, s6.getMem a = u.getMem a := fun a => by
          rw [hs6d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5]
        have hs6_10 : s6.getReg .x10 = BitVec.ofNat 64 l := (hregsJ1 .x10 (by decide)).trans hs5_10
        have hs6_ra : s6.getReg .x1 = TP 324 := by
          rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        have h6ht : HtParamsTableAt s6 :=
          htParams_of_memEqOutside (ranges := []) hinvU.2.1 (fun a _ => hmem6 a) (by intro _ h; cases h)
        have hwh := writeHash_getMem_words s4 wAns
        rw [h12_4] at hwh
        have h6m0 : s6.getMem ADDR_HOUT = wAns.extractLsb' 0 64 := (hmem6 _).trans hwh.1
        have h6m1 : s6.getMem (ADDR_HOUT + 8#64) = wAns.extractLsb' 64 64 := (hmem6 _).trans hwh.2.1
        have h6m2 : s6.getMem (ADDR_HOUT + 16#64) = wAns.extractLsb' 128 64 := (hmem6 _).trans hwh.2.2.1
        obtain ⟨kChc, cChc, s7, hkChc, hcChc, hstChc, hpc7, hs7_10, hs7_ok, hregs7, hmem7⟩ :=
          checkHwotsCarry_spec codeAt_checkHwotsCarry_verify l hl4 wAns s6 rfl hs6_10 h6ht h6m0 h6m1 h6m2
        have hpc7' : s7.pc = TP 324 := by rw [hpc7, hs6_ra]; decide
        have hmem7u : ∀ a, s7.getMem a = u.getMem a := fun a => (hmem7 a).trans (hmem6 a)
        -- [324] beqz a0, ver_fail
        have hst8 : Steps verifyImage s7 1 1 _ := symRun_reloc vrSymHtChk vrIndepHtChk hsubChk s7 hpc7' trivial
        set s8 := vrSymHtChk.res.st.toState s7 (vrSymHtChk.res.pc.eval s7 + (TP 324 - 0x1000#64)) with hs8d
        have hregs8 : RegsPreserved [] s7 s8 := SymState.regsPreserved vrPresHtChk s7 _
        have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil vrMemNilHtChk s7 _
        have hmem8u : ∀ a, s8.getMem a = u.getMem a := fun a => (hmem8 a).trans (hmem7u a)
        have hChcAll : Steps verifyImage u (1 + 1 + kChc + 1) (1 + 1 + cChc + 1) s8 :=
          Steps.of_eq (((hst5.trans hstJ1).trans hstChc).trans hst8) rfl rfl
        have hregs_u8 : RegsPreserved (.x1 :: checkHwotsCarryClob) u s8 := by
          refine RegsPreserved.trans_same ?_ (hregs8.mono (by decide))
          refine RegsPreserved.trans_same ?_ (hregs7.mono (by decide))
          exact RegsPreserved.trans_same (hregs5.mono (by decide)) (hregsJ1.mono (by decide))
        have hinv8 : HtInvFrom l p s8 := hinvU.of_memEq hmem8u
        -- Branch on `hwotsCarryOk l wAns`
        by_cases hok : hwotsCarryOk l wAns
        · -- Accepted `H_wots`
          have hdw : decodeHWotsCarry l wAns =
              some (unrankWots l (hWotsX136 wAns % N_HTX l), (hWotsX136 wAns / N_HTX l) % htCarryT l) := by
            unfold decodeHWotsCarry
            exact if_pos hok
          rw [hdw]; dsimp only
          set rank := hWotsX136 wAns % N_HTX l
          set carry := (hWotsX136 wAns / N_HTX l) % htCarryT l
          set vHt := unrankWots l rank
          have hrank_lt : rank < N_HTX l := Nat.mod_lt _ (by interval_cases l <;> decide)
          have hcarry_lt : carry < htCarryT l := Nat.mod_lt _ (htCarryT_pos l)
          have hkChc' : kChc ≤ 44 := by simpa [hok] using hkChc
          have hcChc' : cChc ≤ 62 := by simpa [hok] using hcChc
          obtain ⟨hs7_11, hs7_12, hs7_13⟩ := hs7_ok hok
          have hs7_10' : s7.getReg .x10 = 1#64 := by simpa [hok] using hs7_10
          have hpc8 : s8.pc = TP 325 := by
            simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, hs7_10']; decide
          have hs8_11 : s8.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) :=
            (hregs8 .x11 (by decide)).trans hs7_11
          have hs8_12 : s8.getReg .x12 = BitVec.ofNat 64 carry :=
            (hregs8 .x12 (by decide)).trans hs7_12
          have hs8_13 : s8.getReg .x13 = BitVec.ofNat 64 (rank / 2 ^ 64) :=
            (hregs8 .x13 (by decide)).trans hs7_13
          have hs8_8 : s8.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) := by
            rw [hregs_u8 .x8 (by decide), hregsU, hs4_8]
          have hs8_26 : s8.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
            rw [hregs_u8 .x26 (by decide), hregsU, hs4_26]
          have hs8_3 : s8.getReg .x3 = BitVec.ofNat 64 l := by
            rw [hregs_u8 .x3 (by decide), hregsU, hs4_3]
          have hs8_2 : s8.getReg .x2 = sp := by
            rw [hregs_u8 .x2 (by decide), hregsU, hs4_2]
          -- [325..340] `htCarrySplice_spec`
          have hnav8 : NarrAtVerPost38 s8 (141 + htAuthBase l) ((htAuthOf p l).getD 0 0) := by
            have hhead : (htAuthOf p l).getD 0 0 = BgsTree.narrNodeOf p (141 + htAuthBase l) := by
              rw [htAuthOf_head p hl4]
              unfold BgsTree.narrNodeOf
              have h1 : ¬ (141 + htAuthBase l < 12) := by omega
              have h2 : 141 + htAuthBase l ≠ 12 := by omega
              have h3 : ¬ (141 + htAuthBase l < 141) := by omega
              have h4 : 141 + htAuthBase l < 181 := by unfold N_NARR at hab_lt; omega
              simp [h1, h2, h3, h4]
            rw [hhead]
            exact hinv8.1 (141 + htAuthBase l) hab_lt (fun l' hl' => htAuthBase_ne_of_lt hl4 hl')
          have hCarrySpec := htCarrySplice_spec l hl4 ((htAuthOf p l).getD 0 0) carry
            (hauth0 l hl4) hcarry_lt s8 hpc8 hs8_12 hs8_8 hs8_26 hinv8.2.1 hnav8
          cases hrec : auth0Reconstruct l ((htAuthOf p l).getD 0 0) carry with
          | none =>
            rw [hrec] at hCarrySpec; dsimp only at hCarrySpec
            obtain ⟨s9f, hstCf, hpc9f, hrCf, hmCf⟩ := hCarrySpec
            have hAllF : Steps verifyImage u (1 + 1 + kChc + 1 + 17) (1 + 1 + cChc + 1 + 20) s9f :=
              Steps.of_eq (hChcAll.trans hstCf) rfl rfl
            refine (SimRun.of_steps_val none hAllF).conseq (m₂ := htLoopMaxSteps (rem' + 1) l - 51)
              (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
            rintro t res c ⟨rfl, rfl, rfl⟩ _
            refine ⟨fun a ha => by rw [hmCf a, hmem8u a, hmem_s_u a ha],
              by rw [hrCf .x2 (by decide), hs8_2],
              by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega,
              by simp only [htLoopMaxCycles, ORACLE_QUERY_RISCV_CYCLES]
                 have := htLayerMaxCycles_ge l; omega,
              hpc9f⟩
          | some auth0 =>
            rw [hrec] at hCarrySpec; dsimp only at hCarrySpec
            obtain ⟨s9c, hstC, hpc9c, h9cAuth0, hs9c_22, hs9c_23, hrC, hmC⟩ := hCarrySpec
            have hmem9c_out : MemEqOutside [(0x3000, 0x46a0)] s8 s9c := by
              intro a ha
              have h1 := ha (0x3000, 0x46a0) (by simp)
              have hne : ∀ k < 32, a ≠ narrW (141 + htAuthBase l) k := fun k hk heq => by
                rw [heq, narrW_toNat hab_lt hk] at h1; unfold N_NARR at hab_lt; omega
              exact hmC a (hne 0 (by decide)) (hne 8 (by decide)) (hne 16 (by decide))
            have hpar9c : HtParamsTableAt s9c :=
              htParams_of_memEqOutside hinv8.2.1 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; decide)
            have hctr9c : CtrsHtAt p s9c :=
              ctrsHt_of_memEqOutside hinv8.2.2.1 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; decide)
            have hdp0_9c : WotsDpTableAt 0 s9c :=
              WotsDpTableAt.of_memEqOutside hinv8.2.2.2.1 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; unfold wotsGrpDpBase wotsGrpEnd; decide)
            have hdp1_9c : WotsDpTableAt 1 s9c :=
              WotsDpTableAt.of_memEqOutside hinv8.2.2.2.2 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; unfold wotsGrpDpBase wotsGrpEnd; decide)
            have hnarr9c_from : NarrSigFrom (l + 1) s9c p := by
              intro i hi hne
              have hneL : i ≠ 141 + htAuthBase l := hne l (by omega)
              have hnePrev : ∀ l' < l, i ≠ 141 + htAuthBase l' := fun l' hl' => hne l' (by omega)
              have hprev := hinv8.1 i hi hnePrev
              have hneqW : ∀ k < 32, ∀ k' < 32, narrW i k ≠ narrW (141 + htAuthBase l) k' := fun k hk k' hk' heq => by
                have := congrArg BitVec.toNat heq
                rw [narrW_toNat hi hk, narrW_toNat hab_lt hk'] at this; omega
              have hget : ∀ k < 32, s9c.getMem (narrW i k) = s8.getMem (narrW i k) := fun k hk =>
                hmC (narrW i k) (hneqW k hk 0 (by decide)) (hneqW k hk 8 (by decide)) (hneqW k hk 16 (by decide))
              unfold NarrAtVerPost38 at hprev ⊢
              by_cases hi180 : i = 180
              · subst hi180
                simp only [↓reduceIte] at hprev ⊢
                exact ⟨(hget 0 (by decide)).trans hprev.1, (hget 8 (by decide)).trans hprev.2.1,
                  (hget 16 (by decide)).trans hprev.2.2⟩
              · rw [if_neg hi180] at hprev ⊢
                unfold NarrAtVer at hprev ⊢
                cases hc : narrCarryLayer i <;> simp only [hc, hi180, ↓reduceIte] at hprev ⊢
                · exact ⟨(hget 0 (by decide)).trans hprev.1, (hget 8 (by decide)).trans hprev.2.1,
                    (hget 16 (by decide)).trans hprev.2.2⟩
                · exact ⟨(hget 0 (by decide)).trans hprev.1, (hget 8 (by decide)).trans hprev.2.1,
                    (hget 16 (by decide)).trans hprev.2.2⟩
            have hinv9c : HtInvFrom (l + 1) p s9c := ⟨hnarr9c_from, hpar9c, hctr9c, hdp0_9c, hdp1_9c⟩
            have hs9c_3 : s9c.getReg .x3 = BitVec.ofNat 64 l := (hrC .x3 (by decide)).trans hs8_3
            have hs9c_2 : s9c.getReg .x2 = sp := (hrC .x2 (by decide)).trans hs8_2
            have hs9c_22' : s9c.getReg .x22 = BitVec.ofNat 64 (rank % 2 ^ 64) := hs9c_22.trans hs8_11
            have hs9c_23' : s9c.getReg .x23 = BitVec.ofNat 64 (rank / 2 ^ 64) := hs9c_23.trans hs8_13
            -- [341..343] a0 = gp, a1 = s6 (rank_lo), a2 = s7 (rank_hi)
            have hstUnrPre : Steps verifyImage s9c 3 3 _ :=
              symRun_reloc vrSymHtUnrPre vrIndepHtUnrPre hsubUnrPre s9c hpc9c trivial
            set s9u := vrSymHtUnrPre.res.st.toState s9c (vrSymHtUnrPre.res.pc.eval s9c + (TP 341 - 0x1000#64)) with hs9ud
            have hpc9u : s9u.pc = TP 344 := by
              simp only [hs9ud, SymState.toState_pc, vrSymHtUnrPre.res, E.eval]; decide
            have hregs9u : RegsPreserved [.x10, .x11, .x12] s9c s9u := SymState.regsPreserved vrPresHtUnrPre s9c _
            have hmem9u : ∀ a, s9u.getMem a = s9c.getMem a := SymState.memEq_of_nil vrMemNilHtUnrPre s9c _
            have hs9u_10 : s9u.getReg .x10 = BitVec.ofNat 64 l := by
              simp only [hs9ud, SymState.toState_getReg, vrSymHtUnrPre.res, RegFile.get, E.eval, BinOp.eval, hs9c_3, BitVec.add_zero]
            have hs9u_11 : s9u.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) := by
              simp only [hs9ud, SymState.toState_getReg, vrSymHtUnrPre.res, RegFile.get, E.eval, BinOp.eval, hs9c_22', BitVec.add_zero]
            have hs9u_12 : s9u.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) := by
              simp only [hs9ud, SymState.toState_getReg, vrSymHtUnrPre.res, RegFile.get, E.eval, BinOp.eval, hs9c_23', BitVec.add_zero]
            -- [344] call wots_unrank
            have hstJUnr := vrCallUnr s9u hpc9u
            set s9j := (s9u.setReg .x1 (TP 345)).setPC AutoLayout.VR_PC_wots_unrank with hs9jd
            have hregsJUnr : RegsPreserved [.x1] s9u s9j :=
              (setReg_regsPreserved (by decide) s9u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
            have hmem9j : ∀ a, s9j.getMem a = s9c.getMem a := fun a => by
              rw [hs9jd, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem9u]
            have hinv9j : HtInvFrom (l + 1) p s9j := hinv9c.of_memEq hmem9j
            have hs9j_2 : s9j.getReg .x2 = sp :=
              (hregsJUnr .x2 (by decide)).trans ((hregs9u .x2 (by decide)).trans hs9c_2)
            have hs9j_ra : s9j.getReg .x1 = TP 345 := by
              rw [hs9jd, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
            have hpar9jl := hinv9j.2.1 l hl4
            dsimp only at hpar9jl
            obtain ⟨_, _, _, _, hmNlo, hmNhi, _, _, _, _, _, _, _, _, _, _⟩ := hpar9jl
            obtain ⟨kUnr, cUnr, s9w, hkUnr, hcUnr, hstUnr, hpc9w, hs9w_10, hregs9w, hmem9w, h9wDig⟩ :=
              wotsUnrank_spec_verify l rank hl4 hrank_lt s9j rfl (wotsDp_of_htInv hinv9j)
                (by rw [hs9j_2]; exact hsp_ok) hmNlo hmNhi
                ((hregsJUnr .x10 (by decide)).trans hs9u_10)
                ((hregsJUnr .x11 (by decide)).trans hs9u_11)
                ((hregsJUnr .x12 (by decide)).trans hs9u_12)
            rw [hs9j_2] at hmem9w
            have hpc9w' : s9w.pc = TP 345 := by rw [hpc9w, hs9j_ra]; decide
            have hinv9w : HtInvFrom (l + 1) p s9w := hinv9j.of_memEqOutside hmem9w (htSafe_unr hsp_lo_unr)
            -- [345..347] store step1Idx (a0) to 0x1380 (`ADDR_CTRS + 48`)
            have hoblA : vrSymHtPreA.res.obligs s9w := by
              simp only [Result.obligs, vrSymHtPreA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
            have hstPA : Steps verifyImage s9w 3 3 _ :=
              symRun_reloc vrSymHtPreA vrIndepHtPreA hsubPreA s9w hpc9w' hoblA
            set s9a := vrSymHtPreA.res.st.toState s9w (vrSymHtPreA.res.pc.eval s9w + (TP 345 - 0x1000#64)) with hs9ad
            have hpc9a : s9a.pc = TP 348 := by
              simp only [hs9ad, SymState.toState_pc, vrSymHtPreA.res, E.eval]; decide
            have hregs9a : RegsPreserved [.x5] s9w s9a := SymState.regsPreserved vrPresHtPreA s9w _
            have hmem9a : MemEqOutside [(0x1380, 0x1388)] s9w s9a := by
              apply SymState.memEqOutside
              intro kv hkv a ha
              have ha' := ha (0x1380, 0x1388) List.mem_cons_self
              simp only [vrSymHtPreA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
              subst hkv; intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide
            have hs9a_ctr : s9a.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l vHt) := by
              simp only [hs9ad, SymState.toState_getMem, vrSymHtPreA.res, memEval, Addr.eval, E.eval, BinOp.eval, hs9w_10]
              rw [if_pos (by decide)]
            have hinv9a : HtInvFrom (l + 1) p s9a := hinv9w.of_memEqOutside hmem9a htSafe_preA
            -- [348..351] s1 = gp, s8 = L, s9 = w - 1
            have hs9a_26 : s9a.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
              rw [hregs9a .x26 (by decide), hregs9w .x26 (by decide), hregsJUnr .x26 (by decide),
                hregs9u .x26 (by decide), hrC .x26 (by decide), hs8_26]
            have hs9a_3 : s9a.getReg .x3 = BitVec.ofNat 64 l := by
              rw [hregs9a .x3 (by decide), hregs9w .x3 (by decide), hregsJUnr .x3 (by decide),
                hregs9u .x3 (by decide), hs9c_3]
            have hparl := hinv9a.2.1 l hl4
            dsimp only at hparl
            obtain ⟨_, hpL, hpW, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hparl
            have hoblB : vrSymHtPreB.res.obligs s9a := by
              simp only [Result.obligs, vrSymHtPreB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9a_26]
              interval_cases l <;> decide
            have hstPB : Steps verifyImage s9a 4 4 _ := symRun_reloc vrSymHtPreB vrIndepHtPreB hsubPreB s9a hpc9a hoblB
            set s10 := vrSymHtPreB.res.st.toState s9a (vrSymHtPreB.res.pc.eval s9a + (TP 348 - 0x1000#64)) with hs10d
            have hpc10 : s10.pc = TP 352 := by
              simp only [hs10d, SymState.toState_pc, vrSymHtPreB.res, E.eval]; decide
            have hregs10 : RegsPreserved [.x9, .x24, .x25] s9a s10 := SymState.regsPreserved vrPresHtPreB s9a _
            have hmem10 : ∀ a, s10.getMem a = s9a.getMem a := SymState.memEq_of_nil vrMemNilHtPreB s9a _
            have hs10_9 : s10.getReg .x9 = BitVec.ofNat 64 l := by
              simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, hs9a_3]
            have hs10_24 : s10.getReg .x24 = BitVec.ofNat 64 (htL l) := by
              simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9a_26]
              exact hpL
            have hs10_25 : s10.getReg .x25 = BitVec.ofNat 64 (htW l - 1) := by
              simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9a_26]
              rw [hpW]
              have h := bv_ofNat_add_neg1 (n := htW l - 1) (by interval_cases l <;> decide)
              rwa [Nat.sub_add_cancel hw1] at h
            -- [352] call verify_tail (Tail7; the parent called ht_ver_tree)
            have hstJ2 := vrCallVt s10 hpc10
            set s11 := (s10.setReg .x1 (TP 353)).setPC AutoLayout.VR_PC_verify_tail with hs11d
            have hm11 : ∀ a, s11.getMem a = s9a.getMem a := fun a => by
              rw [hs11d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem10]
            have hinv11 : HtInvFrom (l + 1) p s11 := hinv9a.of_memEq hm11
            let allClob : List Reg :=
              .x1 :: .x5 :: .x9 :: .x24 :: .x25 :: (wotsUnrankClob ++ htCarrySpliceClob ++ checkHwotsCarryClob)
            have hregs_u11 : RegsPreserved allClob u s11 := by
              have hregsJ2 : RegsPreserved [.x1] s10 s11 :=
                (setReg_regsPreserved (by decide) s10 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
              refine RegsPreserved.trans_same ?_ (hregsJ2.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregs10.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregs9a.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregs9w.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregsJUnr.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hregs9u.mono (by decide))
              refine RegsPreserved.trans_same ?_ (hrC.mono (by decide))
              exact hregs_u8.mono (by decide)
            have hr11 : ∀ r, r ∉ allClob → s11.getReg r = s4.getReg r :=
              fun r hr => by rw [hregs_u11 r hr, hregsU]
            have hs11_r : ∀ r, r ≠ .x1 → s11.getReg r = s10.getReg r := fun r hr => by
              rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
            have hs11_ra : s11.getReg .x1 = TP 353 := by
              rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
            have hvalidW : wotsValid l vHt := (unrankWots_validX hrank_lt).1
            have hsumV : (∑ i ∈ Finset.range (htL l), htVf vHt i) = htV l := htVf_sum hvalidW
            have hL24 : htL l ≤ 24 := by interval_cases l <;> decide
            have hdig11 : ∀ ci < htL l,
                (s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf vHt ci := fun ci hci => by
              have hgb : s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) =
                  s9w.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
                have haddr_lt : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat < 0x1380 := by
                  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add]
                  have h1 : (alignToDword (BitVec.ofNat 64 (0x1300 + ci))).toNat ≤ (BitVec.ofNat 64 (0x1300 + ci)).toNat := by
                    unfold alignToDword; simp [BitVec.toNat_and]; exact Nat.and_le_left
                  rw [bv_ofNat_toNat_small (by omega)] at h1
                  omega
                unfold MachineState.getByte
                rw [hm11, hmem9a _ (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact Or.inl haddr_lt)]
              rw [hgb, h9wDig ci hci]
              have hv_lt : (vHt ⟨ci, by omega⟩).val < 256 := by have := (vHt ⟨ci, by omega⟩).isLt; omega
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt]; unfold htVf; simp [show ci < 24 by omega]
            have hctr11 : s11.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l vHt) := by
              rw [hm11]; exact hs9a_ctr
            have hmem_s9c_s11_narr : ∀ a : Word, 0x3000 ≤ a.toNat → a.toNat < 0x46a0 →
                s11.getMem a = s9c.getMem a := fun a hlo hhi => by
              rw [hm11, hmem9a a (fun r hr => by simp at hr; subst hr; omega),
                hmem9w a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> omega), hmem9j a]
            let auth := auth0 :: (htAuthOf p l).tail
            have hauthLen : auth.length = htHeight l := by
              have h0 := length_htAuthOf p l
              simp only [auth, List.length_cons, List.length_tail, h0]; omega
            -- Tail7: the call at word 352 runs `verify_tail` (`vw_spec`), entered with `ra = TP 353`.
            have hvt := vw_spec l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l)
              (13 + htOthBase l) (141 + htAuthBase l) (step1Idx l vHt) (htVf vHt)
              (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) auth
              hl4 (Nat.mod_lt _ (Nat.two_pow_pos _)) (length_reconstructWotsChains l vHt _ (length_htOthersOf p l))
              hauthLen hob hab (step1Idx_lt l vHt) (fun ci hci => htVf_le hvalidW ci hci)
              s11 rfl (by rw [hs11_ra]; decide) (by rw [hr11 .x3 (by decide), hs4_3])
              (by rw [hr11 .x8 (by decide), hs4_8])
              (by rw [hs11_r .x9 (by decide), hs10_9])
              (by rw [hr11 .x18 (by decide), hs4_18])
              (by rw [hr11 .x19 (by decide), hs4_19])
              (by rw [hr11 .x20 (by decide), hs4_20])
              (by rw [hr11 .x21 (by decide), hs4_21])
              (by rw [hs11_r .x24 (by decide), hs10_24])
              (by rw [hs11_r .x25 (by decide), hs10_25])
              (by rw [hr11 .x2 (by decide), hs4_2]; exact hsp_al)
              (by rw [hr11 .x2 (by decide), hs4_2]; exact hsp_lo)
              (by rw [hr11 .x2 (by decide), hs4_2]; exact hsp_hi)
              hctr11 hdig11
              (fun i hi => by
                have hL := length_reconstructWotsChains l vHt (htStep1Of p l) (length_htOthersOf p l)
                have hiL : i < htL l := by omega
                rw [narr_reconstruct_getElem p hl4 vHt i hi]
                have hv1 := hinv11.1 _ (chainIdxNat_lt hl4 hiL hob)
                  (fun l' hl' => chain_slot_ne_auth hl4 (by omega) hiL (step1Idx_lt l vHt))
                unfold NarrAtVerPost38 at hv1
                rw [if_neg (chain_slot_ne_180 hl4 hiL (step1Idx_lt l vHt))] at hv1
                unfold NarrAtVer at hv1
                rw [chain_slot_nonCarried hl4 hiL (step1Idx_lt l vHt),
                  if_neg (chain_slot_ne_180 hl4 hiL (step1Idx_lt l vHt))] at hv1
                exact hv1)
              (fun i hi => by
                cases i with
                | zero =>
                  simp only [auth, Nat.add_zero, List.getElem_cons_zero]
                  have hm0 := hmem_s9c_s11_narr (narrW (141 + htAuthBase l) 0)
                    (by rw [narrW_toNat hab_lt (by decide)]; omega)
                    (by rw [narrW_toNat hab_lt (by decide)]; unfold N_NARR at hab_lt; omega)
                  have hm8 := hmem_s9c_s11_narr (narrW (141 + htAuthBase l) 8)
                    (by rw [narrW_toNat hab_lt (by decide)]; omega)
                    (by rw [narrW_toNat hab_lt (by decide)]; unfold N_NARR at hab_lt; omega)
                  have hm16 := hmem_s9c_s11_narr (narrW (141 + htAuthBase l) 16)
                    (by rw [narrW_toNat hab_lt (by decide)]; omega)
                    (by rw [narrW_toNat hab_lt (by decide)]; unfold N_NARR at hab_lt; omega)
                  exact ⟨hm0.trans h9cAuth0.1, hm8.trans h9cAuth0.2.1, hm16.trans h9cAuth0.2.2⟩
                | succ j =>
                  have hj1 : j + 1 < htHeight l := by omega
                  have hget : auth[j + 1] = (htAuthOf p l)[j + 1]'(by rw [length_htAuthOf]; exact hj1) := by
                    simp only [auth, List.getElem_cons_succ, List.getElem_tail]
                  rw [hget, narr_htAuth_getElem p hl4 (j + 1) (by rw [length_htAuthOf]; exact hj1)]
                  have hv1 := hinv11.1 (141 + htAuthBase l + (j + 1)) (by omega) (fun l' hl' => by
                    by_cases he : l' = l
                    · subst he; exact htAuth_slot_ne_head (by omega)
                    · exact htAuth_slot_ne_prev hl4 (by omega) hj1)
                  exact narrAt_of_post38_htAuth hl4 (by omega) hj1 hv1)
            rw [hsumV] at hvt
            have hPrep : Steps verifyImage u
                (1 + 1 + kChc + 1 + 30 + 3 + 1 + kUnr + 3 + 4 + 1)
                (1 + 1 + cChc + 1 + 33 + 3 + 1 + cUnr + 3 + 4 + 1) s11 :=
              Steps.of_eq (((((((hChcAll.trans hstC).trans hstUnrPre).trans hstJUnr).trans hstUnr).trans hstPA).trans hstPB).trans hstJ2)
                (by omega) (by omega)
            have hVtRun := SimRun.steps_then hPrep hvt
            have hmem_s_s11 : MemEqOutside (verHtMem sp) s s11 := by
              have h9c : MemEqOutside (verHtMem sp) s8 s9c := MemEqOutside.mono hmem9c_out (cover_one (by simp [verHtMem]))
              have h9w : MemEqOutside (verHtMem sp) s9j s9w := MemEqOutside.mono hmem9w (cover_unr sp)
              have h9a : MemEqOutside (verHtMem sp) s9w s9a := MemEqOutside.mono hmem9a (cover_one (by simp [verHtMem]))
              intro a ha
              rw [hm11, h9a a ha, h9w a ha, hmem9j a, h9c a ha, hmem8u a, hmem_s_u a ha]
            let PhtTail : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
              MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
              c.steps ≤ 4 + htLoopMaxSteps rem' (l + 1) ∧
              c.cycles ≤ 4 + htLoopMaxCycles rem' (l + 1) ∧
              match res with
              | none => t.pc = AutoLayout.VR_PC_ver_fail
              | some topRoot => t.pc = TP 357 ∧ HoutAt t topRoot
            have heqIde : (verifyLeafM l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htVf vHt)
                  (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) >>= fun leafAns =>
                  if htMerged l then
                    authClimbM l (remPos / 2 ^ htHeight l) 0 (remPos % 2 ^ htHeight l)
                      (auth.take (htHeight l - 1)) leafAns >>= fun top =>
                    Tail7.verifyHtLoop7 p rem' (remPos / 2 ^ htHeight l)
                      (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                        (auth.getD (htHeight l - 1) 0))
                  else
                    Tail7.topClimb7 l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) auth leafAns >>= fun top =>
                    pure (some top)) =
                (vwM l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l)
                  (htVf vHt) (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) auth >>=
                fun top => if htMerged l then
                    Tail7.verifyHtLoop7 p rem' (remPos / 2 ^ htHeight l)
                      (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                        (auth.getD (htHeight l - 1) 0))
                  else pure (some top)) := by
              by_cases hl3 : l = 3
              · subst hl3
                unfold vwM
                rw [if_pos rfl]
                simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte, bind_assoc]
              · have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
                unfold vwM
                rw [if_neg hl3, verTreeM_merged hl3]
                simp only [hm, ↓reduceIte, bind_assoc]
            dsimp only
            rw [heqIde]
            refine (SimRun.bind hVtRun (m₂ := 4 + htLoopMaxSteps rem' (l + 1)) (P₂ := fun _ _ _ => PhtTail)
              (fun s12 top _ ⟨_, ⟨hpc12, hH12, hCh12, hregs12, hmem12, _, _⟩, _, _⟩ _ => by
                have hpc12' : s12.pc = TP 353 := by rw [hpc12]; decide
                have hs11_2 : s11.getReg .x2 = sp := by rw [hr11 .x2 (by decide), hs4_2]
                rw [hs11_2] at hmem12
                have hinv12 : HtInvFrom (l + 1) p s12 := hinv11.of_memEqOutside hmem12 (htSafe_vt hsp_lo_vt)
                -- [353..356] tp = s2, gp++, blt gp, 4
                have hstPost : Steps verifyImage s12 4 4 _ :=
                  symRun_reloc vrSymHtPost vrIndepHtPost hsubPost s12 hpc12' trivial
                set s13 := vrSymHtPost.res.st.toState s12 (vrSymHtPost.res.pc.eval s12 + (TP 353 - 0x1000#64))
                  with hs13d
                have hregs13 : RegsPreserved [.x3, .x4, .x5] s12 s13 := SymState.regsPreserved vrPresHtPost s12 _
                have hmem13 : ∀ a, s13.getMem a = s12.getMem a := SymState.memEq_of_nil vrMemNilHtPost s12 _
                have hs12_3 : s12.getReg .x3 = BitVec.ofNat 64 l := by
                  rw [hregs12 .x3 (by decide), hr11 .x3 (by decide), hs4_3]
                have hs12_18 : s12.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
                  rw [hregs12 .x18 (by decide), hr11 .x18 (by decide), hs4_18]
                have hs13_2 : s13.getReg .x2 = sp := by
                  rw [hregs13 .x2 (by decide), hregs12 .x2 (by decide), hs11_2]
                have hs13_3 : s13.getReg .x3 = BitVec.ofNat 64 (l + 1) := by
                  simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hs12_3]
                  rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
                have hs13_4 : s13.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
                  simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hs12_18]
                have hmem_s_s13 : MemEqOutside (verHtMem sp) s s13 := by
                  have h12 : MemEqOutside (verHtMem sp) s11 s12 := MemEqOutside.mono hmem12 (cover_vt sp)
                  intro a ha; rw [hmem13, h12 a ha, hmem_s_s11 a ha]
                cases rem' with
                | zero =>
                  have hl3 : l = 3 := by unfold D_LAYERS at hlrem; omega
                  subst hl3
                  simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte]
                  have hpc13 : s13.pc = TP 357 := by
                    simp only [hs13d, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval, hs12_3]
                    decide
                  refine (SimRun.of_steps_val (some top) hstPost).conseq (m₂ := 4 + htLoopMaxSteps 0 4)
                    (by simp [htLoopMaxSteps]) ?_
                  rintro t res c ⟨rfl, rfl, rfl⟩ _
                  refine ⟨hmem_s_s13, hs13_2, by simp [htLoopMaxSteps], by simp [htLoopMaxCycles], hpc13, ?_⟩
                  have hH12' : HoutAt s12 top := hH12
                  exact ⟨by rw [hmem13]; exact hH12'.1, by rw [hmem13]; exact hH12'.2.1,
                    by rw [hmem13]; exact hH12'.2.2.1, by rw [hmem13]; exact hH12'.2.2.2⟩
                | succ rem'' =>
                  have hlt3 : l < 3 := by unfold D_LAYERS at hlrem; omega
                  have hne3 : l ≠ 3 := by omega
                  have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
                  simp only [hm, ↓reduceIte]
                  have hC13 : ChildAt s13 (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                      (auth.getD (htHeight l - 1) 0)) := ChildAt.of_memEq hmem13 (hCh12 hne3)
                  have hlt4 : l + 1 < 4 := by omega
                  have hslt : BitVec.slt (BitVec.ofNat 64 l + 1#64) 4#64 = true := by
                    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
                      show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
                      bv_ofNat_slt_small (a := l + 1) (b := 4) (by omega) (by decide)]
                    simp [hlt4]
                  have hpc13 : s13.pc = AutoLayout.VR_PC_ver_ht_loop := by
                    simp only [hs13d, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                      hs12_3, hslt, ↓reduceIte]
                    decide
                  have htree_lt : remPos / 2 ^ htHeight l < 2 ^ 37 :=
                    lt_of_le_of_lt (Nat.div_le_self _ _) hremPos
                  have hrec := ih (l + 1) (remPos / 2 ^ htHeight l) _ s13 (by omega) (by omega)
                    htree_lt hpc13 hs13_2 hs13_3 hs13_4 hC13 (hinv12.of_memEq hmem13)
                  refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 4 + htLoopMaxSteps (rem'' + 1) (l + 1))
                    le_rfl ?_
                  rintro t res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
                  refine ⟨fun a ha => by rw [hmemT a ha, hmem_s_s13 a ha], hspT,
                    by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
              (m₂ := htLoopMaxSteps (rem' + 1) l - 51)
              (by simp only [htLoopMaxSteps]; unfold htLayerMaxSteps; omega) ?_
            rintro t res c ⟨s12, nextRoot, cVt, cTail, ⟨cV, ⟨_, _, _, _, _, hstV, hcyV⟩, _, rfl⟩, _,
              ⟨hmemT, hspT, hstT, hcyT, hmatch⟩, _, rfl⟩ _
            refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
            · simp only [ExecCost.add, htLoopMaxSteps] at *; unfold htLayerMaxSteps; omega
            · simp only [ExecCost.add, htLoopMaxCycles, ORACLE_QUERY_RISCV_CYCLES] at *
              unfold htLayerMaxCycles; omega
        · -- Rejected `H_wots`
          have hdw : decodeHWotsCarry l wAns = none := by
            unfold decodeHWotsCarry
            exact if_neg hok
          rw [hdw]; dsimp only
          have hkChc' : kChc ≤ 33 := by simpa [hok] using hkChc
          have hcChc' : cChc ≤ 48 := by simpa [hok] using hcChc
          have hs7_10' : s7.getReg .x10 = 0#64 := by simpa [hok] using hs7_10
          have hpc8 : s8.pc = AutoLayout.VR_PC_ver_fail := by
            simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, hs7_10']; decide
          refine (SimRun.of_steps_val none hChcAll).conseq (m₂ := htLoopMaxSteps (rem' + 1) l - 51)
            (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨fun a ha => by rw [hmem8u a, hmem_s_u a ha],
            by rw [hregs_u8 .x2 (by decide), hregsU, hs4_2],
            by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega,
            by simp only [htLoopMaxCycles, ORACLE_QUERY_RISCV_CYCLES]
               have := htLayerMaxCycles_ge l; omega,
            hpc8⟩)).conseq
        (m₂ := htLoopMaxSteps (rem' + 1) l) (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
    rintro t res cost ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
      ⟨hmemT, hspT, hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
    · simp only [ExecCost.add, htLoopMaxSteps] at *; have := htLayerMaxSteps_ge l; omega
    · simp only [ExecCost.add, htLoopMaxCycles, ORACLE_QUERY_RISCV_CYCLES] at *
      have := htLayerMaxCycles_ge l; omega

/-- Exact values of the HT-loop bounds for the full `d = 4` loop.
    Tail7: `+9` steps and cycles against the parent's `76,153` / `330,549` (`+3` on each merged layer). -/
theorem htLoopMax_four : htLoopMaxSteps 4 0 = 76162 ∧ htLoopMaxCycles 4 0 = 330558 := by decide

/-- **HT phase entry** (`_start` word `270` = `vu_done`, `li gp, 0`, then `ver_ht_loop`): simulates
    `Scheme.verifyHtLoop p D_LAYERS pos cur` (`cur` = the merged forest root's children at `CHILD`). -/
theorem verHt_spec (p : ParsedSig) (hauth0 : Auth0Carried p) (sp : Word)
    (hsp_ok : SpWotsUnrankOk sp)
    (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24)
    (pos : Nat) (cur : Node × Node) (s : MachineState) (hpos : pos < 2 ^ 37)
    (hpc : s.pc = TP 270)
    (hsp : s.getReg .x2 = sp) (hs4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hC : ChildAt s cur) (hinv : HtInv p s) :
    -- Tail7: against `verifyHtLoop7`.
    SimRun verifyImage s (Tail7.verifyHtLoop7 p D_LAYERS pos cur) (1 + htLoopMaxSteps 4 0)
      (fun t res cost =>
        MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
        cost.steps ≤ 1 + htLoopMaxSteps 4 0 ∧ cost.cycles ≤ 1 + htLoopMaxCycles 4 0 ∧
        match res with
        | none => t.pc = AutoLayout.VR_PC_ver_fail
        | some topRoot => t.pc = TP 357 ∧ HoutAt t topRoot) := by
  have hsubInit : CodeAt verifyImage (TP 270) vrBlkHtInit :=
    CodeAt.sub codeAt_verifyTop 270 1 (by rw [verifyTopCode_len]; decide)
  have hst0 : Steps verifyImage s 1 1 _ := symRun_reloc vrSymHtInit vrIndepHtInit hsubInit s hpc trivial
  set s1 := vrSymHtInit.res.st.toState s (vrSymHtInit.res.pc.eval s + (TP 270 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = AutoLayout.VR_PC_ver_ht_loop := by
    simp only [hs1d, SymState.toState_pc, vrSymHtInit.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x3] s s1 := SymState.regsPreserved vrPresHtInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtInit s _
  have hs1_3 : s1.getReg .x3 = BitVec.ofNat 64 0 := by simp [hs1d, vrSymHtInit.res, RegFile.get, E.eval]
  have hloop := verHtLoop_spec p hauth0 sp hsp_ok hctrs 4 0 pos cur s1 (by omega) (by decide) hpos
    hpc1 (by rw [hregs1 .x2 (by decide), hsp]) hs1_3 (by rw [hregs1 .x4 (by decide), hs4])
    (ChildAt.of_memEq hmem1 hC) (hinv.toFrom0.of_memEq hmem1)
  refine (SimRun.steps_then hst0 hloop).conseq le_rfl ?_
  rintro t res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
  exact ⟨fun a ha => by rw [hmemT a ha, hmem1], hspT, by simp [ExecCost.add]; omega,
    by simp [ExecCost.add]; omega, hmatch⟩

end ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
