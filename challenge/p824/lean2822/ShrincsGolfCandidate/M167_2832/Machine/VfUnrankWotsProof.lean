import ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsBs
import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsSb
import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsLeft
import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsRight

/-!
# `M167_2832` Complete `CODE_unrank_wots_mitm` Specification (`VfUnrankWotsProof.lean`)

Composes `VfUnrankWotsBs`, `VfUnrankWotsSb`, `VfUnrankWotsLeft`, `VfUnrankWotsRight`, and
`LeafMathSpecs.divmod128_64_spec` to prove `unrankWotsMitm_spec`:
- Matches `WotsCode.unrankWots ly rk` and `WotsCode.step1Idx ly (unrankWots ly rk)` bit-for-bit.
- Preserves all callee-saved registers (`sp`, `s0..s11`) via `RegsPreserved callerClob`.
- Writes ONLY `[(0x1260, 0x1318), (sp.toNat - 112, sp.toNat)]`.
- Sharp cycle bounds: `≤ 8,400` cycles for Shape A (`ly ∈ {0, 1, 3}`), `≤ 33,100` for Shape B (`ly = 2`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
open ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsBs
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsSb
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsLeft
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsRight

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def uwmSave     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 0   14
private def uwmLoadMeta : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 14  13
private def uwmSaInit   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 27  3
private def uwmSaDone0  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 46  17
private def uwmSaDoneC0 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 63  10
private def uwmSbInit   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 73  9
private def uwmMidL     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 125 7
private def uwmMidR     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 170 4
private def uwmRestore  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 227 14

shrincs_block uwmSymSave     := symRun {} uwmSave     0x1000#64 20
shrincs_block uwmSymLoadMeta := symRun {} uwmLoadMeta 0x1000#64 16
shrincs_block uwmSymSaInit   := symRun {} uwmSaInit   0x1000#64 6
shrincs_block uwmSymSaDone0  := symRun {} uwmSaDone0  0x1000#64 22
shrincs_block uwmSymSaDoneC0 := symRun {} uwmSaDoneC0 0x1000#64 14
shrincs_block uwmSymSbInit   := symRun {} uwmSbInit   0x1000#64 12
shrincs_block uwmSymMidL     := symRun {} uwmMidL     0x1000#64 10
shrincs_block uwmSymMidR     := symRun {} uwmMidR     0x1000#64 6
shrincs_block uwmSymRestore  := symRun {} uwmRestore  0x1000#64 20

private theorem uwmIndepSave     : allPcIndep uwmSave     = true := rfl
private theorem uwmIndepLoadMeta : allPcIndep uwmLoadMeta = true := rfl
private theorem uwmIndepSaInit   : allPcIndep uwmSaInit   = true := rfl
private theorem uwmIndepSaDone0  : allPcIndep uwmSaDone0  = true := rfl
private theorem uwmIndepSaDoneC0 : allPcIndep uwmSaDoneC0 = true := rfl
private theorem uwmIndepSbInit   : allPcIndep uwmSbInit   = true := rfl
private theorem uwmIndepMidL     : allPcIndep uwmMidL     = true := rfl
private theorem uwmIndepMidR     : allPcIndep uwmMidR     = true := rfl
private theorem uwmIndepRestore  : allPcIndep uwmRestore  = true := rfl

private theorem uwmMemLoadMeta : uwmSymLoadMeta.res.st.mem = [] := rfl
private theorem uwmMemSaInit   : uwmSymSaInit.res.st.mem   = [] := rfl
private theorem uwmMemSaDone0  : uwmSymSaDone0.res.st.mem  = [] := rfl
private theorem uwmMemSaDoneC0 : uwmSymSaDoneC0.res.st.mem = [] := rfl
private theorem uwmMemSbInit   : uwmSymSbInit.res.st.mem   = [] := rfl
private theorem uwmMemMidL     : uwmSymMidL.res.st.mem     = [] := rfl
private theorem uwmMemMidR     : uwmSymMidR.res.st.mem     = [] := rfl
private theorem uwmMemRestore  : uwmSymRestore.res.st.mem  = [] := rfl

private theorem uwm_jal_dm128 : CODE_unrank_wots_mitm[124]? = some (0x961ff0ef#32) := by decide
private theorem decode_jal_dm128 : decodeInstruction (0x961ff0ef#32) = some (.base (.JAL .x1 0x1ff960#21)) := rfl
private theorem uwm_ret_insn  : CODE_unrank_wots_mitm[241]? = some (0x00008067#32) := by decide

private theorem wotsNat_listToWotsDigits {u : List Nat} (hlen : u.length ≤ 22) (hlt : ∀ x ∈ u, x < 64)
    {c : Nat} (hc : c < u.length) :
    wotsNat (listToWotsDigits u) c = u.getD c 0 := by
  unfold wotsNat listToWotsDigits
  rw [dif_pos (by omega)]
  have hget : u.getD c 0 = u[c] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  have hx64 : u.getD c 0 < 64 := by rw [hget]; exact hlt u[c] (List.getElem_mem hc)
  dsimp only
  rw [dif_pos hx64]

private theorem cumAVal_even (k : Nat) : cumAVal (2 * k) = mitmPref 43 41 11 11 418 k := by
  unfold cumAVal
  rw [Nat.mul_mod_right, if_pos rfl, Nat.add_zero, Nat.mul_div_right _ (by decide : 0 < 2)]

private theorem cumAVal_838_eq : cumAVal 838 = N_HTX 0 := by
  have h1 : cumAVal 838 = mitmPref 43 41 11 11 418 419 :=
    (congrArg cumAVal (by decide : 838 = 2 * 419)).trans (cumAVal_even 419)
  have htot := mitmPref_total 0
  have hW0 : htW 0 = 43 := rfl
  have hL0 : htHalfL0 0 = 11 := rfl
  have hL1 : htHalfL1 0 = 11 := rfl
  have hV0 : htV 0 = 418 := rfl
  rw [hW0, hL0, hL1, hV0] at htot
  exact h1.trans ((congrArg₂ (fun a b => mitmPref 43 a 11 11 418 b)
    (by decide : 41 = 43 - 2) (by decide : 419 = 418 + 1)).trans htot)

private def uwmSplitClob : List Reg := uwmSbClob ++ [.x30, .x31]

private theorem uwm_split_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (ly rk : Nat) (hly : ly < 4) (hrk : rk < N_HTX ly)
    (u2 : MachineState)
    (hdpA1 : Dp0InMem u2 ADDR_DP0_A 11 43 418)
    (hdpB1 : Dp0InMem u2 ADDR_DP0_B 11 53 471)
    (hcum1 : CumAInMem u2)
    (hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * (if ly = 2 then 73 else 27)))
    (hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64))
    (hu2_18 : u2.getReg .x18 = BitVec.ofNat 64 (htV ly))
    (hu2_22 : u2.getReg .x22 = BitVec.ofNat 64 (htW ly - 2))
    (s0 rem cnt0 c0 rem' rCnt : Nat)
    (hfind : mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) rk 0 = (s0, rem))
    (hcnt0 : cnt0 = mitmCnt0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) s0)
    (hc0 : c0 = if rem < cnt0 then 0 else 1)
    (hrem' : rem' = if rem < cnt0 then rem else rem - cnt0)
    (hrCnt : rCnt = dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (1 - c0) (htV ly - s0)) :
    ∃ u3 : MachineState, ∃ stS cycS : Nat,
      stS ≤ (if ly = 2 then 15580 else 175) ∧
      cycS ≤ (if ly = 2 then 24080 else 180) ∧
      Steps image u2 stS cycS u3 ∧
      u3.pc = base + BitVec.ofNat 64 (4 * 124) ∧
      s0 ≤ htV ly ∧ rem' < 2 ^ 128 ∧ 0 < rCnt ∧
      rem' / rCnt < dpCnt (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 ∧
      u3.getReg .x23 = BitVec.ofNat 64 s0 ∧
      u3.getReg .x24 = BitVec.ofNat 64 c0 ∧
      u3.getReg .x10 = BitVec.ofNat 64 (rem' % 2 ^ 64) ∧
      u3.getReg .x11 = BitVec.ofNat 64 (rem' / 2 ^ 64) ∧
      u3.getReg .x12 = BitVec.ofNat 64 rCnt ∧
      RegsPreserved uwmSplitClob u2 u3 ∧
      (∀ a, u3.getMem a = u2.getMem a) := by
  have hN_128 : N_HTX ly < 2 ^ 128 := by rcases ly with _ | _ | _ | _ | k <;> (simp only [N_HTX]; decide)
  have hrk128 : rk < 2 ^ 128 := lt_trans hrk hN_128
  by_cases hly2 : ly = 2
  · subst hly2
    simp only [↓reduceIte, htW, htV, htHalfL0, htHalfL1, show (53 - 2 : Nat) = 51 from rfl] at hu2pc hfind hcnt0 hrCnt ⊢
    have hsubSbI : CodeAt image (base + BitVec.ofNat 64 (4 * 73)) uwmSbInit := by
      simpa [uwmSbInit] using CodeAt.sub hcode 73 9 (by decide)
    have hstSbI := symRun_reloc uwmSymSbInit uwmIndepSbInit hsubSbI u2 hu2pc
      (by simp [Result.obligs, uwmSymSbInit.res, Oblig.all])
    set v := uwmSymSbInit.res.st.toState u2 _ with hv
    have hregSbI : RegsPreserved [.x5, .x6, .x7, .x23, .x28] u2 v := SymState.regsPreserved (by decide) u2 _
    have hmemSbI : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil uwmMemSbInit u2 _
    have hdpBv : Dp0InMem v ADDR_DP0_B 11 53 471 := fun k hk =>
      ⟨fun j hj => by rw [hmemSbI]; exact (hdpB1 k hk).1 j hj,
       fun sv hsv => by rw [hmemSbI]; exact (hdpB1 k hk).2 sv hsv⟩
    obtain ⟨u3, stL, cycL, hstL_le, hcycL_le, hstL, hu3pc, hs0_le, hremLt, hrem128, hrPos,
            hu3_23, hu3_24, hu3_10, hu3_11, hu3_12, hregL, hmemL⟩ :=
      uwm_sb_loop_spec hcode 471 0 rk (by decide) (by simpa [mitmPref] using hrk) v hdpBv
        (by simp only [hv, SymState.toState_pc, uwmSymSbInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by simp [hv, uwmSymSbInit.res, RegFile.get, E.eval])
        (by simp only [hv, SymState.toState_getReg, uwmSymSbInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by simp only [hv, SymState.toState_getReg, uwmSymSbInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by simp only [hv, SymState.toState_getReg, uwmSymSbInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by simp only [hv, SymState.toState_getReg, uwmSymSbInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by rw [hregSbI .x11 (by decide), hu2_11])
        (by rw [hregSbI .x12 (by decide), hu2_12])
    rw [hfind] at hs0_le hremLt hrem128 hrPos hu3_23 hu3_24 hu3_10 hu3_11 hu3_12
    dsimp only at hs0_le hremLt hrem128 hrPos hu3_23 hu3_24 hu3_10 hu3_11 hu3_12
    rw [← hcnt0, ← hrem'] at hrem128 hu3_10 hu3_11
    rw [← hcnt0, ← hc0] at hu3_24 hrPos hu3_12
    rw [← hrCnt] at hrPos hu3_12
    have hqLt : rem' / rCnt < dpCnt 53 51 10 c0 s0 := by
      apply (Nat.div_lt_iff_lt_mul hrPos).mpr
      by_cases hlt0 : rem < cnt0
      · have hc00 : c0 = 0 := by rw [hc0, if_pos hlt0]
        have hr0 : rem' = rem := by rw [hrem', if_pos hlt0]
        rw [hc00, hr0, hrCnt, hc00, Nat.sub_zero]; exact hlt0.trans_eq hcnt0
      · have hc01 : c0 = 1 := by rw [hc0, if_neg hlt0]
        have hr1 : rem' = rem - cnt0 := by rw [hrem', if_neg hlt0]
        rw [hc01, hr1, hrCnt, hc01, Nat.sub_self]
        have hsum : mitmCnt 53 51 10 11 471 s0 = cnt0 + dpCnt 53 51 10 1 s0 * dpAtMost 53 51 11 0 (471 - s0) := by
          rw [hcnt0]; unfold mitmCnt mitmCnt1; rfl
        omega
    exact ⟨u3, 9 + stL, 9 + cycL, by omega, by omega,
      Steps.of_eq (hstSbI.trans hstL)
        (by rw [show uwmSymSbInit.res.steps = 9 from rfl])
        (by rw [show uwmSymSbInit.res.cycles = 9 from rfl]),
      hu3pc, hs0_le, hrem128, hrPos, hqLt, hu3_23, hu3_24, hu3_10, hu3_11, hu3_12,
      (hregSbI.mono (by decide)).trans (hregL.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemL, hmemSbI]⟩
  · -- Shape A (`ly ∈ {0, 1, 3}`)
    have hA_W : htW ly = 43 := by rcases ly with _ | _ | _ | _ | k <;> simp [htW] at hly hly2 ⊢
    have hA_V : htV ly = 418 := by rcases ly with _ | _ | _ | _ | k <;> simp [htV] at hly hly2 ⊢
    have hA_L0 : htHalfL0 ly = 11 := by rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL0] at hly hly2 ⊢
    have hA_L1 : htHalfL1 ly = 11 := by rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL1] at hly hly2 ⊢
    have hA_N : N_HTX ly = N_HTX 0 := by rcases ly with _ | _ | _ | _ | k <;> simp [N_HTX] at hly hly2 ⊢
    simp only [hly2, ↓reduceIte] at hu2pc ⊢
    simp only [hA_W, hA_V, hA_L0, hA_L1, show (43 - 2 : Nat) = 41 from rfl] at hu2_18 hu2_22 hfind hcnt0 hrCnt ⊢
    have hsubSaI : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) uwmSaInit := by
      simpa [uwmSaInit] using CodeAt.sub hcode 27 3 (by decide)
    have hstSaI := symRun_reloc uwmSymSaInit uwmIndepSaInit hsubSaI u2 hu2pc
      (by simp [Result.obligs, uwmSymSaInit.res, Oblig.all])
    set v1 := uwmSymSaInit.res.st.toState u2 _ with hv1
    have hregSaI : RegsPreserved [.x5, .x6, .x7] u2 v1 := SymState.regsPreserved (by decide) u2 _
    have hmemSaI : ∀ a, v1.getMem a = u2.getMem a := SymState.memEq_of_nil uwmMemSaInit u2 _
    have hcum838 : cumAVal 838 = N_HTX 0 := cumAVal_838_eq
    obtain ⟨v2, idx, stBs, cycBs, hstBs_le, hcycBs_le, hstBs, hv2pc, hidx838, hbrLo, hbrHi, hv2_5, hregBs, hmemBs⟩ :=
      uwm_bsearch_spec hcode rk hrk128 10 0 838 (by decide) le_rfl (by decide)
        (by unfold cumAVal mitmPref; simp) (by rw [hcum838, ← hA_N]; exact hrk) v1
        (fun i hi => by rw [hmemSaI, hmemSaI]; exact hcum1 i hi)
        (by simp only [hv1, SymState.toState_pc, uwmSymSaInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by simp [hv1, uwmSymSaInit.res, RegFile.get, E.eval])
        (by simp [hv1, uwmSymSaInit.res, RegFile.get, E.eval])
        (by simp [hv1, uwmSymSaInit.res, RegFile.get, E.eval])
        (by rw [hregSaI .x11 (by decide), hu2_11])
        (by rw [hregSaI .x12 (by decide), hu2_12])
    obtain ⟨hfindA, hEvA, hOddA⟩ := cumA_split_eq hidx838 hbrLo hbrHi
    have hpairEq : (s0, rem) = (idx / 2, rk - mitmPref 43 41 11 11 418 (idx / 2)) := hfind.symm.trans hfindA
    have hs0_eq : s0 = idx / 2 := congrArg Prod.fst hpairEq
    have hrem_eq : rem = rk - mitmPref 43 41 11 11 418 (idx / 2) := congrArg Prod.snd hpairEq
    have hcnt0_eq : cnt0 = mitmCnt0 43 41 11 11 418 (idx / 2) := hcnt0.trans (congrArg (mitmCnt0 43 41 11 11 418) hs0_eq)
    have hcmpA : (rem < cnt0) ↔ (rk - mitmPref 43 41 11 11 418 (idx / 2) < mitmCnt0 43 41 11 11 418 (idx / 2)) := by
      rw [hrem_eq, hcnt0_eq]
    have hc0_eq : c0 = idx % 2 := by
      rw [hc0]
      rcases (show idx % 2 = 0 ∨ idx % 2 = 1 by omega) with h | h
      · rw [if_pos (hcmpA.mpr (hEvA h).1), h]
      · rw [if_neg (mt hcmpA.mp (hOddA h).1), h]
    have hrem'_eq : rem' = rk - cumAVal idx := by
      rw [hrem']
      rcases (show idx % 2 = 0 ∨ idx % 2 = 1 by omega) with h | h
      · rw [if_pos (hcmpA.mpr (hEvA h).1), hrem_eq, (hEvA h).2]
      · rw [if_neg (mt hcmpA.mp (hOddA h).1), hrem_eq, hcnt0_eq, (hOddA h).2.1]
    have hreg_u2v2 : RegsPreserved uwmSplitClob u2 v2 :=
      (hregSaI.mono (by decide)).trans (hregBs.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hv2_7  : v2.getReg .x7  = ADDR_CUM_A := by
      rw [hregBs .x7 (by decide)]; simp [hv1, uwmSymSaInit.res, RegFile.get, E.eval]
    have hv2_11 : v2.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) := by
      rw [hregBs .x11 (by decide), hregSaI .x11 (by decide), hu2_11]
    have hv2_12 : v2.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := by
      rw [hregBs .x12 (by decide), hregSaI .x12 (by decide), hu2_12]
    have hv2_18 : v2.getReg .x18 = BitVec.ofNat 64 418 := by rw [hreg_u2v2 .x18 (by decide), hu2_18]
    have hv2_22 : v2.getReg .x22 = BitVec.ofNat 64 41 := by rw [hreg_u2v2 .x22 (by decide), hu2_22]
    have hmemv2 : ∀ a, v2.getMem a = u2.getMem a := fun a => by rw [hmemBs, hmemSaI]
    have hidx16 : BitVec.ofNat 64 idx <<< 4 = BitVec.ofNat 64 (16 * idx) := by
      rw [bv_shl_ofNat_eq idx 4 (by decide) (by omega), show idx * 2 ^ 4 = 16 * idx by omega]
    have hcum_addr : (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx)).toNat = 0x40000 + 16 * idx := by
      rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hcum_addr8 : ADDR_CUM_A + BitVec.ofNat 64 (16 * idx) + 8#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * idx + 8) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
    have hcum_addr8_toNat : (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx + 8)).toNat = 0x40000 + 16 * idx + 8 := by
      rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hs0_bv : BitVec.ofNat 64 idx >>> 1 = BitVec.ofNat 64 (idx / 2) := by
      rw [bv_shr_ofNat_eq idx 1 (by omega)]; rfl
    have hc0_bv : BitVec.ofNat 64 idx &&& 1#64 = BitVec.ofNat 64 (idx % 2) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, bv_and_mask_eq _ 1 (by decide),
        bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hs1_bv : BitVec.ofNat 64 418 - BitVec.ofNat 64 (idx / 2) = BitVec.ofNat 64 (418 - idx / 2) :=
      bv_ofNat_sub (by omega) (by decide)
    have hs1_8 : BitVec.ofNat 64 (418 - idx / 2) <<< 3 = BitVec.ofNat 64 (8 * (418 - idx / 2)) := by
      rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), show (418 - idx / 2) * 2 ^ 3 = 8 * (418 - idx / 2) by omega]
    have hdpA11_addr : BitVec.ofNat 64 (8 * (418 - idx / 2)) + (156160#64 : Word) =
        ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - idx / 2)) := by
      rw [BitVec.add_comm, show (156160#64 : Word) = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512) from rfl,
        BitVec.add_assoc, bv_ofNat_add]
    have hdpA11_toNat : (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - idx / 2))).toNat =
        0x10000 + (8192 * 11 + 512 + 8 * (418 - idx / 2)) := by
      rw [BitVec.toNat_add, show ADDR_DP0_A.toNat = 0x10000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubD0 : CodeAt image (base + BitVec.ofNat 64 (4 * 46)) uwmSaDone0 := by
      simpa [uwmSaDone0] using CodeAt.sub hcode 46 17 (by decide)
    have hoblD0 : uwmSymSaDone0.res.obligs v2 := by
      simp only [Result.obligs, uwmSymSaDone0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hv2_5, hv2_7, hv2_18, show (1#64 : Word).toNat % 64 = 1 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
        show (4#64 : Word).toNat % 64 = 4 from rfl, hs0_bv, hs1_bv, hs1_8, hidx16, hcum_addr8, hdpA11_addr,
        BitVec.add_zero, and_true]
      exact ⟨accessValid_of_nat _ 8 (by rw [hdpA11_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdpA11_toNat]; omega),
        accessValid_of_nat _ 8 (by rw [hcum_addr8_toNat]; unfold MEMORY_BYTES; omega) (by rw [hcum_addr8_toNat]; omega),
        accessValid_of_nat _ 8 (by rw [hcum_addr]; unfold MEMORY_BYTES; omega) (by rw [hcum_addr]; omega)⟩
    have hstD0 := symRun_reloc uwmSymSaDone0 uwmIndepSaDone0 hsubD0 v2 hv2pc hoblD0
    set v3 := uwmSymSaDone0.res.st.toState v2 _ with hv3
    have hregD0 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x23, .x24, .x28, .x29, .x30, .x31] v2 v3 :=
      SymState.regsPreserved (by decide) v2 _
    have hmemv3 : ∀ a, v3.getMem a = u2.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSaDone0, hmemv2]
    have hsub_rk := u128_sub_eq hbrLo hrk128
    have hcm := hcum1 idx (by omega)
    have hdp11_val : u2.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - idx / 2))) =
        BitVec.ofNat 64 (dpCnt 43 41 11 0 (418 - idx / 2)) := by
      simpa only [show 43 - 2 = 41 from rfl] using (hdpA1 11 le_rfl).2 (418 - idx / 2) (by omega)
    have hv3_23 : v3.getReg .x23 = BitVec.ofNat 64 s0 := by
      simp only [hv3, SymState.toState_getReg, uwmSymSaDone0.res, RegFile.get, E.eval, BinOp.eval,
        hv2_5, show (1#64 : Word).toNat % 64 = 1 from rfl, hs0_bv, hs0_eq]
    have hv3_24 : v3.getReg .x24 = BitVec.ofNat 64 c0 := by
      simp only [hv3, SymState.toState_getReg, uwmSymSaDone0.res, RegFile.get, E.eval, BinOp.eval,
        hv2_5, hc0_bv, hc0_eq]
    have hv3_10 : v3.getReg .x10 = BitVec.ofNat 64 (rem' % 2 ^ 64) := by
      simp only [hv3, SymState.toState_getReg, uwmSymSaDone0.res, RegFile.get, E.eval, BinOp.eval,
        hv2_5, hv2_7, hv2_11, show (4#64 : Word).toNat % 64 = 4 from rfl, hidx16, BitVec.add_zero,
        hmemv2, hcm.1, hrem'_eq]; exact hsub_rk.1
    have hv3_11 : v3.getReg .x11 = BitVec.ofNat 64 (rem' / 2 ^ 64) := by
      simp only [hv3, SymState.toState_getReg, uwmSymSaDone0.res, RegFile.get, E.eval, BinOp.eval,
        hv2_5, hv2_7, hv2_11, hv2_12, show (4#64 : Word).toNat % 64 = 4 from rfl, hidx16, hcum_addr8,
        BitVec.add_zero, hmemv2, hcm.1, hcm.2, hrem'_eq]; exact hsub_rk.2
    have hv3_12 : v3.getReg .x12 = BitVec.ofNat 64 (dpCnt 43 41 11 0 (418 - idx / 2)) := by
      simp only [hv3, SymState.toState_getReg, uwmSymSaDone0.res, RegFile.get, E.eval, BinOp.eval,
        hv2_5, hv2_18, show (1#64 : Word).toNat % 64 = 1 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
        hs0_bv, hs1_bv, hs1_8, hdpA11_addr, BitVec.add_zero, hmemv2, hdp11_val]
    have hv3_5 : v3.getReg .x5 = BitVec.ofNat 64 (418 - idx / 2) := by
      simp only [hv3, SymState.toState_getReg, uwmSymSaDone0.res, RegFile.get, E.eval, BinOp.eval,
        hv2_5, hv2_18, show (1#64 : Word).toNat % 64 = 1 from rfl, hs0_bv, hs1_bv]
    have hreg_u2v3 : RegsPreserved uwmSplitClob u2 v3 :=
      hreg_u2v2.trans (hregD0.mono (by decide)) (fun _ h => h) (fun _ h => h)
    rcases (show idx % 2 = 0 ∨ idx % 2 = 1 by omega) with hpar | hpar
    · have hrCnt_eq : rCnt = dpAtMost 43 41 11 1 (418 - idx / 2) := by
        have h1 : 1 - c0 = 1 := by rw [hc0_eq, hpar]
        have h2 : 418 - s0 = 418 - idx / 2 := by rw [hs0_eq]
        exact hrCnt.trans (congrArg₂ (dpAtMost 43 41 11) h1 h2)
      have hrem'_lt : rem' < mitmCnt0 43 41 11 11 418 (idx / 2) := by
        rw [hrem'_eq, (hEvA hpar).2]; exact (hEvA hpar).1
      have hrPos : 0 < rCnt := by
        rw [hrCnt_eq]; by_contra h0; push Not at h0
        have h1 : dpAtMost 43 41 11 1 (418 - idx / 2) = 0 := by omega
        have : mitmCnt0 43 41 11 11 418 (idx / 2) = 0 := by unfold mitmCnt0; rw [h1, mul_zero]
        omega
      have hqLt : rem' / rCnt < dpCnt 43 41 11 c0 s0 := by
        have hdp_eq : dpCnt 43 41 11 c0 s0 = dpCnt 43 41 11 0 (idx / 2) :=
          congrArg₂ (dpCnt 43 41 11) (by rw [hc0_eq, hpar]) hs0_eq
        rw [hdp_eq]
        apply (Nat.div_lt_iff_lt_mul hrPos).mpr; rw [hrCnt_eq]; exact hrem'_lt
      have hv3pc : v3.pc = base + BitVec.ofNat 64 (4 * 63) := by
        simp only [hv3, SymState.toState_pc, uwmSymSaDone0.res, E.eval, BinOp.eval, CmpOp.eval,
          hv2_5, hc0_bv, hpar, show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hdpA10_addr : ((BitVec.ofNat 64 (418 - idx / 2) - BitVec.ofNat 64 41) <<< 3) + (147968#64 : Word) =
          ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - idx / 2)) - BitVec.ofNat 64 (8 * 41) := by
        have hsh : (BitVec.ofNat 64 (418 - idx / 2) - BitVec.ofNat 64 41) <<< 3 =
            BitVec.ofNat 64 (8 * (418 - idx / 2)) - BitVec.ofNat 64 (8 * 41) := by
          have h8 : ∀ x : Word, x <<< 3 = x * 8#64 := fun x => by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul]
          rw [h8, sub_mul, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_mul, bv_ofNat_mul,
            Nat.mul_comm _ 8, Nat.mul_comm _ 8]
        rw [BitVec.add_comm, hsh, show (147968#64 : Word) = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512) from rfl,
          ← add_sub_assoc, BitVec.add_assoc, bv_ofNat_add]
      have hdpA10_toNat : (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - idx / 2)) - BitVec.ofNat 64 (8 * 41)).toNat =
          0x10000 + (8192 * 10 + 512 + 8 * (418 - idx / 2) - 8 * 41) := by
        rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega), BitVec.toNat_add,
          show ADDR_DP0_A.toNat = 0x10000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      have hsubDC0 : CodeAt image (base + BitVec.ofNat 64 (4 * 63)) uwmSaDoneC0 := by
        simpa [uwmSaDoneC0] using CodeAt.sub hcode 63 10 (by decide)
      have hoblDC0 : uwmSymSaDoneC0.res.obligs v3 := by
        simp only [Result.obligs, uwmSymSaDoneC0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hv3_5, hregD0 .x22 (by decide), hv2_22, show (3#64 : Word).toNat % 64 = 3 from rfl,
          hdpA10_addr, BitVec.add_zero, and_true]
        exact accessValid_of_nat _ 8 (by rw [hdpA10_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdpA10_toNat]; omega)
      have hstDC0 := symRun_reloc uwmSymSaDoneC0 uwmIndepSaDoneC0 hsubDC0 v3 hv3pc hoblDC0
      set u3 := uwmSymSaDoneC0.res.st.toState v3 _ with hu3
      have hregDC0 : RegsPreserved [.x5, .x6, .x7, .x12, .x28] v3 u3 := SymState.regsPreserved (by decide) v3 _
      have hdp10_sub : u2.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - idx / 2)) - BitVec.ofNat 64 (8 * 41)) =
          if 41 ≤ 418 - idx / 2 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (418 - idx / 2 - 41)) else 0#64 := by
        simpa only [show 43 - 2 = 41 from rfl] using
          Dp0InMem.getMem_sub hdpA1 (k := 10) (sv := 418 - idx / 2) (d := 41) (by decide) (by decide) (by omega)
      have hr1_mul : (if 41 ≤ 418 - idx / 2 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (418 - idx / 2 - 41)) else 0#64) * 11#64 =
          BitVec.ofNat 64 (dpCnt 43 41 11 1 (418 - idx / 2)) := by
        rw [dpCnt_one_eq_mul_zero 43 41 (by decide) 11 (418 - idx / 2) (by decide), show (11 - 1 : Nat) = 10 from rfl]
        split_ifs with h
        · rw [show (11#64 : Word) = BitVec.ofNat 64 11 from rfl, bv_ofNat_mul, Nat.mul_comm]
        · rfl
      have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 rCnt := by
        simp only [hu3, SymState.toState_getReg, uwmSymSaDoneC0.res, RegFile.get, E.eval, BinOp.eval,
          hv3_5, hv3_12, hregD0 .x22 (by decide), hv2_22, show (3#64 : Word).toNat % 64 = 3 from rfl,
          hdpA10_addr, BitVec.add_zero, hmemv3, hdp10_sub, hr1_mul]
        rw [bv_ofNat_add, hrCnt_eq]; unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte]
      exact ⟨u3, 3 + stBs + 17 + 10, 3 + cycBs + 17 + 13, by clear * - hstBs_le; omega, by clear * - hcycBs_le; omega,
        Steps.of_eq (hstSaI.trans (hstBs.trans (hstD0.trans hstDC0)))
          (by rw [show uwmSymSaInit.res.steps = 3 from rfl, show uwmSymSaDone0.res.steps = 17 from rfl,
                  show uwmSymSaDoneC0.res.steps = 10 from rfl]; omega)
          (by rw [show uwmSymSaInit.res.cycles = 3 from rfl, show uwmSymSaDone0.res.cycles = 17 from rfl,
                  show uwmSymSaDoneC0.res.cycles = 13 from rfl]; omega),
        by simp only [hu3, SymState.toState_pc, uwmSymSaDoneC0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by clear * - hs0_eq hidx838; omega,
        by clear * - hrem'_eq hrk128; omega, hrPos, hqLt,
        by rw [hregDC0 .x23 (by decide), hv3_23], by rw [hregDC0 .x24 (by decide), hv3_24],
        by rw [hregDC0 .x10 (by decide), hv3_10], by rw [hregDC0 .x11 (by decide), hv3_11], hu3_12,
        hreg_u2v3.trans (hregDC0.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil uwmMemSaDoneC0, hmemv3]⟩
    · have hrCnt_eq : rCnt = dpCnt 43 41 11 0 (418 - idx / 2) := by
        have h1 : rCnt = dpAtMost 43 41 11 0 (418 - idx / 2) :=
          hrCnt.trans (congrArg₂ (dpAtMost 43 41 11) (by rw [hc0_eq, hpar]) (by rw [hs0_eq]))
        rw [h1]; unfold dpAtMost; rfl
      have hrem'_lt : rem' < mitmCnt1 43 41 11 11 418 (idx / 2) := by
        rw [hrem'_eq, (hOddA hpar).2.1]; exact (hOddA hpar).2.2
      have hrPos : 0 < rCnt := by
        rw [hrCnt_eq]; by_contra h0; push Not at h0
        have h1 : dpCnt 43 41 11 0 (418 - idx / 2) = 0 := by omega
        have : mitmCnt1 43 41 11 11 418 (idx / 2) = 0 := by unfold mitmCnt1 dpAtMost; simp [h1]
        omega
      have hqLt : rem' / rCnt < dpCnt 43 41 11 c0 s0 := by
        have hdp_eq : dpCnt 43 41 11 c0 s0 = dpCnt 43 41 11 1 (idx / 2) :=
          congrArg₂ (dpCnt 43 41 11) (by rw [hc0_eq, hpar]) hs0_eq
        rw [hdp_eq]
        apply (Nat.div_lt_iff_lt_mul hrPos).mpr; rw [hrCnt_eq]; exact hrem'_lt
      exact ⟨v3, 3 + stBs + 17, 3 + cycBs + 17, by clear * - hstBs_le; omega, by clear * - hcycBs_le; omega,
        Steps.of_eq (hstSaI.trans (hstBs.trans hstD0))
          (by rw [show uwmSymSaInit.res.steps = 3 from rfl, show uwmSymSaDone0.res.steps = 17 from rfl]; omega)
          (by rw [show uwmSymSaInit.res.cycles = 3 from rfl, show uwmSymSaDone0.res.cycles = 17 from rfl]; omega),
        by simp only [hv3, SymState.toState_pc, uwmSymSaDone0.res, E.eval, BinOp.eval, CmpOp.eval,
             hv2_5, hc0_bv, hpar, show (BitVec.ofNat 64 1 != 0#64) = true from rfl, ↓reduceIte]
           exact bv_reloc_off base _ _ _ rfl,
        by clear * - hs0_eq hidx838; omega,
        by clear * - hrem'_eq hrk128; omega, hrPos, hqLt,
        hv3_23, hv3_24, hv3_10, hv3_11, hv3_12.trans (congrArg (BitVec.ofNat 64) hrCnt_eq.symm), hreg_u2v3, hmemv3⟩

/-- Helper for `[227..241]` stack restore + return of `CODE_unrank_wots_mitm`. -/
private theorem uwm_restore_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s u9 : MachineState)
    (hu9pc : u9.pc = base + BitVec.ofNat 64 (4 * 227))
    (hu9_sp : u9.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112))
    (hx3 : u9.getReg .x3 = s.getReg .x3) (hx4 : u9.getReg .x4 = s.getReg .x4)
    (hsaved :
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 0))  = s.getReg .x1 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 1))  = s.getReg .x8 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 2))  = s.getReg .x9 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 3))  = s.getReg .x18 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 4))  = s.getReg .x19 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 5))  = s.getReg .x20 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 6))  = s.getReg .x21 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 7))  = s.getReg .x22 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 8))  = s.getReg .x23 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 9))  = s.getReg .x24 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 10)) = s.getReg .x25 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 11)) = s.getReg .x26 ∧
      u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 12)) = s.getReg .x27)
    (hsp_eq : s.getReg .x2 = sp) :
    ∃ t : MachineState,
      Steps image u9 15 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      (∀ a, t.getMem a = u9.getMem a) := by
  have hsp_pos : ∀ k < 13, BitVec.ofNat 64 (sp.toNat - 112) + BitVec.ofNat 64 (8 * k) =
      BitVec.ofNat 64 (sp.toNat - 112 + 8 * k) := fun k _ => bv_ofNat_add _ _
  have hsp_toNat : ∀ k < 13, (BitVec.ofNat 64 (sp.toNat - 112 + 8 * k)).toNat = sp.toNat - 112 + 8 * k := fun k hk =>
    bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp_valid : ∀ k < 13, accessValid (BitVec.ofNat 64 (sp.toNat - 112 + 8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hsp_toNat k hk]; unfold MEMORY_BYTES RODATA_LO at *; omega)
      (by rw [hsp_toNat k hk]; omega)
  have hsubRes : CodeAt image (base + BitVec.ofNat 64 (4 * 227)) uwmRestore := by
    simpa [uwmRestore] using CodeAt.sub hcode 227 14 (by decide)
  have hoblRes : uwmSymRestore.res.obligs u9 := by
    have hp : ∀ (k : Nat) (off : Word), off = BitVec.ofNat 64 (8 * k) →
        BitVec.ofNat 64 (sp.toNat - 112) + off = BitVec.ofNat 64 (sp.toNat - 112 + 8 * k) :=
      fun k off ho => by rw [ho]; exact bv_ofNat_add _ _
    simp only [Result.obligs, uwmSymRestore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu9_sp, BitVec.add_zero, and_true,
      hp 1 8#64 rfl, hp 2 16#64 rfl, hp 3 24#64 rfl, hp 4 32#64 rfl, hp 5 40#64 rfl, hp 6 48#64 rfl,
      hp 7 56#64 rfl, hp 8 64#64 rfl, hp 9 72#64 rfl, hp 10 80#64 rfl, hp 11 88#64 rfl, hp 12 96#64 rfl]
    exact ⟨hsp_valid 12 (by decide), hsp_valid 11 (by decide), hsp_valid 10 (by decide),
      hsp_valid 9 (by decide), hsp_valid 8 (by decide), hsp_valid 7 (by decide),
      hsp_valid 6 (by decide), hsp_valid 5 (by decide), hsp_valid 4 (by decide),
      hsp_valid 3 (by decide), hsp_valid 2 (by decide), hsp_valid 1 (by decide),
      by simpa only [Nat.mul_zero, Nat.add_zero] using hsp_valid 0 (by decide)⟩
  have hstRes := symRun_reloc uwmSymRestore uwmIndepRestore hsubRes u9 hu9pc hoblRes
  set u10 := uwmSymRestore.res.st.toState u9 _ with hu10
  have hmemRes : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil uwmMemRestore u9 _
  have hu10pc : u10.pc = base + BitVec.ofNat 64 (4 * 241) := by
    simp only [hu10, SymState.toState_pc, uwmSymRestore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 241 uwm_ret_insn u10 hu10pc
  set t := u10.setPC (u10.getReg .x1 &&& ~~~1#64) with ht
  have hsp_back : BitVec.ofNat 64 (sp.toNat - 112) + 112#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega),
      show (112#64 : Word).toNat = 112 from rfl, Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)]; omega
  have hregRes : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u9 u10 :=
    SymState.regsPreserved (by decide) u9 _
  have hu10_1 : u10.getReg .x1 = s.getReg .x1 := by
    simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval,
      hu9_sp, BitVec.add_zero]
    simpa only [Nat.mul_zero, Nat.add_zero] using hsaved.1
  have hld : ∀ (k : Nat) (off : Word), off = BitVec.ofNat 64 (8 * k) →
      BitVec.ofNat 64 (sp.toNat - 112) + off = BitVec.ofNat 64 (sp.toNat - 112 + 8 * k) :=
    fun k off ho => by rw [ho]; exact bv_ofNat_add _ _
  refine ⟨t, Steps.of_eq (hstRes.trans hret) (by rw [show uwmSymRestore.res.steps = 14 from rfl])
      (by rw [show uwmSymRestore.res.cycles = 14 from rfl]),
    by change u10.getReg .x1 &&& ~~~1#64 = _; rw [hu10_1],
    fun r hr => by
      have hnot : r = .x0 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x8 ∨ r = .x9 ∨
          r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨
          r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 := by
        cases r <;> simp [callerClob] at hr ⊢
      rw [ht, MachineState.getReg_setPC]
      rcases hnot with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [MachineState.getReg]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hsp_back, hsp_eq]
      · rw [hregRes .x3 (by decide), hx3]
      · rw [hregRes .x4 (by decide), hx4]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 1 8#64 rfl, hsaved.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 2 16#64 rfl, hsaved.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 3 24#64 rfl, hsaved.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 4 32#64 rfl, hsaved.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 5 40#64 rfl, hsaved.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 6 48#64 rfl, hsaved.2.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 7 56#64 rfl, hsaved.2.2.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 8 64#64 rfl, hsaved.2.2.2.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 9 72#64 rfl, hsaved.2.2.2.2.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 10 80#64 rfl, hsaved.2.2.2.2.2.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 11 88#64 rfl, hsaved.2.2.2.2.2.2.2.2.2.2.2.1]
      · simp only [hu10, SymState.toState_getReg, uwmSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu9_sp, hld 12 96#64 rfl, hsaved.2.2.2.2.2.2.2.2.2.2.2.2],
    fun a => by rw [ht, MachineState.getMem_setPC, hmemRes]⟩

set_option maxHeartbeats 400000 in
/-- Complete specification of `CODE_unrank_wots_mitm` (`0x17ec`, 242 insns). -/
theorem unrankWotsMitm_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (hdm : CodeAt image (base - 0x4b0#64) CODE_divmod_128_64)
    (hbase4 : base.toNat % 4 = 0)
    (ly rk : Nat) (hly : ly < 4) (hrk : rk < N_HTX ly)
    (s : MachineState) (hpc : s.pc = base)
    (hro : RodataAt s)
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 418)
    (hdpB : Dp0InMem s ADDR_DP0_B 11 53 471)
    (hcum : CumAInMem s)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ly)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    let digs := unrankWots ly rk
    let sp := s.getReg .x2
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ (if ly = 2 then 23500 else 7200) ∧
      cyc ≤ (if ly = 2 then 33100 else 8400) ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      WotsDigsInMem t digs (htL ly) ∧
      (htL ly = 21 → t.getMem (ADDR_WOTS_DIGS + 168#64) = 0#64) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly digs) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1260, 0x1318), (sp.toNat - 112, sp.toNat)] s t := by
  intro digs sp
  have hsp_eq : s.getReg .x2 = sp := rfl
  have hsp8' : sp.toNat % 8 = 0 := hsp8
  have hspLo' : 0x50000 ≤ sp.toNat := hspLo
  have hspHi' : sp.toNat ≤ RODATA_LO := hspHi
  have hsp_neg : ∀ k < 13, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - (112 - 8 * k)) =
      BitVec.ofNat 64 (sp.toNat - 112 + 8 * k) := fun k hk => by
    rw [hsp_eq, bv_add_neg_imm (by omega), show sp.toNat - (112 - 8 * k) = sp.toNat - 112 + 8 * k by omega]
  have hsp_pos : ∀ k < 13, BitVec.ofNat 64 (sp.toNat - 112) + BitVec.ofNat 64 (8 * k) =
      BitVec.ofNat 64 (sp.toNat - 112 + 8 * k) := fun k _ => bv_ofNat_add _ _
  have hsp_toNat : ∀ k < 13, (BitVec.ofNat 64 (sp.toNat - 112 + 8 * k)).toNat = sp.toNat - 112 + 8 * k := fun k hk =>
    bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi'; omega)
  have hsp_valid : ∀ k < 13, accessValid (BitVec.ofNat 64 (sp.toNat - 112 + 8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hsp_toNat k hk]; unfold MEMORY_BYTES RODATA_LO at *; omega)
      (by rw [hsp_toNat k hk]; omega)
  have hsp_ne : ∀ j k, j < 13 → k < 13 → j ≠ k →
      BitVec.ofNat 64 (sp.toNat - 112 + 8 * j) ≠ BitVec.ofNat 64 (sp.toNat - 112 + 8 * k) := fun j k hj hk hne heq => by
    have h1 := congrArg BitVec.toNat heq; rw [hsp_toNat j hj, hsp_toNat k hk] at h1; omega
  have hneg_simp :
      s.getReg .x2 + (18446744073709551504#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 0) ∧
      s.getReg .x2 + (18446744073709551512#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 1) ∧
      s.getReg .x2 + (18446744073709551520#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 2) ∧
      s.getReg .x2 + (18446744073709551528#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 3) ∧
      s.getReg .x2 + (18446744073709551536#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 4) ∧
      s.getReg .x2 + (18446744073709551544#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 5) ∧
      s.getReg .x2 + (18446744073709551552#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 6) ∧
      s.getReg .x2 + (18446744073709551560#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 7) ∧
      s.getReg .x2 + (18446744073709551568#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 8) ∧
      s.getReg .x2 + (18446744073709551576#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 9) ∧
      s.getReg .x2 + (18446744073709551584#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 10) ∧
      s.getReg .x2 + (18446744073709551592#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 11) ∧
      s.getReg .x2 + (18446744073709551600#64 : Word) = BitVec.ofNat 64 (sp.toNat - 112 + 8 * 12) :=
    ⟨hsp_neg 0 (by decide), hsp_neg 1 (by decide), hsp_neg 2 (by decide), hsp_neg 3 (by decide),
     hsp_neg 4 (by decide), hsp_neg 5 (by decide), hsp_neg 6 (by decide), hsp_neg 7 (by decide),
     hsp_neg 8 (by decide), hsp_neg 9 (by decide), hsp_neg 10 (by decide), hsp_neg 11 (by decide),
     hsp_neg 12 (by decide)⟩
  -- Step 1: `[0..13]` save callee-saved registers to stack
  have hsubSave : CodeAt image base uwmSave := by simpa [uwmSave, sliceCode] using CodeAt.sub hcode 0 14 (by decide)
  have hoblSave : uwmSymSave.res.obligs s := by
    simp only [Result.obligs, uwmSymSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hneg_simp.1, hneg_simp.2.1, hneg_simp.2.2.1, hneg_simp.2.2.2.1, hneg_simp.2.2.2.2.1,
      hneg_simp.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.1,
      hneg_simp.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.2.1,
      hneg_simp.2.2.2.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.2.2.2, and_true]
    exact ⟨hsp_valid 12 (by decide), hsp_valid 11 (by decide), hsp_valid 10 (by decide),
      hsp_valid 9 (by decide), hsp_valid 8 (by decide), hsp_valid 7 (by decide),
      hsp_valid 6 (by decide), hsp_valid 5 (by decide), hsp_valid 4 (by decide),
      hsp_valid 3 (by decide), hsp_valid 2 (by decide), hsp_valid 1 (by decide),
      hsp_valid 0 (by decide)⟩
  have hstSave := symRun_reloc uwmSymSave uwmIndepSave hsubSave s hpc hoblSave
  set u1 := uwmSymSave.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu1, SymState.toState_pc, uwmSymSave.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregSave : RegsPreserved [.x2] s u1 := SymState.regsPreserved (by decide) s _
  have hu1_sp : u1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112) := by
    simp only [hu1, SymState.toState_getReg, uwmSymSave.res, RegFile.get, E.eval, BinOp.eval,
      hneg_simp.1, Nat.mul_zero, Nat.add_zero]
  have hmemSave : MemEqOutside [(sp.toNat - 112, sp.toNat)] s u1 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
      intro kv hkv; simp only [uwmSymSave.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval,
          hneg_simp.1, hneg_simp.2.1, hneg_simp.2.2.1, hneg_simp.2.2.2.1, hneg_simp.2.2.2.2.1,
          hneg_simp.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.1,
          hneg_simp.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.2.1,
          hneg_simp.2.2.2.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.2.2.2] at h1
        rw [hsp_toNat _ (by decide)] at h1; omega))]
  have hsaved :
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 0))  = s.getReg .x1 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 1))  = s.getReg .x8 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 2))  = s.getReg .x9 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 3))  = s.getReg .x18 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 4))  = s.getReg .x19 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 5))  = s.getReg .x20 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 6))  = s.getReg .x21 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 7))  = s.getReg .x22 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 8))  = s.getReg .x23 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 9))  = s.getReg .x24 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 10)) = s.getReg .x25 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 11)) = s.getReg .x26 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * 12)) = s.getReg .x27 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      simp only [hu1, SymState.toState_getMem, uwmSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hneg_simp.1, hneg_simp.2.1, hneg_simp.2.2.1, hneg_simp.2.2.2.1, hneg_simp.2.2.2.2.1,
        hneg_simp.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.1,
        hneg_simp.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.2.1,
        hneg_simp.2.2.2.2.2.2.2.2.2.2.2.1, hneg_simp.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
      repeat first | rw [if_pos rfl] | rw [if_pos trivial] | rw [if_neg (hsp_ne _ _ (by decide) (by decide) (by decide))])
  have hro1 : RodataAt u1 := hro.of_memEqOutside hmemSave (by intro r hr; simp at hr; subst hr; exact hspHi')
  have hdpA1 : Dp0InMem u1 ADDR_DP0_A 11 43 418 :=
    hdpA.of_memEqOutside hmemSave (by decide) (by decide) (by decide)
      (by intro r hr; simp at hr; subst hr; right; change 0x10000 + 12 * 8192 ≤ _; omega)
  have hdpB1 : Dp0InMem u1 ADDR_DP0_B 11 53 471 :=
    hdpB.of_memEqOutside hmemSave (by decide) (by decide) (by decide)
      (by intro r hr; simp at hr; subst hr; right; change 0x28000 + 12 * 8192 ≤ _; omega)
  have hcum1 : CumAInMem u1 :=
    hcum.of_memEqOutside hmemSave (by intro r hr; simp at hr; subst hr; right; change 0x43470 ≤ _; omega)
  have hdpLy_u1 : Dp0InMem u1 (htDp0Base ly) 11 (htW ly) (htV ly) := by
    rcases ly with _ | _ | _ | _ | k
    · exact hdpA1
    · exact hdpA1
    · exact hdpB1
    · exact hdpA1
    · omega
  have htbl8 : (htDp0Base ly).toNat % 8 = 0 := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htDp0Base] <;> decide
  have htblHi : (htDp0Base ly).toNat + 12 * 8192 ≤ MEMORY_BYTES := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> (simp only [htDp0Base]; decide)
  have htblLo : 0x1320 ≤ (htDp0Base ly).toNat := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> (simp only [htDp0Base]; decide)
  have hW2 : 2 ≤ htW ly := htW_ge_2 ly
  have hW54 : htW ly ≤ 54 := by clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htW]
  have hV500 : htV ly ≤ 500 := by clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htV]
  have hL0_le : htHalfL0 ly ≤ 11 := by clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL0]
  have hL1_le : htHalfL1 ly ≤ 11 := by clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL1]
  have hL0_pos : 1 ≤ htHalfL0 ly := by clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL0]
  have hL1_pos : 1 ≤ htHalfL1 ly := by clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htHalfL1]
  have hV_ly : htV ly = if ly = 2 then 471 else 418 := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htV] at hly ⊢
  have hL_eq : htL ly = if ly = 2 then 21 else 22 := by
    clear * - hly; rcases ly with _ | _ | _ | _ | k <;> simp [htL] at hly ⊢
  -- Step 2: `[14..26]` load `HT_META[ly]` and branch on `ly == 2`
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 ly := by rw [hregSave .x10 (by decide), ha0]
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) := by rw [hregSave .x11 (by decide), ha1]
  have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := by rw [hregSave .x12 (by decide), ha2]
  have hmeta := hro1.htMeta ly hly
  have hly128 : BitVec.ofNat 64 ly <<< 7 = BitVec.ofNat 64 (128 * ly) := by
    rw [bv_shl_ofNat_eq ly 7 (by decide) (by omega), show ly * 2 ^ 7 = 128 * ly by omega]
  have hmeta_fold : ∀ (c off : Word), c = DATA_BASE + off →
      BitVec.ofNat 64 (128 * ly) + c = DATA_BASE + BitVec.ofNat 64 (128 * ly) + off := fun c off hc => by
    rw [hc]; abel
  have hmf24  := hmeta_fold 16776200#64 24#64 rfl
  have hmf32  := hmeta_fold 16776208#64 32#64 rfl
  have hmf40  := hmeta_fold 16776216#64 40#64 rfl
  have hmf96  := hmeta_fold 16776272#64 96#64 rfl
  have hmf104 := hmeta_fold 16776280#64 104#64 rfl
  have hmeta_valid : ∀ off, off % 8 = 0 → off < 128 →
      accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off) 8 = true := fun off h8 hlt => by
    have h1 : DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off =
        DATA_BASE + BitVec.ofNat 64 (128 * ly + off) := by rw [BitVec.add_assoc, bv_ofNat_add]
    rw [h1]; exact accessValid_of_nat _ 8
      (by rw [rodata_addr_toNat _ (by omega)]; unfold MEMORY_BYTES RODATA_LO; omega)
      (by rw [rodata_addr_toNat _ (by omega)]; unfold RODATA_LO; omega)
  have hsubMeta : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) uwmLoadMeta := by
    simpa [uwmLoadMeta] using CodeAt.sub hcode 14 13 (by decide)
  have hoblMeta : uwmSymLoadMeta.res.obligs u1 := by
    simp only [Result.obligs, uwmSymLoadMeta.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128,
      hmf24, hmf32, hmf40, hmf96, hmf104, and_true]
    exact ⟨hmeta_valid 104 (by decide) (by decide), hmeta_valid 96 (by decide) (by decide),
      hmeta_valid 40 (by decide) (by decide), hmeta_valid 32 (by decide) (by decide),
      hmeta_valid 24 (by decide) (by decide)⟩
  have hstMeta := symRun_reloc uwmSymLoadMeta uwmIndepLoadMeta hsubMeta u1 hu1pc hoblMeta
  set u2 := uwmSymLoadMeta.res.st.toState u1 _ with hu2
  have hregMeta : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22] u1 u2 :=
    SymState.regsPreserved (by decide) u1 _
  have hmemMeta : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil uwmMemLoadMeta u1 _
  have hu2_8  : u2.getReg .x8  = BitVec.ofNat 64 (htL ly) := by
    simp only [hu2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128, hmf24]; exact hmeta.2.2.2.1
  have hu2_9  : u2.getReg .x9  = BitVec.ofNat 64 (htW ly) := by
    simp only [hu2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128, hmf32]; exact hmeta.2.2.2.2.1
  have hu2_18 : u2.getReg .x18 = BitVec.ofNat 64 (htV ly) := by
    simp only [hu2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128, hmf40]; exact hmeta.2.2.2.2.2.1
  have hu2_19 : u2.getReg .x19 = htDp0Base ly := by
    simp only [hu2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128, hmf96]; exact hmeta.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 (htHalfL0 ly) := by
    simp only [hu2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128, hmf104]; exact hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 (htHalfL1 ly) := by
    simp only [hu2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128, hmf24, hmf104,
      hmeta.2.2.2.1, hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hadd := htL_eq_half_add ly; have hL22 := htL_le_22 ly
    rw [bv_ofNat_sub (by omega) (by omega), show htL ly - htHalfL0 ly = htHalfL1 ly by omega]
  have hu2_22 : u2.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) := by
    simp only [hu2, SymState.toState_getReg, uwmSymLoadMeta.res, RegFile.get, E.eval, BinOp.eval,
      hu1_10, show (7#64 : Word).toNat % 64 = 7 from rfl, hly128, hmf32, hmeta.2.2.2.2.1,
      show (18446744073709551614#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 2) from rfl]
    have hW2 := htW_ge_2 ly; have hW64 := htW_le_64 ly
    rw [bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * (if ly = 2 then 73 else 27)) := by
    by_cases h2 : ly = 2
    · subst h2
      simp only [↓reduceIte, hu2, SymState.toState_pc, uwmSymLoadMeta.res, E.eval, CmpOp.eval, hu1_10,
        show BitVec.ofNat 64 2 = 2#64 from rfl, beq_self_eq_true]
      exact bv_reloc_off base _ _ _ rfl
    · have hne2 : (BitVec.ofNat 64 ly == 2#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h; have h1 := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1; omega
      simp only [h2, ↓reduceIte, hu2, SymState.toState_pc, uwmSymLoadMeta.res, E.eval, CmpOp.eval, hu1_10,
        hne2, Bool.false_eq_true]
      exact bv_reloc_off base _ _ _ rfl
  -- Step 3: Split search (Shape A vs Shape B) reaching `[124]`
  set res := mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) rk 0
  set s0 := res.1
  set rem := res.2
  set cnt0 := mitmCnt0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) s0
  set c0 := if rem < cnt0 then 0 else 1
  set rem' := if rem < cnt0 then rem else rem - cnt0
  set rCnt := dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (1 - c0) (htV ly - s0)
  obtain ⟨u3, stS, cycS, hstS_le, hcycS_le, hstS, hu3pc, hs0_le, hrem128, hrPos, hqLt,
          hu3_23, hu3_24, hu3_10, hu3_11, hu3_12, hregS, hmemS'⟩ :=
    uwm_split_spec hcode ly rk hly hrk u2
      (fun k hk => ⟨fun j hj => by rw [hmemMeta]; exact (hdpA1 k hk).1 j hj,
        fun sv hsv => by rw [hmemMeta]; exact (hdpA1 k hk).2 sv hsv⟩)
      (fun k hk => ⟨fun j hj => by rw [hmemMeta]; exact (hdpB1 k hk).1 j hj,
        fun sv hsv => by rw [hmemMeta]; exact (hdpB1 k hk).2 sv hsv⟩)
      (fun i hi => by rw [hmemMeta, hmemMeta]; exact hcum1 i hi)
      hu2pc (by rw [hregMeta .x11 (by decide), hu1_11]) (by rw [hregMeta .x12 (by decide), hu1_12]) hu2_18 hu2_22
      s0 rem cnt0 c0 rem' rCnt (Prod.eta _).symm rfl rfl rfl rfl
  have hmemS : ∀ a, u3.getMem a = u1.getMem a := fun a => by rw [hmemS', hmemMeta]
  have hreg_u1u3 : RegsPreserved (uwmSplitClob ++ [.x8, .x9, .x18, .x19, .x20, .x21, .x22]) u1 u3 :=
    (hregMeta.mono (by decide)).trans (hregS.mono (by decide)) (fun _ h => h) (fun _ h => h)
  -- Step 4: `[124]` `jal divmod_128_64`
  have hf_jal : fetch image u3 = some (.base (.JAL .x1 0x1ff960#21)) := by
    rw [CodeAt.fetch_at hcode 124 _ uwm_jal_dm128 u3 hu3pc, decode_jal_dm128]
  have hjal := Steps.of_jal_ra hf_jal
  set u3j := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 0x1ff960#21) with hu3j
  have hu3j_pc : u3j.pc = base - 0x4b0#64 := by
    change u3.pc + signExtend21 0x1ff960#21 = base - 0x4b0#64
    rw [hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 124) + signExtend21 0x1ff960#21 = -0x4b0#64 by decide,
      ← sub_eq_add_neg]
  have hrCnt63 : rCnt < 2 ^ 63 := dpAtMost_lt_2p63 (htW ly) (htHalfL1 ly) (1 - c0) (htV ly - s0)
    hW2 hW54 hL1_le
  obtain ⟨u4, stDm, cycDm, hstDm_le, hcycDm_le, hstDm, hu4pc, hu4_10, hu4_11, hu4_12, hregDm, hmemDm⟩ :=
    divmod128_64_spec hdm u3j hu3j_pc (BitVec.ofNat 64 (rem' % 2 ^ 64)) (BitVec.ofNat 64 (rem' / 2 ^ 64)) rCnt
      hrPos hrCnt63 (by rw [hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_10])
      (by rw [hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_11])
      (by rw [hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_12])
  have hV_eq : (BitVec.ofNat 64 (rem' % 2 ^ 64)).toNat + (BitVec.ofNat 64 (rem' / 2 ^ 64)).toNat * 2 ^ 64 = rem' := by
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity)),
      bv_ofNat_toNat_of_lt (Nat.div_lt_of_lt_mul (by omega)), Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  rw [hV_eq] at hu4_10 hu4_11 hu4_12
  have hq64 : rem' / rCnt < 2 ^ 64 := by
    have hc01 : c0 ≤ 1 := by dsimp only [c0]; split_ifs <;> decide
    have hq' : rem' / rCnt < dpCnt (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 := hqLt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc01 with h | h
    · rw [h] at hq'; exact lt_trans hq' (lt_trans (dpCnt_zero_lt_2p63 _ _ _ hW2 hW54 hL0_le) (by decide))
    · rw [h] at hq'; exact lt_trans hq' (lt_trans (dpCnt_one_lt_2p63 _ _ _ hW2 hW54 hL0_le) (by decide))
  rw [Nat.mod_eq_of_lt hq64] at hu4_10
  have hu4pc' : u4.pc = base + BitVec.ofNat 64 (4 * 125) := by
    rw [hu4pc, hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3pc,
      BitVec.add_assoc, show BitVec.ofNat 64 (4 * 124) + 4#64 = BitVec.ofNat 64 (4 * 125) by decide]
    apply BitVec.eq_of_toNat_eq
    have hev : (base + BitVec.ofNat 64 (4 * 125)).toNat % 2 = 0 := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega
    rw [BitVec.toNat_and, show (~~~1#64 : Word).toNat = 2 ^ 64 - 2 from rfl]
    have hlt := (base + BitVec.ofNat 64 (4 * 125)).isLt
    have hbit : ∀ n < 2 ^ 64, n % 2 = 0 → n &&& (2 ^ 64 - 2) = n := fun n hn h0 => by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and]
      by_cases hi : i < 64
      · by_cases hi0 : i = 0
        · subst hi0; simp [Nat.testBit_zero, h0]
        · have hmask : (2 ^ 64 - 2 : Nat).testBit i = true := by
            have h64 : (2 ^ 64 - 2 : Nat) = ((2 ^ 63 - 1) <<< 1) := by decide
            rw [h64, Nat.testBit_shiftLeft]
            simp only [show 1 ≤ i by omega, decide_true, Bool.true_and]
            have : (2 ^ 63 - 1 : Nat) = 2 ^ 63 - 1 := rfl
            rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
          rw [hmask, Bool.and_true]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))),
            Bool.false_and]
    exact hbit _ hlt hev
  have hreg_u2u4 : RegsPreserved (uwmSplitClob ++ [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]) u2 u4 :=
    fun r hr => by
      have h1 : u4.getReg r = u3j.getReg r :=
        RegsPreserved.mono (c₂ := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31])
          hregDm (by decide) r (by intro h; apply hr; simp only [List.mem_append]; right; exact h)
      have h2 : u3j.getReg r = u3.getReg r := by
        rw [hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro heq; subst heq; apply hr; decide)]
      exact h1.trans (h2.trans (hregS r (by intro h; apply hr; simp only [List.mem_append]; left; exact h)))
  have hmemu4 : ∀ a, u4.getMem a = u1.getMem a := fun a => by
    rw [hmemDm, hu3j, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemS]
  have hu4_sp : u4.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112) := by
    rw [hreg_u2u4 .x2 (by decide), hregMeta .x2 (by decide), hu1_sp]
  have hu4_8  : u4.getReg .x8  = BitVec.ofNat 64 (htL ly) := by rw [hreg_u2u4 .x8 (by decide), hu2_8]
  have hu4_18 : u4.getReg .x18 = BitVec.ofNat 64 (htV ly) := by rw [hreg_u2u4 .x18 (by decide), hu2_18]
  have hu4_19 : u4.getReg .x19 = htDp0Base ly := by rw [hreg_u2u4 .x19 (by decide), hu2_19]
  have hu4_20 : u4.getReg .x20 = BitVec.ofNat 64 (htHalfL0 ly) := by rw [hreg_u2u4 .x20 (by decide), hu2_20]
  have hu4_21 : u4.getReg .x21 = BitVec.ofNat 64 (htHalfL1 ly) := by rw [hreg_u2u4 .x21 (by decide), hu2_21]
  have hu4_22 : u4.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) := by rw [hreg_u2u4 .x22 (by decide), hu2_22]
  have hu4_23 : u4.getReg .x23 = BitVec.ofNat 64 s0 := by
    rw [hregDm .x23 (by decide), hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_23]
  have hu4_24 : u4.getReg .x24 = BitVec.ofNat 64 c0 := by
    rw [hregDm .x24 (by decide), hu3j, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_24]
  -- Step 5: `[125..131]` `uwmMidL`
  have hsubML : CodeAt image (base + BitVec.ofNat 64 (4 * 125)) uwmMidL := by
    simpa [uwmMidL] using CodeAt.sub hcode 125 7 (by decide)
  have hstML := symRun_reloc uwmSymMidL uwmIndepMidL hsubML u4 hu4pc'
    (by simp [Result.obligs, uwmSymMidL.res, Oblig.all])
  set u5 := uwmSymMidL.res.st.toState u4 _ with hu5
  have hregML : RegsPreserved [.x10, .x11, .x12, .x25, .x26, .x27] u4 u5 := SymState.regsPreserved (by decide) u4 _
  have hmemu5 : ∀ a, u5.getMem a = u1.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemMidL, hmemu4]
  -- Active DP0 table for `ly`
  have hdpLy_u5 : Dp0InMem u5 (htDp0Base ly) 11 (htW ly) (htV ly) :=
    fun k hk => ⟨fun j hj => by rw [hmemu5]; exact (hdpLy_u1 k hk).1 j hj,
      fun sv hsv => by rw [hmemu5]; exact (hdpLy_u1 k hk).2 sv hsv⟩
  have hc0_le : c0 ≤ 1 := by dsimp only [c0]; split_ifs <;> decide
  -- Step 6: `[132..169]` left half unrank (`uwm_L_loop_spec`)
  have hL0_eq : htHalfL0 ly - 1 + 1 = htHalfL0 ly := by omega
  obtain ⟨u6, stL, cycL, hstL_le, hcycL_le, hstL, hu6pc, hu6_digs, hregL, hmemL⟩ :=
    uwm_L_loop_spec hcode htbl8 htblHi htblLo le_rfl hL0_le hW2 hW54 hV500
      (htHalfL0 ly - 1) 0 c0 s0 (rem' / rCnt) (by omega) hc0_le hs0_le (by rwa [hL0_eq]) u5 hdpLy_u5
      (by simp only [hu5, SymState.toState_pc, uwmSymMidL.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval, hu4_23, BitVec.add_zero])
      (by simp only [hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval, hu4_24, BitVec.add_zero])
      (by simp [hu5, uwmSymMidL.res, RegFile.get, E.eval])
      (by rw [hregML .x19 (by decide), hu4_19])
      (by rw [hregML .x20 (by decide), hu4_20])
      (by rw [hregML .x22 (by decide), hu4_22])
      (by simp only [hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval, hu4_10, BitVec.add_zero])
      (by simp only [hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval])
  -- Step 7: `[170..173]` `uwmMidR`
  have hsubMR : CodeAt image (base + BitVec.ofNat 64 (4 * 170)) uwmMidR := by
    simpa [uwmMidR] using CodeAt.sub hcode 170 4 (by decide)
  have hstMR := symRun_reloc uwmSymMidR uwmIndepMidR hsubMR u6 hu6pc
    (by simp [Result.obligs, uwmSymMidR.res, Oblig.all])
  set u7 := uwmSymMidR.res.st.toState u6 _ with hu7
  have hregMR : RegsPreserved [.x5, .x10, .x11, .x12] u6 u7 := SymState.regsPreserved (by decide) u6 _
  have hmemMR : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil uwmMemMidR u6 _
  have hdpLy_u7 : Dp0InMem u7 (htDp0Base ly) 11 (htW ly) (htV ly) :=
    (hdpLy_u5.of_memEqOutside hmemL hV500 le_rfl htblHi (by
      intro r hr; simp at hr; subst hr; left; omega)).of_memEqOutside
      (show MemEqOutside [] u6 u7 from fun a _ => hmemMR a) hV500 le_rfl htblHi (by simp)
  have hu6_18 : u6.getReg .x18 = BitVec.ofNat 64 (htV ly) := by
    rw [hregL .x18 (by decide), hregML .x18 (by decide), hu4_18]
  have hu6_23 : u6.getReg .x23 = BitVec.ofNat 64 s0 := by
    rw [hregL .x23 (by decide), hregML .x23 (by decide), hu4_23]
  have hu6_24 : u6.getReg .x24 = BitVec.ofNat 64 c0 := by
    rw [hregL .x24 (by decide), hregML .x24 (by decide), hu4_24]
  -- Step 8: `[174..212]` right half unrank (`uwm_R_loop_spec`)
  have hL1_eq : htHalfL1 ly - 1 + 1 = htHalfL1 ly := by omega
  have hrMod : rem' % rCnt < dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly - 1 + 1) (1 - c0) (htV ly - s0) := by
    rw [hL1_eq]; exact Nat.mod_lt _ hrPos
  obtain ⟨u8, stR, cycR, hstR_le, hcycR_le, hstR, hu8pc, hu8_digs, hregR, hmemR⟩ :=
    uwm_R_loop_spec hcode htbl8 htblHi htblLo le_rfl hL0_le hL1_le hW2 hW54 hV500
      (htHalfL1 ly - 1) 0 (1 - c0) (htV ly - s0) (rem' % rCnt) (by omega) (by omega) (by omega) hrMod u7 hdpLy_u7
      (by simp only [hu7, SymState.toState_pc, uwmSymMidR.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hu7, SymState.toState_getReg, uwmSymMidR.res, RegFile.get, E.eval, BinOp.eval, hu6_18, hu6_23]
          exact bv_ofNat_sub hs0_le (by omega))
      (by simp only [hu7, SymState.toState_getReg, uwmSymMidR.res, RegFile.get, E.eval, BinOp.eval, hu6_24,
            show (1#64 : Word) = BitVec.ofNat 64 1 from rfl]
          exact bv_ofNat_sub hc0_le (by decide))
      (by simp [hu7, uwmSymMidR.res, RegFile.get, E.eval])
      (by rw [hregMR .x19 (by decide), hregL .x19 (by decide), hregML .x19 (by decide), hu4_19])
      (by rw [hregMR .x20 (by decide), hregL .x20 (by decide), hregML .x20 (by decide), hu4_20])
      (by rw [hregMR .x21 (by decide), hregL .x21 (by decide), hregML .x21 (by decide), hu4_21])
      (by rw [hregMR .x22 (by decide), hregL .x22 (by decide), hregML .x22 (by decide), hu4_22])
      (by rw [hregMR .x26 (by decide), hregL .x26 (by decide)]
          simp only [hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval, hu4_12, BitVec.add_zero])
      (by rw [hregMR .x27 (by decide), hregL .x27 (by decide)]
          simp only [hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval])
  -- Establish `WotsDigsInMem u8 digs (htL ly)` from left + right halves
  set uL := unrankExact (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 (rem' / rCnt)
  set uR := unrankAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (1 - c0) (htV ly - s0) (rem' % rCnt)
  have hMitm_eq : unrankMitm (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) rk = uL ++ uR := by
    by_cases hlt0 : rem < cnt0
    · unfold unrankMitm; dsimp only [uL, uR, c0, rem', rCnt]; rw [if_pos hlt0, if_pos hlt0, if_pos hlt0, Nat.sub_zero]
    · unfold unrankMitm; dsimp only [uL, uR, c0, rem', rCnt]; rw [if_neg hlt0, if_neg hlt0, if_neg hlt0, Nat.sub_self]
  have huL_spec := unrankExact_spec (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 (rem' / rCnt) hqLt
  have huR_spec := unrankAtMost_spec (htW ly) (htW ly - 2) (htHalfL1 ly) (1 - c0) (htV ly - s0) (rem' % rCnt) (by omega)
    (Nat.mod_lt _ hrPos)
  have hMitm_len : (uL ++ uR).length = htL ly := by
    rw [List.length_append, huL_spec.1, huR_spec.1, ← htL_eq_half_add]
  have hMitm_lt64 : ∀ x ∈ uL ++ uR, x < 64 := fun x hx => by
    have hw64 := htW_le_64 ly
    rcases List.mem_append.mp hx with hx | hx
    · exact lt_of_lt_of_le (huL_spec.2.2.1 x hx) hw64
    · exact lt_of_lt_of_le (huR_spec.2.2.1 x hx) hw64
  have hdigs_u8 : WotsDigsInMem u8 digs (htL ly) := by
    intro c hc
    have hwn : wotsNat digs c = (uL ++ uR).getD c 0 := by
      dsimp only [digs]; unfold unrankWots; rw [hMitm_eq]
      exact wotsNat_listToWotsDigits (by rw [hMitm_len]; exact htL_le_22 ly) hMitm_lt64 (by omega)
    rw [hwn]
    by_cases hcl : c < htHalfL0 ly
    · have hgetD : (uL ++ uR).getD c 0 = uL.getD c 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [huL_spec.1]; exact hcl)]
      rw [hgetD]
      have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat = 0x1260 + 8 * c := by
        rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemR _ (by intro r hr; simp at hr; subst hr; rw [haddr_toNat]; omega), hmemMR]
      have h0 := hu6_digs c (by omega)
      simpa only [Nat.zero_add, hL0_eq] using h0
    · have hcR : c - htHalfL0 ly < htHalfL1 ly := by have := htL_eq_half_add ly; omega
      have hgetD : (uL ++ uR).getD c 0 = uR.getD (c - htHalfL0 ly) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [huL_spec.1]; omega), huL_spec.1]
      rw [hgetD]
      have h0 := hu8_digs (c - htHalfL0 ly) (by omega)
      simpa only [Nat.add_zero, show htHalfL0 ly + (c - htHalfL0 ly) = c by omega, hL1_eq] using h0
  -- Step 9: `[213..226]` `uwm_s1i_spec`
  obtain ⟨u9, stS1, hstS1_le, hstS1, hu9pc, hdigs_u9, hpad_u9, hs1i_u9, hregS1, hmemS1⟩ :=
    uwm_s1i_spec hcode ly hly digs
      (fun c _ => by unfold wotsNat; split_ifs with h; exact (digs ⟨c, h⟩).isLt; decide)
      u8 hdigs_u8 hu8pc
      (by rw [hregR .x8 (by decide), hregMR .x8 (by decide), hregL .x8 (by decide), hregML .x8 (by decide), hu4_8])
      (by rw [hregR .x22 (by decide), hregMR .x22 (by decide), hregL .x22 (by decide), hregML .x22 (by decide), hu4_22])
      (by rw [hregR .x27 (by decide), hregMR .x27 (by decide), hregL .x27 (by decide)]
          simp only [hu5, SymState.toState_getReg, uwmSymMidL.res, RegFile.get, E.eval, BinOp.eval])
  -- Compose memory preservation from `u1` to `u9` (writes only `[(0x1260, 0x1318)]`)
  have hmem_u1u9 : MemEqOutside [(0x1260, 0x1318)] u1 u9 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    have hL22 := htL_le_22 ly; have hLadd := htL_eq_half_add ly
    rw [hmemS1 a (by intro r hr; simp at hr; subst hr; clear * - h0; omega),
      hmemR a (by intro r hr; simp at hr; subst hr; clear * - h0 hL22 hLadd hL1_pos; omega),
      hmemMR,
      hmemL a (by intro r hr; simp at hr; subst hr; clear * - h0 hL22 hLadd hL0_pos; omega),
      hmemu5]
  have hmem_su9 : MemEqOutside [(0x1260, 0x1318), (sp.toNat - 112, sp.toNat)] s u9 := by
    intro a ha
    have h0 := ha _ List.mem_cons_self
    have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hmem_u1u9 a (by intro r hr; simp at hr; subst hr; exact h0),
      hmemSave a (by intro r hr; simp at hr; subst hr; exact h1)]
  have hu9_sp : u9.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112) := by
    rw [hregS1 .x2 (by decide), hregR .x2 (by decide), hregMR .x2 (by decide),
      hregL .x2 (by decide), hregML .x2 (by decide), hu4_sp]
  have hsp_unchanged : ∀ k < 13, u9.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * k)) =
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 112 + 8 * k)) := fun k hk =>
    hmem_u1u9 _ (by intro r hr; simp at hr; subst hr; rw [hsp_toNat k hk]; clear * - hk hspLo'; omega)
  -- Step 10: `[227..241]` `uwm_restore_spec`
  obtain ⟨t, hstRes, htpc, hreg_final, hmemRes⟩ :=
    uwm_restore_spec hcode hsp8' hspLo' hspHi' s u9 hu9pc hu9_sp
      (by rw [hregS1 .x3 (by decide), hregR .x3 (by decide), hregMR .x3 (by decide), hregL .x3 (by decide),
            hregML .x3 (by decide), hreg_u2u4 .x3 (by decide), hregMeta .x3 (by decide), hregSave .x3 (by decide)])
      (by rw [hregS1 .x4 (by decide), hregR .x4 (by decide), hregMR .x4 (by decide), hregL .x4 (by decide),
            hregML .x4 (by decide), hreg_u2u4 .x4 (by decide), hregMeta .x4 (by decide), hregSave .x4 (by decide)])
      ⟨(hsp_unchanged 0 (by decide)).trans hsaved.1,
       (hsp_unchanged 1 (by decide)).trans hsaved.2.1,
       (hsp_unchanged 2 (by decide)).trans hsaved.2.2.1,
       (hsp_unchanged 3 (by decide)).trans hsaved.2.2.2.1,
       (hsp_unchanged 4 (by decide)).trans hsaved.2.2.2.2.1,
       (hsp_unchanged 5 (by decide)).trans hsaved.2.2.2.2.2.1,
       (hsp_unchanged 6 (by decide)).trans hsaved.2.2.2.2.2.2.1,
       (hsp_unchanged 7 (by decide)).trans hsaved.2.2.2.2.2.2.2.1,
       (hsp_unchanged 8 (by decide)).trans hsaved.2.2.2.2.2.2.2.2.1,
       (hsp_unchanged 9 (by decide)).trans hsaved.2.2.2.2.2.2.2.2.2.1,
       (hsp_unchanged 10 (by decide)).trans hsaved.2.2.2.2.2.2.2.2.2.2.1,
       (hsp_unchanged 11 (by decide)).trans hsaved.2.2.2.2.2.2.2.2.2.2.2.1,
       (hsp_unchanged 12 (by decide)).trans hsaved.2.2.2.2.2.2.2.2.2.2.2.2⟩ hsp_eq
  have hstTot := hstSave.trans (hstMeta.trans (hstS.trans (hjal.trans (hstDm.trans (hstML.trans (hstL.trans (hstMR.trans (hstR.trans (hstS1.trans hstRes)))))))))
  have hst_bd : 14 + 13 + stS + 1 + stDm + 7 + stL + 4 + stR + stS1 + 15 ≤ (if ly = 2 then 23500 else 7200) := by
    have hadd := htL_eq_half_add ly
    clear * - hstS_le hstDm_le hstL_le hstR_le hstS1_le hV_ly hL_eq hadd hs0_le hL0_pos hL1_pos hL0_le hL1_le hW54
    dsimp only [s0] at hs0_le hstL_le hstR_le
    rw [hV_ly] at hs0_le hstR_le; rw [hL_eq] at hstS1_le hadd
    split_ifs at hstS_le hs0_le hstR_le hstS1_le hadd ⊢ <;> omega
  have hcyc_bd : 14 + 13 + cycS + 1 + cycDm + 7 + cycL + 4 + cycR + stS1 + 15 ≤ (if ly = 2 then 33100 else 8400) := by
    have hadd := htL_eq_half_add ly
    clear * - hcycS_le hcycDm_le hcycL_le hcycR_le hstS1_le hV_ly hL_eq hadd hs0_le hL0_pos hL1_pos hL0_le hL1_le hW54
    dsimp only [s0] at hs0_le hcycL_le hcycR_le
    rw [hV_ly] at hs0_le hcycR_le; rw [hL_eq] at hstS1_le hadd
    split_ifs at hcycS_le hs0_le hcycR_le hstS1_le hadd ⊢ <;> omega
  exact ⟨t, 14 + 13 + stS + 1 + stDm + 7 + stL + 4 + stR + stS1 + 15,
    14 + 13 + cycS + 1 + cycDm + 7 + cycL + 4 + cycR + stS1 + 15,
    hst_bd, hcyc_bd,
    Steps.of_eq hstTot
      (by rw [show uwmSymSave.res.steps = 14 from rfl, show uwmSymLoadMeta.res.steps = 13 from rfl,
              show uwmSymMidL.res.steps = 7 from rfl, show uwmSymMidR.res.steps = 4 from rfl]; clear * -; omega)
      (by rw [show uwmSymSave.res.cycles = 14 from rfl, show uwmSymLoadMeta.res.cycles = 13 from rfl,
              show uwmSymMidL.res.cycles = 7 from rfl, show uwmSymMidR.res.cycles = 4 from rfl]; clear * -; omega),
    htpc,
    fun c hc => by rw [hmemRes]; exact hdigs_u9 c hc,
    fun h21 => by rw [hmemRes]; exact hpad_u9 h21,
    by rw [hmemRes]; exact hs1i_u9,
    hreg_final,
    fun a ha => by rw [hmemRes]; exact hmem_su9 a ha⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsProof
