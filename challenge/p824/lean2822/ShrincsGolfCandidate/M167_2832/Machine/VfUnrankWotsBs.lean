import ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` WOTS+C MitM Unranking: Shape-A Binary Search & `step1Idx` Scan (`VfUnrankWotsBs.lean`)

Proves two components of `CODE_unrank_wots_mitm` (`0x17ec`, 242 insns):
1. `uwm_bsearch_spec` (`[30..45]`): 10-step binary search on `CumAInMem` (`≤ 143` cyc, zero mem writes)
   plus `cumA_split_eq` linking the hit index to `WotsCode.mitmFindS0 43 41 11 11 418 rk 0`.
2. `uwm_s1i_spec` (`[213..226]`): zero-pad slot 21 (for `L = 21`) and scan for `WotsCode.step1Idx`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsBs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
open ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

def uwmBsClob  : List Reg := [.x5, .x6, .x28, .x29, .x30, .x31]
def uwmS1iClob : List Reg := [.x5, .x6, .x7, .x28]

theorem mitmPref_succ (w b l0 l1 V n : Nat) :
    mitmPref w b l0 l1 V (n + 1) = mitmPref w b l0 l1 V n + mitmCnt w b l0 l1 V n := rfl

private theorem mitmPref_mono (w b l0 l1 V : Nat) :
    ∀ a c, a ≤ c → mitmPref w b l0 l1 V a ≤ mitmPref w b l0 l1 V c := by
  intro a c hac
  induction hac with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (by rw [mitmPref_succ]; exact Nat.le_add_right _ _)

/-- Exact characterization of `mitmFindS0` when `mitmPref s0 ≤ rk < mitmPref (s0 + 1)`. -/
theorem mitmFindS0_of_bracket (w b l0 l1 V : Nat) :
    ∀ (cur s0 rk : Nat), cur ≤ s0 → s0 ≤ V →
      mitmPref w b l0 l1 V s0 ≤ mitmPref w b l0 l1 V cur + rk →
      mitmPref w b l0 l1 V cur + rk < mitmPref w b l0 l1 V (s0 + 1) →
      mitmFindS0 w b l0 l1 V rk cur = (s0, mitmPref w b l0 l1 V cur + rk - mitmPref w b l0 l1 V s0) := by
  intro cur s0
  induction hdiff : s0 - cur generalizing cur with
  | zero =>
    intro rk hle hs0 hlo hhi
    have heq : cur = s0 := by omega
    subst heq
    rw [mitmFindS0, if_pos hs0]
    have hlt : rk < mitmCnt w b l0 l1 V cur := by
      rw [mitmPref_succ] at hhi; omega
    rw [if_pos hlt]; congr 1; omega
  | succ m ih =>
    intro rk hle hs0 hlo hhi
    have hltS : cur < s0 := by omega
    have hleV : cur ≤ V := by omega
    rw [mitmFindS0, if_pos hleV]
    have hmono := mitmPref_mono w b l0 l1 V (cur + 1) s0 (by omega)
    have hge : mitmCnt w b l0 l1 V cur ≤ rk := by
      have h1 := mitmPref_succ w b l0 l1 V cur; omega
    rw [if_neg (by omega : ¬ rk < mitmCnt w b l0 l1 V cur)]
    have hpr : mitmPref w b l0 l1 V (cur + 1) + (rk - mitmCnt w b l0 l1 V cur) =
        mitmPref w b l0 l1 V cur + rk := by rw [mitmPref_succ]; omega
    rw [ih (cur + 1) (by omega) (rk - mitmCnt w b l0 l1 V cur) (by omega) hs0 (by omega) (by omega), hpr]

/-- Shape A binary search hit `cumAVal idx ≤ rk < cumAVal (idx + 1)` matches `mitmFindS0` and `rem < cnt0`. -/
theorem cumA_split_eq {idx rk : Nat} (hidx : idx < 838)
    (hlo : cumAVal idx ≤ rk) (hhi : rk < cumAVal (idx + 1)) :
    let s0 := idx / 2
    let rem := rk - mitmPref 43 41 11 11 418 s0
    mitmFindS0 43 41 11 11 418 rk 0 = (s0, rem) ∧
    (idx % 2 = 0 → rem < mitmCnt0 43 41 11 11 418 s0 ∧ rk - cumAVal idx = rem) ∧
    (idx % 2 = 1 → ¬ (rem < mitmCnt0 43 41 11 11 418 s0) ∧
      rk - cumAVal idx = rem - mitmCnt0 43 41 11 11 418 s0 ∧
      rem - mitmCnt0 43 41 11 11 418 s0 < mitmCnt1 43 41 11 11 418 s0) := by
  intro s0 rem
  have hs0_le : s0 ≤ 418 := by omega
  have hcur : mitmPref 43 41 11 11 418 s0 ≤ cumAVal idx := by
    dsimp only [s0]; unfold cumAVal; split_ifs <;> omega
  have hnxt : cumAVal (idx + 1) ≤ mitmPref 43 41 11 11 418 (s0 + 1) := by
    by_cases hev : idx % 2 = 0
    · have h1 : (idx + 1) / 2 = s0 := by omega
      have h2 : (idx + 1) % 2 = 1 := by omega
      unfold cumAVal; rw [h1, h2, if_neg (by decide), mitmPref_succ, mitmCnt]; omega
    · have h1 : (idx + 1) / 2 = s0 + 1 := by omega
      have h2 : (idx + 1) % 2 = 0 := by omega
      unfold cumAVal; rw [h1, h2, if_pos rfl, Nat.add_zero]
  have hfind := mitmFindS0_of_bracket 43 41 11 11 418 0 s0 rk (Nat.zero_le _) hs0_le
    (by simp only [mitmPref, Nat.zero_add]; omega)
    (by simp only [mitmPref, Nat.zero_add]; have := mitmPref_succ 43 41 11 11 418 s0; omega)
  simp only [mitmPref, Nat.zero_add] at hfind
  refine ⟨hfind, fun hev => ?_, fun hodd => ?_⟩
  · have h1 : cumAVal idx = mitmPref 43 41 11 11 418 s0 := by unfold cumAVal; simp [hev, s0]
    have h2 : cumAVal (idx + 1) = mitmPref 43 41 11 11 418 s0 + mitmCnt0 43 41 11 11 418 s0 := by
      unfold cumAVal; rw [show (idx + 1) / 2 = s0 by omega, show (idx + 1) % 2 = 1 by omega, if_neg (by decide)]
    rw [h1] at hlo ⊢; rw [h2] at hhi; exact ⟨by omega, rfl⟩
  · have h1 : cumAVal idx = mitmPref 43 41 11 11 418 s0 + mitmCnt0 43 41 11 11 418 s0 := by
      unfold cumAVal; simp [hodd, s0]
    have h2 : cumAVal (idx + 1) = mitmPref 43 41 11 11 418 (s0 + 1) := by
      unfold cumAVal; rw [show (idx + 1) / 2 = s0 + 1 by omega, show (idx + 1) % 2 = 0 by omega, if_pos rfl, Nat.add_zero]
    rw [h1] at hlo ⊢; rw [h2, mitmPref_succ, mitmCnt] at hhi
    exact ⟨by omega, by omega, by omega⟩

/-! ### Part 1: Shape A Binary Search (`[30..45]`) -/

private def uwmBsHead : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 30 3
private def uwmBsCmp0 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 33 7
private def uwmBsCmp1 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 40 1
private def uwmBsCmp2 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 41 1
private def uwmBsLo   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 42 2
private def uwmBsHi   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 44 2

shrincs_block uwmSymBsHead := symRun {} uwmBsHead 0x1000#64 6
shrincs_block uwmSymBsCmp0 := symRun {} uwmBsCmp0 0x1000#64 10
shrincs_block uwmSymBsCmp1 := symRun {} uwmBsCmp1 0x1000#64 4
shrincs_block uwmSymBsCmp2 := symRun {} uwmBsCmp2 0x1000#64 4
shrincs_block uwmSymBsLo   := symRun {} uwmBsLo   0x1000#64 4
shrincs_block uwmSymBsHi   := symRun {} uwmBsHi   0x1000#64 4

private theorem uwmIndepBsHead : allPcIndep uwmBsHead = true := rfl
private theorem uwmIndepBsCmp0 : allPcIndep uwmBsCmp0 = true := rfl
private theorem uwmIndepBsCmp1 : allPcIndep uwmBsCmp1 = true := rfl
private theorem uwmIndepBsCmp2 : allPcIndep uwmBsCmp2 = true := rfl
private theorem uwmIndepBsLo   : allPcIndep uwmBsLo   = true := rfl
private theorem uwmIndepBsHi   : allPcIndep uwmBsHi   = true := rfl

private theorem uwmMemBsHead : uwmSymBsHead.res.st.mem = [] := rfl
private theorem uwmMemBsCmp0 : uwmSymBsCmp0.res.st.mem = [] := rfl
private theorem uwmMemBsCmp1 : uwmSymBsCmp1.res.st.mem = [] := rfl
private theorem uwmMemBsCmp2 : uwmSymBsCmp2.res.st.mem = [] := rfl
private theorem uwmMemBsLo   : uwmSymBsLo.res.st.mem   = [] := rfl
private theorem uwmMemBsHi   : uwmSymBsHi.res.st.mem   = [] := rfl

/-- Binary search loop `uwm_bsearch` (`[30..45]`): finds `idx` with `cumAVal idx ≤ rk < cumAVal (idx + 1)`. -/
theorem uwm_bsearch_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm) (rk : Nat) (hrk128 : rk < 2 ^ 128) :
    ∀ (k lo hi : Nat) (_hlo : lo < hi) (_hhi : hi ≤ 838) (_hspan : hi - lo ≤ 2 ^ k)
      (_hbrLo : cumAVal lo ≤ rk) (_hbrHi : rk < cumAVal hi) (s : MachineState),
      CumAInMem s →
      s.pc = base + BitVec.ofNat 64 (4 * 30) →
      s.getReg .x5 = BitVec.ofNat 64 lo →
      s.getReg .x6 = BitVec.ofNat 64 hi →
      s.getReg .x7 = ADDR_CUM_A →
      s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) →
      s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) →
      ∃ t : MachineState, ∃ idx st cyc : Nat,
        st ≤ 14 * k + 3 ∧ cyc ≤ 14 * k + 3 ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 46) ∧
        idx < 838 ∧ cumAVal idx ≤ rk ∧ rk < cumAVal (idx + 1) ∧
        t.getReg .x5 = BitVec.ofNat 64 idx ∧
        RegsPreserved uwmBsClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro k
  induction k with
  | zero =>
    intro lo hi hlo hhi hspan hbrLo hbrHi s hcum hpc hx5 hx6 hx7 hx11 hx12
    have hdiff1 : hi - lo = 1 := by omega
    have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) uwmBsHead := by
      simpa [uwmBsHead] using CodeAt.sub hcode 30 3 (by decide)
    have hstH := symRun_reloc uwmSymBsHead uwmIndepBsHead hsubH s hpc
      (by simp [Result.obligs, uwmSymBsHead.res, Oblig.all])
    set t := uwmSymBsHead.res.st.toState s _ with ht
    have hregH : RegsPreserved [.x28, .x29] s t := SymState.regsPreserved (by decide) s _
    have hsub_eq : BitVec.ofNat 64 hi - BitVec.ofNat 64 lo = 1#64 := by
      rw [bv_ofNat_sub (by omega) (by omega), hdiff1]
    refine ⟨t, lo, 3, 3, by omega, by omega,
      Steps.of_eq hstH (by simp [uwmSymBsHead.res]) (by simp [uwmSymBsHead.res]),
      by simp only [ht, SymState.toState_pc, uwmSymBsHead.res, E.eval, BinOp.eval, CmpOp.eval,
           hx5, hx6, hsub_eq, beq_self_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by omega, hbrLo, by rwa [show lo + 1 = hi by omega],
      by rw [hregH .x5 (by decide), hx5],
      hregH.mono (by decide), SymState.memEq_of_nil uwmMemBsHead s _⟩
  | succ k ih =>
    intro lo hi hlo hhi hspan hbrLo hbrHi s hcum hpc hx5 hx6 hx7 hx11 hx12
    have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) uwmBsHead := by
      simpa [uwmBsHead] using CodeAt.sub hcode 30 3 (by decide)
    have hstH := symRun_reloc uwmSymBsHead uwmIndepBsHead hsubH s hpc
      (by simp [Result.obligs, uwmSymBsHead.res, Oblig.all])
    set u1 := uwmSymBsHead.res.st.toState s _ with hu1
    have hreg1 : RegsPreserved [.x28, .x29] s u1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemBsHead s _
    have hsub_eq : BitVec.ofNat 64 hi - BitVec.ofNat 64 lo = BitVec.ofNat 64 (hi - lo) :=
      bv_ofNat_sub (by omega) (by omega)
    by_cases h1 : hi - lo = 1
    · refine ⟨u1, lo, 3, 3, by omega, by omega,
        Steps.of_eq hstH (by simp [uwmSymBsHead.res]) (by simp [uwmSymBsHead.res]),
        by simp only [hu1, SymState.toState_pc, uwmSymBsHead.res, E.eval, BinOp.eval, CmpOp.eval,
             hx5, hx6, hsub_eq, h1, show BitVec.ofNat 64 1 = 1#64 from rfl, beq_self_eq_true, ↓reduceIte]
           exact bv_reloc_off base _ _ _ rfl,
        by omega, hbrLo, by rwa [show lo + 1 = hi by omega],
        by rw [hreg1 .x5 (by decide), hx5], hreg1.mono (by decide), hmem1⟩
    · have hne1 : (BitVec.ofNat 64 (hi - lo) == 1#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; have h2 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at h2; simp at h2; omega
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 33) := by
        simp only [hu1, SymState.toState_pc, uwmSymBsHead.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx6, hsub_eq, hne1, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hu1_5  : u1.getReg .x5  = BitVec.ofNat 64 lo := by rw [hreg1 .x5  (by decide), hx5]
      have hu1_6  : u1.getReg .x6  = BitVec.ofNat 64 hi := by rw [hreg1 .x6  (by decide), hx6]
      have hu1_7  : u1.getReg .x7  = ADDR_CUM_A := by rw [hreg1 .x7  (by decide), hx7]
      have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) := by rw [hreg1 .x11 (by decide), hx11]
      have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := by rw [hreg1 .x12 (by decide), hx12]
      set mid := (lo + hi) / 2
      have hmid_eq : (BitVec.ofNat 64 lo + BitVec.ofNat 64 hi) >>> 1 = BitVec.ofNat 64 mid := by
        rw [bv_ofNat_add, bv_shr_ofNat_eq _ 1 (by omega)]; rfl
      have hmid16 : BitVec.ofNat 64 mid <<< 4 = BitVec.ofNat 64 (16 * mid) := by
        rw [bv_shl_ofNat_eq mid 4 (by decide) (by omega), show mid * 2 ^ 4 = 16 * mid by omega]
      have haddr_toNat : (ADDR_CUM_A + BitVec.ofNat 64 (16 * mid)).toNat = 0x40000 + 16 * mid := by
        rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      have haddr8 : ADDR_CUM_A + BitVec.ofNat 64 (16 * mid) + 8#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * mid + 8) := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
      have haddr8_toNat : (ADDR_CUM_A + BitVec.ofNat 64 (16 * mid + 8)).toNat = 0x40000 + 16 * mid + 8 := by
        rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      have hsubC0 : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) uwmBsCmp0 := by
        simpa [uwmBsCmp0] using CodeAt.sub hcode 33 7 (by decide)
      have hoblC0 : uwmSymBsCmp0.res.obligs u1 := by
        simp only [Result.obligs, uwmSymBsCmp0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_5, hu1_6, hu1_7, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (4#64 : Word).toNat % 64 = 4 from rfl, hmid_eq, hmid16, BitVec.add_zero, haddr8, and_true]
        exact ⟨accessValid_of_nat _ 8 (by rw [haddr8_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr8_toNat]; omega),
          accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)⟩
      have hstC0 := symRun_reloc uwmSymBsCmp0 uwmIndepBsCmp0 hsubC0 u1 hu1pc hoblC0
      set u2 := uwmSymBsCmp0.res.st.toState u1 _ with hu2
      have hreg2 : RegsPreserved [.x28, .x29, .x30, .x31] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemBsCmp0, hmem1]
      have hcm := hcum mid (by omega)
      have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 mid := by
        simp only [hu2, SymState.toState_getReg, uwmSymBsCmp0.res, RegFile.get, E.eval, BinOp.eval,
          hu1_5, hu1_6, show (1#64 : Word).toNat % 64 = 1 from rfl, hmid_eq]
      have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 (cumAVal mid % 2 ^ 64) := by
        simp only [hu2, SymState.toState_getReg, uwmSymBsCmp0.res, RegFile.get, E.eval, BinOp.eval,
          hu1_5, hu1_6, hu1_7, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (4#64 : Word).toNat % 64 = 4 from rfl, hmid_eq, hmid16, BitVec.add_zero, hmem1, hcm.1]
      have hu2_31 : u2.getReg .x31 = BitVec.ofNat 64 (cumAVal mid / 2 ^ 64) := by
        simp only [hu2, SymState.toState_getReg, uwmSymBsCmp0.res, RegFile.get, E.eval, BinOp.eval,
          hu1_5, hu1_6, hu1_7, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (4#64 : Word).toNat % 64 = 4 from rfl, hmid_eq, hmid16, haddr8, hmem1, hcm.2]
      have hmid128 : cumAVal mid < 2 ^ 128 := cumAVal_lt_2p128 mid (by omega)
      have hlt_iff := u128_lt_iff hrk128 hmid128
      have hcmp_step : ∃ u3 : MachineState, ∃ sc : Nat, sc ≤ 2 ∧ Steps image u2 sc sc u3 ∧
          u3.pc = base + BitVec.ofNat 64 (4 * (if rk < cumAVal mid then 44 else 42)) ∧
          (∀ r, u3.getReg r = u2.getReg r) ∧ (∀ a, u3.getMem a = s.getMem a) := by
        by_cases hhiLt : (BitVec.ofNat 64 (rk / 2 ^ 64)).ult (BitVec.ofNat 64 (cumAVal mid / 2 ^ 64)) = true
        · have hrkLt : rk < cumAVal mid := hlt_iff.mp (Or.inl hhiLt)
          refine ⟨u2, 0, by omega, Steps.refl u2, ?_, fun _ => rfl, hmem2⟩
          simp only [hu2, SymState.toState_pc, uwmSymBsCmp0.res, E.eval, BinOp.eval, CmpOp.eval,
            hu1_5, hu1_6, hu1_7, hu1_12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (4#64 : Word).toNat % 64 = 4 from rfl, hmid_eq, hmid16, haddr8, hmem1, hcm.2,
            hhiLt, hrkLt, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        · have hhiF : (BitVec.ofNat 64 (rk / 2 ^ 64)).ult (BitVec.ofNat 64 (cumAVal mid / 2 ^ 64)) = false :=
            Bool.eq_false_iff.mpr hhiLt
          have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 40) := by
            simp only [hu2, SymState.toState_pc, uwmSymBsCmp0.res, E.eval, BinOp.eval, CmpOp.eval,
              hu1_5, hu1_6, hu1_7, hu1_12, show (1#64 : Word).toNat % 64 = 1 from rfl,
              show (4#64 : Word).toNat % 64 = 4 from rfl, hmid_eq, hmid16, haddr8, hmem1, hcm.2,
              hhiF, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hsubC1 : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) uwmBsCmp1 := by
            simpa [uwmBsCmp1] using CodeAt.sub hcode 40 1 (by decide)
          have hstC1 := symRun_reloc uwmSymBsCmp1 uwmIndepBsCmp1 hsubC1 u2 hu2pc
            (by simp [Result.obligs, uwmSymBsCmp1.res, Oblig.all])
          set v1 := uwmSymBsCmp1.res.st.toState u2 _ with hv1
          have hv1_regs : ∀ r, v1.getReg r = u2.getReg r := fun r =>
            SymState.regsPreserved (clob := []) (by decide) u2 _ r (by simp)
          have hv1_mem : ∀ a, v1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemBsCmp1, hmem2]
          by_cases hhiEq : BitVec.ofNat 64 (rk / 2 ^ 64) = BitVec.ofNat 64 (cumAVal mid / 2 ^ 64)
          · have hv1pc : v1.pc = base + BitVec.ofNat 64 (4 * 41) := by
              simp only [hv1, SymState.toState_pc, uwmSymBsCmp1.res, E.eval, CmpOp.eval,
                hreg2 .x12 (by decide), hu1_12, hu2_31, hhiEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
            have hsubC2 : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) uwmBsCmp2 := by
              simpa [uwmBsCmp2] using CodeAt.sub hcode 41 1 (by decide)
            have hstC2 := symRun_reloc uwmSymBsCmp2 uwmIndepBsCmp2 hsubC2 v1 hv1pc
              (by simp [Result.obligs, uwmSymBsCmp2.res, Oblig.all])
            set v2 := uwmSymBsCmp2.res.st.toState v1 _ with hv2
            have hv2_regs : ∀ r, v2.getReg r = u2.getReg r := fun r =>
              (SymState.regsPreserved (clob := []) (by decide) v1 _ r (by simp)).trans (hv1_regs r)
            have hv2_mem : ∀ a, v2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemBsCmp2, hv1_mem]
            refine ⟨v2, 2, le_rfl, Steps.of_eq (hstC1.trans hstC2)
                (by simp [uwmSymBsCmp1.res, uwmSymBsCmp2.res]) (by simp [uwmSymBsCmp1.res, uwmSymBsCmp2.res]),
              ?_, hv2_regs, hv2_mem⟩
            by_cases hloLt : (BitVec.ofNat 64 (rk % 2 ^ 64)).ult (BitVec.ofNat 64 (cumAVal mid % 2 ^ 64)) = true
            · have hrkLt : rk < cumAVal mid := hlt_iff.mp (Or.inr ⟨hhiEq, hloLt⟩)
              simp only [hv2, SymState.toState_pc, uwmSymBsCmp2.res, E.eval, CmpOp.eval,
                hv1_regs, hreg2 .x11 (by decide), hu1_11, hu2_30, hloLt, hrkLt, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
            · have hloF : (BitVec.ofNat 64 (rk % 2 ^ 64)).ult (BitVec.ofNat 64 (cumAVal mid % 2 ^ 64)) = false :=
                Bool.eq_false_iff.mpr hloLt
              have hnotLt : ¬ rk < cumAVal mid := fun h => by
                rcases hlt_iff.mpr h with h' | ⟨_, h'⟩
                · exact hhiLt h'
                · exact hloLt h'
              simp only [hv2, SymState.toState_pc, uwmSymBsCmp2.res, E.eval, CmpOp.eval,
                hv1_regs, hreg2 .x11 (by decide), hu1_11, hu2_30, hloF, hnotLt, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
          · have hnotLt : ¬ rk < cumAVal mid := fun h => by
              rcases hlt_iff.mpr h with h' | ⟨h', _⟩
              · exact hhiLt h'
              · exact hhiEq h'
            refine ⟨v1, 1, by omega, Steps.of_eq hstC1 (by simp [uwmSymBsCmp1.res]) (by simp [uwmSymBsCmp1.res]),
              ?_, hv1_regs, hv1_mem⟩
            simp only [hv1, SymState.toState_pc, uwmSymBsCmp1.res, E.eval, CmpOp.eval,
              hreg2 .x12 (by decide), hu1_12, hu2_31, bne_iff_ne, if_pos hhiEq, hnotLt, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
      obtain ⟨u3, sc, hsc, hstC, hu3pc, hu3_regs, hu3_mem⟩ := hcmp_step
      have hreg_s3 : RegsPreserved uwmBsClob s u3 :=
        fun r hr => (hu3_regs r).trans ((hreg2.mono (by decide) r hr).trans (hreg1.mono (by decide) r hr))
      by_cases hrkLt : rk < cumAVal mid
      · rw [if_pos hrkLt] at hu3pc
        have hsubHi : CodeAt image (base + BitVec.ofNat 64 (4 * 44)) uwmBsHi := by
          simpa [uwmBsHi] using CodeAt.sub hcode 44 2 (by decide)
        have hstHi := symRun_reloc uwmSymBsHi uwmIndepBsHi hsubHi u3 hu3pc
          (by simp [Result.obligs, uwmSymBsHi.res, Oblig.all])
        set u4 := uwmSymBsHi.res.st.toState u3 _ with hu4
        have hreg4 : RegsPreserved [.x6] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemBsHi, hu3_mem]
        have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 30) := by
          simp only [hu4, SymState.toState_pc, uwmSymBsHi.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hspan' : mid - lo ≤ 2 ^ k := by rw [pow_succ] at hspan; omega
        obtain ⟨t, idx, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hidx, hlo', hhi', ht5, hregT, hmemT⟩ :=
          ih lo mid (by omega) (by omega) hspan' hbrLo hrkLt u4
            (fun i hi => by rw [hmem4, hmem4]; exact hcum i hi) hu4pc
            (by rw [hreg4 .x5 (by decide), hu3_regs, hreg2 .x5 (by decide), hu1_5])
            (by simp only [hu4, SymState.toState_getReg, uwmSymBsHi.res, RegFile.get, E.eval, BinOp.eval,
                  hu3_regs, hu2_28, BitVec.add_zero])
            (by rw [hreg4 .x7 (by decide), hu3_regs, hreg2 .x7 (by decide), hu1_7])
            (by rw [hreg4 .x11 (by decide), hu3_regs, hreg2 .x11 (by decide), hu1_11])
            (by rw [hreg4 .x12 (by decide), hu3_regs, hreg2 .x12 (by decide), hu1_12])
        exact ⟨t, idx, 3 + 7 + sc + 2 + stT, 3 + 7 + sc + 2 + cycT, by omega, by omega,
          Steps.of_eq (hstH.trans (hstC0.trans (hstC.trans (hstHi.trans hstT))))
            (by simp [uwmSymBsHead.res, uwmSymBsCmp0.res, uwmSymBsHi.res]; omega)
            (by simp [uwmSymBsHead.res, uwmSymBsCmp0.res, uwmSymBsHi.res]; omega),
          htpc, hidx, hlo', hhi', ht5,
          (hreg_s3.trans (hreg4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hregT (fun _ h => h) (fun _ h => h),
          fun a => by rw [hmemT, hmem4]⟩
      · rw [if_neg hrkLt] at hu3pc
        have hsubLo : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) uwmBsLo := by
          simpa [uwmBsLo] using CodeAt.sub hcode 42 2 (by decide)
        have hstLo := symRun_reloc uwmSymBsLo uwmIndepBsLo hsubLo u3 hu3pc
          (by simp [Result.obligs, uwmSymBsLo.res, Oblig.all])
        set u4 := uwmSymBsLo.res.st.toState u3 _ with hu4
        have hreg4 : RegsPreserved [.x5] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemBsLo, hu3_mem]
        have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 30) := by
          simp only [hu4, SymState.toState_pc, uwmSymBsLo.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hspan' : hi - mid ≤ 2 ^ k := by rw [pow_succ] at hspan; omega
        obtain ⟨t, idx, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hidx, hlo', hhi', ht5, hregT, hmemT⟩ :=
          ih mid hi (by omega) hhi hspan' (by omega) hbrHi u4
            (fun i hi => by rw [hmem4, hmem4]; exact hcum i hi) hu4pc
            (by simp only [hu4, SymState.toState_getReg, uwmSymBsLo.res, RegFile.get, E.eval, BinOp.eval,
                  hu3_regs, hu2_28, BitVec.add_zero])
            (by rw [hreg4 .x6 (by decide), hu3_regs, hreg2 .x6 (by decide), hu1_6])
            (by rw [hreg4 .x7 (by decide), hu3_regs, hreg2 .x7 (by decide), hu1_7])
            (by rw [hreg4 .x11 (by decide), hu3_regs, hreg2 .x11 (by decide), hu1_11])
            (by rw [hreg4 .x12 (by decide), hu3_regs, hreg2 .x12 (by decide), hu1_12])
        exact ⟨t, idx, 3 + 7 + sc + 2 + stT, 3 + 7 + sc + 2 + cycT, by omega, by omega,
          Steps.of_eq (hstH.trans (hstC0.trans (hstC.trans (hstLo.trans hstT))))
            (by simp [uwmSymBsHead.res, uwmSymBsCmp0.res, uwmSymBsLo.res]; omega)
            (by simp [uwmSymBsHead.res, uwmSymBsCmp0.res, uwmSymBsLo.res]; omega),
          htpc, hidx, hlo', hhi', ht5,
          (hreg_s3.trans (hreg4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hregT (fun _ h => h) (fun _ h => h),
          fun a => by rw [hmemT, hmem4]⟩

/-! ### Part 2: Zero-Pad Slot 21 and `step1Idx` Scan (`[213..226]`) -/

private def uwmPadChk   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 213 2
private def uwmPadStore : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 215 1
private def uwmS1iInit  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 216 2
private def uwmS1iHead  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 218 4
private def uwmS1iNext  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 222 2
private def uwmS1iEnd   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 224 1
private def uwmS1iFound : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 225 1
private def uwmS1iStore : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 226 1

shrincs_block uwmSymPadChk   := symRun {} uwmPadChk   0x1000#64 4
shrincs_block uwmSymPadStore := symRun {} uwmPadStore 0x1000#64 4
shrincs_block uwmSymS1iInit  := symRun {} uwmS1iInit  0x1000#64 4
shrincs_block uwmSymS1iHead  := symRun {} uwmS1iHead  0x1000#64 6
shrincs_block uwmSymS1iNext  := symRun {} uwmS1iNext  0x1000#64 4
shrincs_block uwmSymS1iEnd   := symRun {} uwmS1iEnd   0x1000#64 4
shrincs_block uwmSymS1iFound := symRun {} uwmS1iFound 0x1000#64 4
shrincs_block uwmSymS1iStore := symRun {} uwmS1iStore 0x1000#64 4

private theorem uwmIndepPadChk   : allPcIndep uwmPadChk   = true := rfl
private theorem uwmIndepPadStore : allPcIndep uwmPadStore = true := rfl
private theorem uwmIndepS1iInit  : allPcIndep uwmS1iInit  = true := rfl
private theorem uwmIndepS1iHead  : allPcIndep uwmS1iHead  = true := rfl
private theorem uwmIndepS1iNext  : allPcIndep uwmS1iNext  = true := rfl
private theorem uwmIndepS1iEnd   : allPcIndep uwmS1iEnd   = true := rfl
private theorem uwmIndepS1iFound : allPcIndep uwmS1iFound = true := rfl
private theorem uwmIndepS1iStore : allPcIndep uwmS1iStore = true := rfl

private theorem uwmMemPadChk   : uwmSymPadChk.res.st.mem   = [] := rfl
private theorem uwmMemS1iInit  : uwmSymS1iInit.res.st.mem  = [] := rfl
private theorem uwmMemS1iHead  : uwmSymS1iHead.res.st.mem  = [] := rfl
private theorem uwmMemS1iNext  : uwmSymS1iNext.res.st.mem  = [] := rfl
private theorem uwmMemS1iEnd   : uwmSymS1iEnd.res.st.mem   = [] := rfl
private theorem uwmMemS1iFound : uwmSymS1iFound.res.st.mem = [] := rfl

private theorem uwm_s1i_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm) (ly : Nat) (digs : WotsDigits)
    (hdLt : ∀ c < htL ly, wotsNat digs c < 64) :
    ∀ (rem i : Nat) (_hi : i + rem + 1 = htL ly) (s : MachineState),
      WotsDigsInMem s digs (htL ly) →
      s.pc = base + BitVec.ofNat 64 (4 * 218) →
      s.getReg .x5  = BitVec.ofNat 64 i →
      s.getReg .x6  = 0#64 →
      s.getReg .x8  = BitVec.ofNat 64 (htL ly) →
      s.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      ∃ t : MachineState, ∃ st : Nat,
        st ≤ 6 * (rem + 1) + 1 ∧
        Steps image s st st t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 226) ∧
        t.getReg .x6 = BitVec.ofNat 64 (((List.range' i (rem + 1)).find? (fun j => wotsNat digs j == htW ly - 2)).getD 0) ∧
        RegsPreserved uwmS1iClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hW64 : htW ly ≤ 64 := htW_le_64 ly
  intro rem
  induction rem with
  | zero =>
    intro i hi s hdigs hpc hx5 hx6 hx8 hx22 hx27
    have hi8 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      rw [bv_shl_ofNat_eq i 3 (by decide) (by omega), show i * 2 ^ 3 = 8 * i by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 218)) uwmS1iHead := by
      simpa [uwmS1iHead] using CodeAt.sub hcode 218 4 (by decide)
    have hoblH : uwmSymS1iHead.res.obligs s := by
      simp only [Result.obligs, uwmSymS1iHead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx5, hx27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hstH := symRun_reloc uwmSymS1iHead uwmIndepS1iHead hsubH s hpc hoblH
    set u1 := uwmSymS1iHead.res.st.toState s _ with hu1
    have hregH : RegsPreserved [.x7, .x28] s u1 := SymState.regsPreserved (by decide) s _
    have hmemH : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemS1iHead s _
    have hslot := hdigs i (by omega)
    have hdi_lt : wotsNat digs i < 64 := hdLt i (by omega)
    have heq_iff : (BitVec.ofNat 64 (wotsNat digs i) == BitVec.ofNat 64 (htW ly - 2)) =
        (wotsNat digs i == htW ly - 2) := by
      by_cases h : wotsNat digs i = htW ly - 2
      · simp [h]
      · have hne : BitVec.ofNat 64 (wotsNat digs i) ≠ BitVec.ofNat 64 (htW ly - 2) := by
          intro heq; have h1 := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact h h1
        simp [h, hne]
    by_cases hhit : wotsNat digs i = htW ly - 2
    · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 225) := by
        simp only [hu1, SymState.toState_pc, uwmSymS1iHead.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx22, hx27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, hslot,
          heq_iff, beq_iff_eq.mpr hhit, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 225)) uwmS1iFound := by
        simpa [uwmS1iFound] using CodeAt.sub hcode 225 1 (by decide)
      have hstF := symRun_reloc uwmSymS1iFound uwmIndepS1iFound hsubF u1 hu1pc
        (by simp [Result.obligs, uwmSymS1iFound.res, Oblig.all])
      set t := uwmSymS1iFound.res.st.toState u1 _ with ht
      have hregF : RegsPreserved uwmS1iClob u1 t := SymState.regsPreserved (by decide) u1 _
      refine ⟨t, 5, by omega, Steps.of_eq (hstH.trans hstF)
          (by simp [uwmSymS1iHead.res, uwmSymS1iFound.res]) (by simp [uwmSymS1iHead.res, uwmSymS1iFound.res]),
        by simp only [ht, SymState.toState_pc, uwmSymS1iFound.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp only [ht, SymState.toState_getReg, uwmSymS1iFound.res, RegFile.get, E.eval, BinOp.eval,
             hregH .x5 (by decide), hx5, BitVec.add_zero, List.range'_succ, List.find?_cons, beq_iff_eq.mpr hhit, Option.getD_some],
        (hregH.mono (by decide)).trans hregF (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil uwmMemS1iFound, hmemH]⟩
    · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 222) := by
        simp only [hu1, SymState.toState_pc, uwmSymS1iHead.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx22, hx27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, hslot,
          heq_iff, beq_eq_false_iff_ne.mpr hhit, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 222)) uwmS1iNext := by
        simpa [uwmS1iNext] using CodeAt.sub hcode 222 2 (by decide)
      have hstN := symRun_reloc uwmSymS1iNext uwmIndepS1iNext hsubN u1 hu1pc
        (by simp [Result.obligs, uwmSymS1iNext.res, Oblig.all])
      set u2 := uwmSymS1iNext.res.st.toState u1 _ with hu2
      have hregN : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmemN : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemS1iNext, hmemH]
      have hultF : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 (htL ly)) = false := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show i + 1 = htL ly by omega, BitVec.ult]
        simp
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 224) := by
        simp only [hu2, SymState.toState_pc, uwmSymS1iNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hregH .x5 (by decide), hregH .x8 (by decide), hx5, hx8, hultF, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubE : CodeAt image (base + BitVec.ofNat 64 (4 * 224)) uwmS1iEnd := by
        simpa [uwmS1iEnd] using CodeAt.sub hcode 224 1 (by decide)
      have hstE := symRun_reloc uwmSymS1iEnd uwmIndepS1iEnd hsubE u2 hu2pc
        (by simp [Result.obligs, uwmSymS1iEnd.res, Oblig.all])
      set t := uwmSymS1iEnd.res.st.toState u2 _ with ht
      have hregE : RegsPreserved [] u2 t := SymState.regsPreserved (by decide) u2 _
      refine ⟨t, 7, le_rfl, Steps.of_eq (hstH.trans (hstN.trans hstE))
          (by simp [uwmSymS1iHead.res, uwmSymS1iNext.res, uwmSymS1iEnd.res])
          (by simp [uwmSymS1iHead.res, uwmSymS1iNext.res, uwmSymS1iEnd.res]),
        by simp only [ht, SymState.toState_pc, uwmSymS1iEnd.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by rw [hregE .x6 (by simp), hregN .x6 (by decide), hregH .x6 (by decide), hx6]
           simp [List.range'_succ, List.find?_cons, beq_eq_false_iff_ne.mpr hhit],
        (hregH.mono (by decide)).trans ((hregN.mono (by decide)).trans (hregE.mono (by decide))
          (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil uwmMemS1iEnd, hmemN]⟩
  | succ rem ih =>
    intro i hi s hdigs hpc hx5 hx6 hx8 hx22 hx27
    have hi8 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      rw [bv_shl_ofNat_eq i 3 (by decide) (by omega), show i * 2 ^ 3 = 8 * i by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 218)) uwmS1iHead := by
      simpa [uwmS1iHead] using CodeAt.sub hcode 218 4 (by decide)
    have hoblH : uwmSymS1iHead.res.obligs s := by
      simp only [Result.obligs, uwmSymS1iHead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx5, hx27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hstH := symRun_reloc uwmSymS1iHead uwmIndepS1iHead hsubH s hpc hoblH
    set u1 := uwmSymS1iHead.res.st.toState s _ with hu1
    have hregH : RegsPreserved [.x7, .x28] s u1 := SymState.regsPreserved (by decide) s _
    have hmemH : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemS1iHead s _
    have hslot := hdigs i (by omega)
    have hdi_lt : wotsNat digs i < 64 := hdLt i (by omega)
    have heq_iff : (BitVec.ofNat 64 (wotsNat digs i) == BitVec.ofNat 64 (htW ly - 2)) =
        (wotsNat digs i == htW ly - 2) := by
      by_cases h : wotsNat digs i = htW ly - 2
      · simp [h]
      · have hne : BitVec.ofNat 64 (wotsNat digs i) ≠ BitVec.ofNat 64 (htW ly - 2) := by
          intro heq; have h1 := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact h h1
        simp [h, hne]
    by_cases hhit : wotsNat digs i = htW ly - 2
    · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 225) := by
        simp only [hu1, SymState.toState_pc, uwmSymS1iHead.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx22, hx27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, hslot,
          heq_iff, beq_iff_eq.mpr hhit, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 225)) uwmS1iFound := by
        simpa [uwmS1iFound] using CodeAt.sub hcode 225 1 (by decide)
      have hstF := symRun_reloc uwmSymS1iFound uwmIndepS1iFound hsubF u1 hu1pc
        (by simp [Result.obligs, uwmSymS1iFound.res, Oblig.all])
      set t := uwmSymS1iFound.res.st.toState u1 _ with ht
      have hregF : RegsPreserved uwmS1iClob u1 t := SymState.regsPreserved (by decide) u1 _
      refine ⟨t, 5, by omega, Steps.of_eq (hstH.trans hstF)
          (by simp [uwmSymS1iHead.res, uwmSymS1iFound.res]) (by simp [uwmSymS1iHead.res, uwmSymS1iFound.res]),
        by simp only [ht, SymState.toState_pc, uwmSymS1iFound.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp only [ht, SymState.toState_getReg, uwmSymS1iFound.res, RegFile.get, E.eval, BinOp.eval,
             hregH .x5 (by decide), hx5, BitVec.add_zero, List.range'_succ, List.find?_cons, beq_iff_eq.mpr hhit, Option.getD_some],
        (hregH.mono (by decide)).trans hregF (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil uwmMemS1iFound, hmemH]⟩
    · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 222) := by
        simp only [hu1, SymState.toState_pc, uwmSymS1iHead.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx22, hx27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, hslot,
          heq_iff, beq_eq_false_iff_ne.mpr hhit, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 222)) uwmS1iNext := by
        simpa [uwmS1iNext] using CodeAt.sub hcode 222 2 (by decide)
      have hstN := symRun_reloc uwmSymS1iNext uwmIndepS1iNext hsubN u1 hu1pc
        (by simp [Result.obligs, uwmSymS1iNext.res, Oblig.all])
      set u2 := uwmSymS1iNext.res.st.toState u1 _ with hu2
      have hregN : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmemN : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemS1iNext, hmemH]
      have hultT : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 (htL ly)) = true := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ult_eq,
          bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_true (by omega)]
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 218) := by
        simp only [hu2, SymState.toState_pc, uwmSymS1iNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hregH .x5 (by decide), hregH .x8 (by decide), hx5, hx8, hultT, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, stT, hstT_le, hstT, htpc, ht6, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) u2 (fun c hc => by rw [hmemN]; exact hdigs c hc) hu2pc
          (by simp only [hu2, SymState.toState_getReg, uwmSymS1iNext.res, RegFile.get, E.eval, BinOp.eval,
                hregH .x5 (by decide), hx5, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add])
          (by rw [hregN .x6 (by decide), hregH .x6 (by decide), hx6])
          (by rw [hregN .x8 (by decide), hregH .x8 (by decide), hx8])
          (by rw [hregN .x22 (by decide), hregH .x22 (by decide), hx22])
          (by rw [hregN .x27 (by decide), hregH .x27 (by decide), hx27])
      refine ⟨t, 6 + stT, by omega, Steps.of_eq (hstH.trans (hstN.trans hstT))
          (by simp [uwmSymS1iHead.res, uwmSymS1iNext.res]; omega)
          (by simp [uwmSymS1iHead.res, uwmSymS1iNext.res]; omega),
        htpc,
        by rw [ht6]; simp only [List.range'_succ, List.find?_cons, beq_eq_false_iff_ne.mpr hhit],
        ((hregH.mono (by decide)).trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          hregT (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemT, hmemN]⟩

/-- Zero-pad slot 21 (when `htL ly < 22`) and compute/store `step1Idx ly digs` at `ADDR_WOTS_DIGS + 176`. -/
theorem uwm_s1i_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm) (ly : Nat) (hly : ly < 4) (digs : WotsDigits)
    (hdLt : ∀ c < htL ly, wotsNat digs c < 64)
    (s : MachineState) (hdigs : WotsDigsInMem s digs (htL ly))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 213))
    (hx8  : s.getReg .x8  = BitVec.ofNat 64 (htL ly))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (htW ly - 2))
    (hx27 : s.getReg .x27 = ADDR_WOTS_DIGS) :
    ∃ t : MachineState, ∃ st : Nat,
      st ≤ 6 * htL ly + 7 ∧
      Steps image s st st t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 227) ∧
      WotsDigsInMem t digs (htL ly) ∧
      (htL ly = 21 → t.getMem (ADDR_WOTS_DIGS + 168#64) = 0#64) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly digs) ∧
      RegsPreserved uwmS1iClob s t ∧
      MemEqOutside [(0x1308, 0x1318)] s t := by
  have hLpos : 1 ≤ htL ly := by rcases ly with _ | _ | _ | _ | k <;> simp [htL]
  have hsubChk : CodeAt image (base + BitVec.ofNat 64 (4 * 213)) uwmPadChk := by
    simpa [uwmPadChk] using CodeAt.sub hcode 213 2 (by decide)
  have hstChk := symRun_reloc uwmSymPadChk uwmIndepPadChk hsubChk s hpc
    (by simp [Result.obligs, uwmSymPadChk.res, Oblig.all])
  set u0 := uwmSymPadChk.res.st.toState s _ with hu0
  have hregChk : RegsPreserved [.x5] s u0 := SymState.regsPreserved (by decide) s _
  have hmemChk : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemPadChk s _
  have hpad : ∃ u1 : MachineState, ∃ kp : Nat, kp ≤ 1 ∧ Steps image u0 kp kp u1 ∧
      u1.pc = base + BitVec.ofNat 64 (4 * 216) ∧
      WotsDigsInMem u1 digs (htL ly) ∧
      (htL ly = 21 → u1.getMem (ADDR_WOTS_DIGS + 168#64) = 0#64) ∧
      (∀ r, u1.getReg r = u0.getReg r) ∧
      MemEqOutside [(0x1308, 0x1310)] s u1 := by
    by_cases h22 : htL ly = 22
    · refine ⟨u0, 0, by omega, Steps.refl u0,
        by simp only [hu0, SymState.toState_pc, uwmSymPadChk.res, E.eval, BinOp.eval, CmpOp.eval,
             hx8, h22, show BitVec.ofNat 64 22 = 22#64 from rfl, beq_self_eq_true, ↓reduceIte]
           exact bv_reloc_off base _ _ _ rfl,
        fun c hc => by rw [hmemChk]; exact hdigs c hc,
        fun h21 => by omega, fun _ => rfl, fun a _ => hmemChk a⟩
    · have h21 : htL ly = 21 := by rcases ly with _ | _ | _ | _ | k <;> simp [htL] at h22 hly ⊢
      have hne22 : (BitVec.ofNat 64 (htL ly) == 22#64) = false := by rw [h21]; decide
      have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 215) := by
        simp only [hu0, SymState.toState_pc, uwmSymPadChk.res, E.eval, BinOp.eval, CmpOp.eval,
          hx8, hne22, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 215)) uwmPadStore := by
        simpa [uwmPadStore] using CodeAt.sub hcode 215 1 (by decide)
      have hoblP : uwmSymPadStore.res.obligs u0 := by
        simp only [Result.obligs, uwmSymPadStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hregChk .x27 (by decide), hx27, and_true]; decide
      have hstP := symRun_reloc uwmSymPadStore uwmIndepPadStore hsubP u0 hu0pc hoblP
      set u1 := uwmSymPadStore.res.st.toState u0 _ with hu1
      have hmemP : MemEqOutside [(0x1308, 0x1310)] s u1 := by
        intro a ha; have h0 := ha _ List.mem_cons_self
        rw [hu1, SymState.toState_getMem, memEval_eq_of_ne u0 _ a (by
          intro kv hkv; simp only [uwmSymPadStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hregChk .x27 (by decide), hx27] at h1
          change a.toNat = 0x1308 at h1; omega), hmemChk]
      refine ⟨u1, 1, le_rfl, Steps.of_eq hstP (by simp [uwmSymPadStore.res]) (by simp [uwmSymPadStore.res]),
        by simp only [hu1, SymState.toState_pc, uwmSymPadStore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        fun c hc => by
          rw [hmemP _ (by intro r hr; simp at hr; subst hr; left
                          rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl,
                            bv_ofNat_toNat_of_lt (by omega)]; omega)]
          exact hdigs c hc,
        fun _ => by
          simp only [hu1, SymState.toState_getMem, uwmSymPadStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hregChk .x27 (by decide), hx27, ↓reduceIte],
        fun r => SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp),
        hmemP⟩
  obtain ⟨u1, kp, hkp, hstP, hu1pc, hdigs1, hpad21, hu1_regs, hmem1⟩ := hpad
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 216)) uwmS1iInit := by
    simpa [uwmS1iInit] using CodeAt.sub hcode 216 2 (by decide)
  have hstI := symRun_reloc uwmSymS1iInit uwmIndepS1iInit hsubI u1 hu1pc
    (by simp [Result.obligs, uwmSymS1iInit.res, Oblig.all])
  set u2 := uwmSymS1iInit.res.st.toState u1 _ with hu2
  have hregI : RegsPreserved [.x5, .x6] u1 u2 := SymState.regsPreserved (by decide) u1 _
  have hmemI : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil uwmMemS1iInit u1 _
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 218) := by
    simp only [hu2, SymState.toState_pc, uwmSymS1iInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  obtain ⟨u3, stL, hstL_le, hstL, hu3pc, hu3_6, hregL, hmemL⟩ :=
    uwm_s1i_loop_spec hcode ly digs hdLt (htL ly - 1) 0 (by omega) u2
      (fun c hc => by rw [hmemI]; exact hdigs1 c hc) hu2pc
      (by simp [hu2, uwmSymS1iInit.res, RegFile.get, E.eval])
      (by simp [hu2, uwmSymS1iInit.res, RegFile.get, E.eval])
      (by rw [hregI .x8 (by decide), hu1_regs, hregChk .x8 (by decide), hx8])
      (by rw [hregI .x22 (by decide), hu1_regs, hregChk .x22 (by decide), hx22])
      (by rw [hregI .x27 (by decide), hu1_regs, hregChk .x27 (by decide), hx27])
  have hreg_s3 : RegsPreserved uwmS1iClob s u3 := fun r hr =>
    (hregL r hr).trans ((hregI.mono (by decide) r hr).trans ((hu1_regs r).trans (hregChk.mono (by decide) r hr)))
  have hu3_27 : u3.getReg .x27 = ADDR_WOTS_DIGS := by rw [hreg_s3 .x27 (by decide), hx27]
  have hsubSt : CodeAt image (base + BitVec.ofNat 64 (4 * 226)) uwmS1iStore := by
    simpa [uwmS1iStore] using CodeAt.sub hcode 226 1 (by decide)
  have hoblSt : uwmSymS1iStore.res.obligs u3 := by
    simp only [Result.obligs, uwmSymS1iStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu3_27, and_true]; decide
  have hstSt := symRun_reloc uwmSymS1iStore uwmIndepS1iStore hsubSt u3 hu3pc hoblSt
  set t := uwmSymS1iStore.res.st.toState u3 _ with ht
  have hregSt : RegsPreserved uwmS1iClob u3 t := SymState.regsPreserved (by decide) u3 _
  have hmemSt : MemEqOutside [(0x1310, 0x1318)] u3 t := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [ht, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
      intro kv hkv; simp only [uwmSymS1iStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu3_27] at h1
      change a.toNat = 0x1310 at h1; omega)]
  have hrange_eq : List.range' 0 (htL ly - 1 + 1) = List.range (htL ly) := by
    rw [show htL ly - 1 + 1 = htL ly by omega, List.range_eq_range']
  refine ⟨t, 2 + kp + 2 + stL + 1, by omega,
    Steps.of_eq (hstChk.trans (hstP.trans (hstI.trans (hstL.trans hstSt))))
      (by simp [uwmSymPadChk.res, uwmSymS1iInit.res, uwmSymS1iStore.res]; omega)
      (by simp [uwmSymPadChk.res, uwmSymS1iInit.res, uwmSymS1iStore.res]; omega),
    by simp only [ht, SymState.toState_pc, uwmSymS1iStore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
    fun c hc => by
      have hL22 := htL_le_22 ly
      rw [hmemSt _ (by intro r hr; simp at hr; subst hr; left
                       rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl,
                         bv_ofNat_toNat_of_lt (by omega)]; omega), hmemL, hmemI]
      exact hdigs1 c hc,
    fun h21 => by
      rw [hmemSt _ (by intro r hr; simp at hr; subst hr; left; decide), hmemL, hmemI]
      exact hpad21 h21,
    by simp only [ht, SymState.toState_getMem, uwmSymS1iStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
         hu3_27, hu3_6, ↓reduceIte, hrange_eq]; rfl,
    hreg_s3.trans hregSt (fun _ h => h) (fun _ h => h),
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmemSt a (by intro r hr; simp at hr; subst hr; omega), hmemL, hmemI,
        hmem1 a (by intro r hr; simp at hr; subst hr; omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsBs
