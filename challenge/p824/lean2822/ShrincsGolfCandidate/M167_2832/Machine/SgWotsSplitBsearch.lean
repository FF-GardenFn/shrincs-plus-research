import ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath

/-!
# `M167_2832` WOTS+C MitM Split Math & Shape A Binary Search (`SgWotsSplitBsearch.lean`)

Proves MitM split properties, 128-bit comparison/subtraction helpers, and the Shape A
(`ly ∈ {0, 1, 3}`) binary search & remainder/rCnt path (`insns 27..72` of `CODE_unrank_wots_mitm`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsSplitBsearch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Section 1: MitM Split Specification & 128-Bit Comparison/Subtraction Helpers -/

/-- Unique characterization of `WotsCode.mitmFindS0` from a prefix interval. -/
theorem mitmFindS0_eq_of_interval (w b l0 l1 V r s0 : Nat) (hs0 : s0 ≤ V)
    (hlo : mitmPref w b l0 l1 V s0 ≤ r) (hhi : r < mitmPref w b l0 l1 V (s0 + 1)) :
    mitmFindS0 w b l0 l1 V r 0 = (s0, r - mitmPref w b l0 l1 V s0) := by
  suffices h : ∀ d k, k + d = s0 →
      mitmFindS0 w b l0 l1 V (r - mitmPref w b l0 l1 V k) k = (s0, r - mitmPref w b l0 l1 V s0) by
    simpa [mitmPref] using h s0 0 (Nat.zero_add s0)
  intro d; induction d with
  | zero =>
    intro k hk; have hks : k = s0 := by omega
    subst hks; rw [mitmFindS0, if_pos hs0, if_pos (by rw [mitmPref] at hhi; omega)]
  | succ d' ih =>
    intro k hk
    have hks : k + 1 ≤ s0 := by omega
    have hpk1 : mitmPref w b l0 l1 V (k + 1) ≤ r :=
      le_trans (mitmPref_mono w b l0 l1 V hks) hlo
    rw [mitmFindS0, if_pos (by omega), if_neg (by rw [mitmPref] at hpk1; omega)]
    rw [show r - mitmPref w b l0 l1 V k - mitmCnt w b l0 l1 V k = r - mitmPref w b l0 l1 V (k + 1) by
      rw [mitmPref]; omega]
    exact ih (k + 1) (by omega)

/-- Exact MitM split `(s0, c0, rem, rCnt)` matching `WotsCode.unrankMitm`. -/
def mitmSplit (ly rank : Nat) : Nat × Nat × Nat × Nat :=
  let w := htW ly; let b := w - 2; let l0 := htHalfL0 ly; let l1 := htHalfL1 ly; let V := htV ly
  let p := mitmFindS0 w b l0 l1 V rank 0
  let cnt0 := mitmCnt0 w b l0 l1 V p.1
  if p.2 < cnt0 then (p.1, 0, p.2, dpAtMost w b l1 1 (V - p.1))
  else (p.1, 1, p.2 - cnt0, dpAtMost w b l1 0 (V - p.1))

theorem mitmSplit_from_cumA {ly rank lo : Nat} (hly : ly < 4) (hne2 : ly ≠ 2)
    (hlo : lo < 838) (hle : cumAVal lo ≤ rank) (hlt : rank < cumAVal (lo + 1)) :
    mitmSplit ly rank =
      (lo / 2, lo % 2, rank - cumAVal lo, dpAtMost 43 41 11 (1 - lo % 2) (418 - lo / 2)) := by
  have hsh : htW ly = 43 ∧ htHalfL0 ly = 11 ∧ htHalfL1 ly = 11 ∧ htV ly = 418 := by
    rcases ly with _ | _ | _ | _ | k <;> simp_all [htW, htHalfL0, htHalfL1, htV]
  rcases hsh with ⟨hw, hl0, hl1, hV⟩
  unfold mitmSplit; simp only [hw, hl0, hl1, hV, show 43 - 2 = 41 from rfl]
  set s0 := lo / 2
  have hs0_le : s0 ≤ 418 := by omega
  by_cases hev : lo % 2 = 0
  · have hlo_eq : lo = 2 * s0 := by omega
    have hlo_pref : mitmPref 43 41 11 11 418 s0 ≤ rank := by rwa [hlo_eq, cumAVal_even] at hle
    have hhi_mid : rank < mitmPref 43 41 11 11 418 s0 + mitmCnt0 43 41 11 11 418 s0 := by
      rwa [show lo + 1 = 2 * s0 + 1 by omega, cumAVal_odd] at hlt
    have hhi_pref : rank < mitmPref 43 41 11 11 418 (s0 + 1) := by rw [mitmPref, mitmCnt]; omega
    have hfind := mitmFindS0_eq_of_interval 43 41 11 11 418 rank s0 hs0_le hlo_pref hhi_pref
    rw [hfind]; dsimp only
    rw [if_pos (by omega), hev, hlo_eq, cumAVal_even]
  · have hodd : lo % 2 = 1 := by omega
    have hlo_eq : lo = 2 * s0 + 1 := by omega
    have hlo_mid : mitmPref 43 41 11 11 418 s0 + mitmCnt0 43 41 11 11 418 s0 ≤ rank := by
      rw [hlo_eq, cumAVal_odd] at hle; exact hle
    have hhi_pref : rank < mitmPref 43 41 11 11 418 (s0 + 1) := by
      rw [show lo + 1 = 2 * (s0 + 1) by omega, cumAVal_even] at hlt; exact hlt
    have hfind := mitmFindS0_eq_of_interval 43 41 11 11 418 rank s0 hs0_le (by omega) hhi_pref
    rw [hfind]; dsimp only
    rw [if_neg (by omega), hodd, hlo_eq, cumAVal_odd]
    simp only [Nat.sub_self, show rank - mitmPref 43 41 11 11 418 s0 - mitmCnt0 43 41 11 11 418 s0 =
      rank - (mitmPref 43 41 11 11 418 s0 + mitmCnt0 43 41 11 11 418 s0) by omega]

theorem mitmSplit_from_sb {rank s0 c0 rem : Nat} (hs0 : s0 ≤ 471) (hc0 : c0 ≤ 1)
    (hrem_eq : mitmPref 53 51 10 11 471 s0 + (if c0 = 0 then 0 else mitmCnt0 53 51 10 11 471 s0) + rem = rank)
    (hrem_lt : rem < if c0 = 0 then mitmCnt0 53 51 10 11 471 s0 else mitmCnt1 53 51 10 11 471 s0) :
    mitmSplit 2 rank = (s0, c0, rem, dpAtMost 53 51 11 (1 - c0) (471 - s0)) := by
  unfold mitmSplit; simp only [htW, htHalfL0, htHalfL1, htV, show 53 - 2 = 51 from rfl]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0 with rfl | rfl
  · simp only [↓reduceIte, Nat.add_zero] at hrem_eq hrem_lt
    have hhi : rank < mitmPref 53 51 10 11 471 (s0 + 1) := by rw [mitmPref, mitmCnt]; omega
    have hfind := mitmFindS0_eq_of_interval 53 51 10 11 471 rank s0 hs0 (by omega) hhi
    rw [hfind]; dsimp only
    rw [if_pos (by omega)]; simp [show rank - mitmPref 53 51 10 11 471 s0 = rem by omega]
  · simp only [Nat.one_ne_zero, ↓reduceIte] at hrem_eq hrem_lt
    have hhi : rank < mitmPref 53 51 10 11 471 (s0 + 1) := by rw [mitmPref, mitmCnt]; omega
    have hfind := mitmFindS0_eq_of_interval 53 51 10 11 471 rank s0 hs0 (by omega) hhi
    rw [hfind]; dsimp only
    rw [if_neg (by omega)]
    simp only [Nat.sub_self, show rank - mitmPref 53 51 10 11 471 s0 - mitmCnt0 53 51 10 11 471 s0 = rem by omega]

theorem mitmSplit_props (ly rank : Nat) (hly : ly < 4) (hrk : rank < N_HTX ly) :
    let sp := mitmSplit ly rank
    let s0 := sp.1; let c0 := sp.2.1; let rem := sp.2.2.1; let rCnt := sp.2.2.2
    s0 ≤ htV ly ∧ c0 ≤ 1 ∧ rem < 2 ^ 128 ∧ 0 < rCnt ∧ rCnt < 2 ^ 63 ∧
    rem / rCnt < dpCnt (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 ∧
    rem % rCnt < dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (1 - c0) (htV ly - s0) ∧
    unrankMitm (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) rank =
      unrankExact (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 (rem / rCnt) ++
      unrankAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (1 - c0) (htV ly - s0) (rem % rCnt) := by
  have hrk' : rank < mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) (htV ly + 1) := by
    rw [mitmPref_total ly]; exact hrk
  have hw2 : 2 ≤ htW ly := htW_ge_2 ly
  have hw54 : htW ly ≤ 54 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htW]
  have hl1 : htHalfL1 ly ≤ 11 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL1]
  have hspec : let p := mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) rank 0
      p.1 ≤ htV ly ∧ p.2 < mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) p.1 ∧
      mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) p.1 + p.2 = rank := by
    -- Direct induction via mitmFindS0
    suffices h : ∀ d s0 r, s0 + d = htV ly + 1 →
        mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) s0 + r <
          mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) (htV ly + 1) →
        let p := mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) r s0
        p.1 ≤ htV ly ∧ p.2 < mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) p.1 ∧
        mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) p.1 + p.2 =
          mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) s0 + r by
      simpa [mitmPref] using h (htV ly + 1) 0 rank (Nat.zero_add _) (by simpa [mitmPref] using hrk')
    intro d; induction d with
    | zero => intro s0 r hs0 hr; have : s0 = htV ly + 1 := by omega
              subst this; omega
    | succ d' ih =>
      intro s0 r hs0 hr
      rw [mitmFindS0, if_pos (by omega)]
      by_cases hlt : r < mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) s0
      · rw [if_pos hlt]; exact ⟨by omega, hlt, rfl⟩
      · rw [if_neg hlt]
        have hstep := ih (s0 + 1) (r - mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) s0)
          (by omega) (by rw [mitmPref]; omega)
        rw [mitmPref] at hstep; exact ⟨hstep.1, hstep.2.1, by omega⟩
  dsimp only [mitmSplit, unrankMitm]
  set p := mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) rank 0
  dsimp only at hspec
  have hp2_lt : p.2 < 2 ^ 128 := by have := hspec.2.2; have h128 : rank < 2 ^ 128 := lt_trans hrk (nhtx_lt_pow128 ly); omega
  by_cases hlt0 : p.2 < mitmCnt0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) p.1
  · rw [if_pos hlt0, if_pos hlt0]; dsimp only
    have hpos : 0 < dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) 1 (htV ly - p.1) := by
      by_contra h0; push Not at h0; have : dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) 1 (htV ly - p.1) = 0 := by omega
      unfold mitmCnt0 at hlt0; rw [this, mul_zero] at hlt0; omega
    exact ⟨hspec.1, Nat.zero_le 1, hp2_lt, hpos, dpAtMost_lt_pow63 hw2 hw54 hl1,
      (Nat.div_lt_iff_lt_mul hpos).mpr hlt0, Nat.mod_lt _ hpos, rfl⟩
  · rw [if_neg hlt0, if_neg hlt0]; dsimp only
    have hrem1 : p.2 - mitmCnt0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) p.1 <
        mitmCnt1 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) p.1 := by
      have := hspec.2.1; unfold mitmCnt at this; omega
    have hpos : 0 < dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) 0 (htV ly - p.1) := by
      by_contra h0; push Not at h0; have : dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) 0 (htV ly - p.1) = 0 := by omega
      unfold mitmCnt1 at hrem1; rw [this, mul_zero] at hrem1; omega
    exact ⟨hspec.1, le_rfl, by omega, hpos, dpAtMost_lt_pow63 hw2 hw54 hl1,
      (Nat.div_lt_iff_lt_mul hpos).mpr hrem1, Nat.mod_lt _ hpos, rfl⟩

/-- Exact 128-bit unsigned subtraction `(r_lo, r_hi) - (c_lo, c_hi)` matching `sltu/sub/sub/sub`. -/
theorem u128_sub_words {r c : Nat} (hcr : c ≤ r) (hr : r < 2 ^ 128) :
    let rLo := BitVec.ofNat 64 r
    let rHi := BitVec.ofNat 64 (r / 2 ^ 64)
    let cLo := BitVec.ofNat 64 c
    let cHi := BitVec.ofNat 64 (c / 2 ^ 64)
    let borrow := if BitVec.ult rLo cLo then (1#64 : Word) else 0#64
    rLo - cLo = BitVec.ofNat 64 (r - c) ∧
    rHi - cHi - borrow = BitVec.ofNat 64 ((r - c) / 2 ^ 64) := by
  dsimp only
  have h1 : BitVec.ofNat 64 r - BitVec.ofNat 64 c = BitVec.ofNat 64 (r - c) := by
    have hsum : BitVec.ofNat 64 (r - c) + BitVec.ofNat 64 c = BitVec.ofNat 64 r := by
      rw [bv_ofNat_add]; congr 1; omega
    rw [← hsum]; abel
  refine ⟨h1, ?_⟩
  have hrc : r / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hr)
  have hcc : c / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; omega)
  have hsubc : (r - c) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; omega)
  have hr_eq := Nat.div_add_mod r (2 ^ 64)
  have hc_eq := Nat.div_add_mod c (2 ^ 64)
  have hrc_eq := Nat.div_add_mod (r - c) (2 ^ 64)
  have hrm := Nat.mod_lt r (by decide : 0 < 2 ^ 64)
  have hcm := Nat.mod_lt c (by decide : 0 < 2 ^ 64)
  have hult : BitVec.ult (BitVec.ofNat 64 r) (BitVec.ofNat 64 c) = true ↔ r % 2 ^ 64 < c % 2 ^ 64 := by
    rw [bv_ult_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  by_cases hlt : r % 2 ^ 64 < c % 2 ^ 64
  · rw [if_pos (hult.mpr hlt)]
    have hdiv : (r - c) / 2 ^ 64 + c / 2 ^ 64 + 1 = r / 2 ^ 64 := by omega
    have hsum : BitVec.ofNat 64 ((r - c) / 2 ^ 64) + BitVec.ofNat 64 (c / 2 ^ 64) + 1#64 =
        BitVec.ofNat 64 (r / 2 ^ 64) := by
      rw [bv_ofNat_add, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, hdiv]
    rw [← hsum]; abel
  · rw [if_neg (mt hult.mp hlt), BitVec.sub_zero]
    have hdiv : (r - c) / 2 ^ 64 + c / 2 ^ 64 = r / 2 ^ 64 := by omega
    have hsum : BitVec.ofNat 64 ((r - c) / 2 ^ 64) + BitVec.ofNat 64 (c / 2 ^ 64) =
        BitVec.ofNat 64 (r / 2 ^ 64) := by rw [bv_ofNat_add, hdiv]
    rw [← hsum]; abel

theorem u128_lt_hi_lo {r c : Nat} (_hr : r < 2 ^ 128) (_hc : c < 2 ^ 128) :
    r < c ↔ r / 2 ^ 64 < c / 2 ^ 64 ∨ (r / 2 ^ 64 = c / 2 ^ 64 ∧ r % 2 ^ 64 < c % 2 ^ 64) := by
  have h1 := Nat.div_add_mod r (2 ^ 64); have h2 := Nat.div_add_mod c (2 ^ 64)
  have hm1 := Nat.mod_lt r (by decide : 0 < 2 ^ 64); have hm2 := Nat.mod_lt c (by decide : 0 < 2 ^ 64)
  omega


/-! ### Section 2: Basic Blocks for Shape A Binary Search & Finish (`27..72`) -/

private def uwmBsInit : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 27).take 3
private def uwmBsChk  : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 30).take 3
private def uwmBsCmp0 : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 33).take 7
private def uwmBsCmp1 : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 40).take 1
private def uwmBsCmp2 : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 41).take 1
private def uwmBsLo   : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 42).take 2
private def uwmBsHi   : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 44).take 2
private def uwmBsD0   : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 46).take 7
private def uwmBsD1   : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 53).take 10
private def uwmBsD2   : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 63).take 10

shrincs_block uwmBsInitSym := symRun {} uwmBsInit 0x1000#64 6
shrincs_block uwmBsChkSym  := symRun {} uwmBsChk  0x1000#64 6
shrincs_block uwmBsCmp0Sym := symRun {} uwmBsCmp0 0x1000#64 12
shrincs_block uwmBsCmp1Sym := symRun {} uwmBsCmp1 0x1000#64 4
shrincs_block uwmBsCmp2Sym := symRun {} uwmBsCmp2 0x1000#64 4
shrincs_block uwmBsLoSym   := symRun {} uwmBsLo   0x1000#64 5
shrincs_block uwmBsHiSym   := symRun {} uwmBsHi   0x1000#64 5
shrincs_block uwmBsD0Sym   := symRun {} uwmBsD0   0x1000#64 12
shrincs_block uwmBsD1Sym   := symRun {} uwmBsD1   0x1000#64 15
shrincs_block uwmBsD2Sym   := symRun {} uwmBsD2   0x1000#64 15

private theorem uwmIndepBsInit : allPcIndep uwmBsInit = true := rfl
private theorem uwmIndepBsChk  : allPcIndep uwmBsChk  = true := rfl
private theorem uwmIndepBsCmp0 : allPcIndep uwmBsCmp0 = true := rfl
private theorem uwmIndepBsCmp1 : allPcIndep uwmBsCmp1 = true := rfl
private theorem uwmIndepBsCmp2 : allPcIndep uwmBsCmp2 = true := rfl
private theorem uwmIndepBsLo   : allPcIndep uwmBsLo   = true := rfl
private theorem uwmIndepBsHi   : allPcIndep uwmBsHi   = true := rfl
private theorem uwmIndepBsD0   : allPcIndep uwmBsD0   = true := rfl
private theorem uwmIndepBsD1   : allPcIndep uwmBsD1   = true := rfl
private theorem uwmIndepBsD2   : allPcIndep uwmBsD2   = true := rfl

/-- Registers preserved across the entire split phase (`x1, x2`, `s0..s6`, `s9..s11` after meta load). -/
def uwmSplitKeepClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24, .x28, .x29, .x30, .x31]

private def uwmBsClob   : List Reg := [.x5, .x6, .x28, .x29, .x30, .x31]
private def uwmBsD0Clob : List Reg := [.x23, .x24, .x28, .x29, .x30, .x31]
private def uwmBsD1Clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12]
private def uwmBsD2Clob : List Reg := [.x5, .x6, .x7, .x12, .x28]

private theorem uwmPresBsInit : regFilePreserved uwmSplitKeepClob uwmBsInitSym.res.st.regs = true := rfl
private theorem uwmPresBsChk  : regFilePreserved [.x28, .x29]     uwmBsChkSym.res.st.regs  = true := rfl
private theorem uwmPresBsCmp0 : regFilePreserved [.x28, .x29, .x30, .x31] uwmBsCmp0Sym.res.st.regs = true := rfl
private theorem uwmPresBsCmp1 : regFilePreserved []               uwmBsCmp1Sym.res.st.regs = true := rfl
private theorem uwmPresBsCmp2 : regFilePreserved []               uwmBsCmp2Sym.res.st.regs = true := rfl
private theorem uwmPresBsLo   : regFilePreserved [.x5]            uwmBsLoSym.res.st.regs   = true := rfl
private theorem uwmPresBsHi   : regFilePreserved [.x6]            uwmBsHiSym.res.st.regs   = true := rfl
private theorem uwmPresBsD0   : regFilePreserved uwmBsD0Clob      uwmBsD0Sym.res.st.regs   = true := rfl
private theorem uwmPresBsD1   : regFilePreserved uwmBsD1Clob      uwmBsD1Sym.res.st.regs   = true := rfl
private theorem uwmPresBsD2   : regFilePreserved uwmBsD2Clob      uwmBsD2Sym.res.st.regs   = true := rfl

private theorem uwmMemBsInit : uwmBsInitSym.res.st.mem = [] := rfl
private theorem uwmMemBsChk  : uwmBsChkSym.res.st.mem  = [] := rfl
private theorem uwmMemBsCmp0 : uwmBsCmp0Sym.res.st.mem = [] := rfl
private theorem uwmMemBsCmp1 : uwmBsCmp1Sym.res.st.mem = [] := rfl
private theorem uwmMemBsCmp2 : uwmBsCmp2Sym.res.st.mem = [] := rfl
private theorem uwmMemBsLo   : uwmBsLoSym.res.st.mem   = [] := rfl
private theorem uwmMemBsHi   : uwmBsHiSym.res.st.mem   = [] := rfl
private theorem uwmMemBsD0   : uwmBsD0Sym.res.st.mem   = [] := rfl
private theorem uwmMemBsD1   : uwmBsD1Sym.res.st.mem   = [] := rfl
private theorem uwmMemBsD2   : uwmBsD2Sym.res.st.mem   = [] := rfl

theorem sh_1 : ((1#64 : Word).toNat % 64) = 1 := rfl
theorem sh_7 : ((7#64 : Word).toNat % 64) = 7 := rfl

/-! ### Section 3: Shape A Binary Search Loop (`uwm_bsearch`, insns `30..45`) -/

private theorem uwm_bsearch_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm) (rank : Nat) (hrk : rank < N_HTX 0) :
    ∀ (d lo hi : Nat), hi - lo ≤ d → lo < hi → hi ≤ 838 →
    cumAVal lo ≤ rank → rank < cumAVal hi →
    ∀ (s : MachineState),
      s.pc = base + 0x78#64 →
      CumATableAt s →
      s.getReg .x5 = BitVec.ofNat 64 lo →
      s.getReg .x6 = BitVec.ofNat 64 hi →
      s.getReg .x7 = ADDR_CUM_A →
      s.getReg .x11 = BitVec.ofNat 64 rank →
      s.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) →
      ∃ st cyc t lo',
        Steps image s st cyc t ∧
        cyc ≤ 16 * d + 3 ∧
        t.pc = base + 0xb8#64 ∧
        RegsPreserved uwmBsClob s t ∧
        MemEqOutside [] s t ∧
        lo' < 838 ∧ cumAVal lo' ≤ rank ∧ rank < cumAVal (lo' + 1) ∧
        t.getReg .x5 = BitVec.ofNat 64 lo' ∧
        t.getReg .x7 = ADDR_CUM_A := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hr128 : rank < 2 ^ 128 := lt_trans hrk (nhtx_lt_pow128 0)
  have hr_hi_lt : rank / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hr128)
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hle hlt hhi hcmLo hcmHi s hpc hcum h5 h6 h7 h11 h12
    -- Chk: 30..32
    have hblkChk := symRun_reloc uwmBsChkSym uwmIndepBsChk (CodeAt.sub hcode 30 3 (by decide)) s hpc (by trivial)
    set s1 := uwmBsChkSym.res.st.toState s (uwmBsChkSym.res.pc.eval s + ((base + 0x78#64) - 0x1000#64))
    have hs1_mem : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemBsChk s _
    have hs1_pres : RegsPreserved [.x28, .x29] s s1 := regsPreserved_of_sym uwmPresBsChk s _
    have hdiff : s.getReg .x6 - s.getReg .x5 = BitVec.ofNat 64 (hi - lo) := by
      rw [h6, h5, bv_ofNat_sub (by omega) (by omega)]
    by_cases hdone : hi - lo = 1
    · have hs1_pc : s1.pc = base + 0xb8#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmBsChkSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hdiff, hdone]; rfl)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x78#64 0x1040#64 0xb8#64 (by decide)
      refine ⟨_, _, s1, lo, hblkChk, by dsimp only [uwmBsChkSym.res]; omega, hs1_pc,
        hs1_pres.sgWeaken (by decide), hs1_mem, by omega, hcmLo, by rwa [show lo + 1 = hi by omega],
        (hs1_pres .x5 (by simp)).trans h5, (hs1_pres .x7 (by simp)).trans h7⟩
    · have hs1_pc : s1.pc = base + 0x84#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmBsChkSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hdiff]
                                 simp only [beq_eq_false_iff_ne, ne_eq]
                                 intro heq; have := congrArg BitVec.toNat heq
                                 rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x78#64 0x100c#64 0x84#64 (by decide)
      set mid := (lo + hi) / 2
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      have hs1_5  : s1.getReg .x5  = BitVec.ofNat 64 lo := (hs1_pres .x5 (by simp)).trans h5
      have hs1_6  : s1.getReg .x6  = BitVec.ofNat 64 hi := (hs1_pres .x6 (by simp)).trans h6
      have hs1_7  : s1.getReg .x7  = ADDR_CUM_A := (hs1_pres .x7 (by simp)).trans h7
      have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 rank := (hs1_pres .x11 (by simp)).trans h11
      have hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) := (hs1_pres .x12 (by simp)).trans h12
      have hmid_bv : (s1.getReg .x5 + s1.getReg .x6) >>> 1 = BitVec.ofNat 64 mid := by
        rw [hs1_5, hs1_6, bv_ofNat_add]; apply BitVec.eq_of_toNat_eq
        rw [bv_shr_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; rfl
      have hmid16 : (s1.getReg .x5 + s1.getReg .x6) >>> 1 <<< 4 = BitVec.ofNat 64 (16 * mid) := by
        rw [hmid_bv]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
      have haddr0_nat : (ADDR_CUM_A + BitVec.ofNat 64 (16 * mid)).toNat = 0x40000 + 16 * mid := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
      have haddr8_nat : (ADDR_CUM_A + BitVec.ofNat 64 (16 * mid) + 8#64).toNat = 0x40000 + 16 * mid + 8 := by
        rw [BitVec.toNat_add, haddr0_nat, show (8#64 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      -- Cmp0: 33..39
      have hblkC0 := symRun_reloc uwmBsCmp0Sym uwmIndepBsCmp0 (CodeAt.sub hcode 33 7 (by decide)) s1 hs1_pc
        (by dsimp only [Result.obligs, Oblig.all, uwmBsCmp0Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
            rw [sh_1, sh_4, hs1_7, hmid16, BitVec.add_zero]
            exact ⟨accessValid_of_align8 (by rw [haddr8_nat]; omega) (by rw [haddr8_nat]; omega),
                   accessValid_of_align8 (by rw [haddr0_nat]; omega) (by rw [haddr0_nat]; omega)⟩)
      set s2 := uwmBsCmp0Sym.res.st.toState s1 (uwmBsCmp0Sym.res.pc.eval s1 + ((base + 0x84#64) - 0x1000#64))
      have hs2_mem : MemEqOutside [] s1 s2 := memEqOutside_of_sym_empty uwmMemBsCmp0 s1 _
      have hs2_pres : RegsPreserved [.x28, .x29, .x30, .x31] s1 s2 := regsPreserved_of_sym uwmPresBsCmp0 s1 _
      have hcm_mid : cumAVal mid < 2 ^ 128 := cumAVal_lt_pow128 (by omega)
      have hcm_hi_lt : cumAVal mid / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hcm_mid)
      have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 mid := by
        rw [SymState.toState_getReg]; dsimp only [uwmBsCmp0Sym.res, RegFile.get, E.eval, BinOp.eval]
        rw [sh_1]; exact hmid_bv
      have hs2_30 : s2.getReg .x30 = BitVec.ofNat 64 (cumAVal mid) := by
        rw [SymState.toState_getReg]; dsimp only [uwmBsCmp0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
        rw [sh_1, sh_4, hs1_7, hmid16, hs1_mem _ (by simp)]
        exact (hcum mid (by omega)).1
      have hs2_31 : s2.getReg .x31 = BitVec.ofNat 64 (cumAVal mid / 2 ^ 64) := by
        rw [SymState.toState_getReg]; dsimp only [uwmBsCmp0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
        rw [sh_1, sh_4, hs1_7, hmid16, hs1_mem _ (by simp), BitVec.add_assoc,
          show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
        exact (hcum mid (by omega)).2
      -- Branch dispatch: rank < cumAVal mid -> hi := mid (uwmBsHi), else lo := mid (uwmBsLo)
      have hhi_ult : BitVec.ult (s1.getReg .x12) (s2.getReg .x31) = true ↔ rank / 2 ^ 64 < cumAVal mid / 2 ^ 64 := by
        rw [bv_ult_iff, hs1_12, hs2_31, bv_ofNat_toNat_of_lt hr_hi_lt, bv_ofNat_toNat_of_lt hcm_hi_lt]
      have hhi_eq : (s1.getReg .x12 == s2.getReg .x31) = true ↔ rank / 2 ^ 64 = cumAVal mid / 2 ^ 64 := by
        rw [beq_iff_eq, hs1_12, hs2_31]
        constructor
        · intro heq; have := congrArg BitVec.toNat heq; rwa [bv_ofNat_toNat_of_lt hr_hi_lt, bv_ofNat_toNat_of_lt hcm_hi_lt] at this
        · intro heq; rw [heq]
      have hlo_ult : BitVec.ult (s1.getReg .x11) (s2.getReg .x30) = true ↔ rank % 2 ^ 64 < cumAVal mid % 2 ^ 64 := by
        rw [bv_ult_iff, hs1_11, hs2_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hstep_branch :
          ∃ stB cycB sN, Steps image s2 stB cycB sN ∧ cycB ≤ 5 ∧ sN.pc = base + 0x78#64 ∧
            RegsPreserved [.x5, .x6] s2 sN ∧ MemEqOutside [] s2 sN ∧
            sN.getReg .x5 = BitVec.ofNat 64 (if rank < cumAVal mid then lo else mid) ∧
            sN.getReg .x6 = BitVec.ofNat 64 (if rank < cumAVal mid then mid else hi) := by
        have hgo_hi : ∀ sB, sB.pc = base + 0xb0#64 → sB.getReg .x28 = BitVec.ofNat 64 mid →
            sB.getReg .x5 = BitVec.ofNat 64 lo →
            ∃ sN, Steps image sB 2 2 sN ∧ sN.pc = base + 0x78#64 ∧
              RegsPreserved [.x5, .x6] sB sN ∧ MemEqOutside [] sB sN ∧
              sN.getReg .x5 = BitVec.ofNat 64 lo ∧ sN.getReg .x6 = BitVec.ofNat 64 mid := by
          intro sB hBpc hB28 hB5
          have hblk := symRun_reloc uwmBsHiSym uwmIndepBsHi (CodeAt.sub hcode 44 2 (by decide)) sB hBpc (by trivial)
          set sN := uwmBsHiSym.res.st.toState sB (uwmBsHiSym.res.pc.eval sB + ((base + 0xb0#64) - 0x1000#64))
          have hNpc : sN.pc = base + 0x78#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmBsHiSym.res, E.eval]
            exact bv_reloc_off base 0xb0#64 0xfc8#64 0x78#64 (by decide)
          have hNpres : RegsPreserved [.x6] sB sN := regsPreserved_of_sym uwmPresBsHi sB _
          exact ⟨sN, hblk, hNpc, hNpres.sgWeaken (by decide), memEqOutside_of_sym_empty uwmMemBsHi sB _,
            (hNpres .x5 (by simp)).trans hB5,
            by rw [SymState.toState_getReg]; dsimp only [uwmBsHiSym.res, RegFile.get, E.eval]; exact hB28⟩
        have hgo_lo : ∀ sB, sB.pc = base + 0xa8#64 → sB.getReg .x28 = BitVec.ofNat 64 mid →
            sB.getReg .x6 = BitVec.ofNat 64 hi →
            ∃ sN, Steps image sB 2 2 sN ∧ sN.pc = base + 0x78#64 ∧
              RegsPreserved [.x5, .x6] sB sN ∧ MemEqOutside [] sB sN ∧
              sN.getReg .x5 = BitVec.ofNat 64 mid ∧ sN.getReg .x6 = BitVec.ofNat 64 hi := by
          intro sB hBpc hB28 hB6
          have hblk := symRun_reloc uwmBsLoSym uwmIndepBsLo (CodeAt.sub hcode 42 2 (by decide)) sB hBpc (by trivial)
          set sN := uwmBsLoSym.res.st.toState sB (uwmBsLoSym.res.pc.eval sB + ((base + 0xa8#64) - 0x1000#64))
          have hNpc : sN.pc = base + 0x78#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmBsLoSym.res, E.eval]
            exact bv_reloc_off base 0xa8#64 0xfd0#64 0x78#64 (by decide)
          have hNpres : RegsPreserved [.x5] sB sN := regsPreserved_of_sym uwmPresBsLo sB _
          exact ⟨sN, hblk, hNpc, hNpres.sgWeaken (by decide), memEqOutside_of_sym_empty uwmMemBsLo sB _,
            by rw [SymState.toState_getReg]; dsimp only [uwmBsLoSym.res, RegFile.get, E.eval]; exact hB28,
            (hNpres .x6 (by simp)).trans hB6⟩
        have hs2_5 : s2.getReg .x5 = BitVec.ofNat 64 lo := (hs2_pres .x5 (by simp)).trans hs1_5
        have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 hi := (hs2_pres .x6 (by simp)).trans hs1_6
        have hs2_11 : s2.getReg .x11 = s1.getReg .x11 := hs2_pres .x11 (by simp)
        have hs2_12 : s2.getReg .x12 = s1.getReg .x12 := hs2_pres .x12 (by simp)
        by_cases h1 : rank / 2 ^ 64 < cumAVal mid / 2 ^ 64
        · have hrc : rank < cumAVal mid := (u128_lt_hi_lo hr128 hcm_mid).mpr (Or.inl h1)
          have hs2_pc : s2.pc = base + 0xb0#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmBsCmp0Sym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                    change BitVec.ult (s1.getReg .x12) (s2.getReg .x31) = true; exact hhi_ult.mpr h1)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x84#64 0x102c#64 0xb0#64 (by decide)
          obtain ⟨sN, hst, hpcN, hprN, hmN, h5N, h6N⟩ := hgo_hi s2 hs2_pc hs2_28 hs2_5
          exact ⟨_, _, sN, hst, by decide, hpcN, hprN, hmN, by rw [if_pos hrc]; exact h5N, by rw [if_pos hrc]; exact h6N⟩
        · have hs2_pc : s2.pc = base + 0xa0#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmBsCmp0Sym.res]
            rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                                            change BitVec.ult (s1.getReg .x12) (s2.getReg .x31) ≠ true
                                                            exact mt hhi_ult.mp h1))]
            dsimp only [E.eval]; exact bv_reloc_off base 0x84#64 0x101c#64 0xa0#64 (by decide)
          have hblkC1 := symRun_reloc uwmBsCmp1Sym uwmIndepBsCmp1 (CodeAt.sub hcode 40 1 (by decide)) s2 hs2_pc (by trivial)
          set s3 := uwmBsCmp1Sym.res.st.toState s2 (uwmBsCmp1Sym.res.pc.eval s2 + ((base + 0xa0#64) - 0x1000#64))
          have hs3_mem : MemEqOutside [] s2 s3 := memEqOutside_of_sym_empty uwmMemBsCmp1 s2 _
          have hs3_pres : RegsPreserved [] s2 s3 := regsPreserved_of_sym uwmPresBsCmp1 s2 _
          by_cases h2 : rank / 2 ^ 64 = cumAVal mid / 2 ^ 64
          · have hs3_pc : s3.pc = base + 0xa4#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmBsCmp1Sym.res]
              rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_12, bne_eq_false_iff_eq]
                                       exact beq_iff_eq.mp (hhi_eq.mpr h2))]
              dsimp only [E.eval]; exact bv_reloc_off base 0xa0#64 0x1004#64 0xa4#64 (by decide)
            have hblkC2 := symRun_reloc uwmBsCmp2Sym uwmIndepBsCmp2 (CodeAt.sub hcode 41 1 (by decide)) s3 hs3_pc (by trivial)
            set s4 := uwmBsCmp2Sym.res.st.toState s3 (uwmBsCmp2Sym.res.pc.eval s3 + ((base + 0xa4#64) - 0x1000#64))
            have hs4_mem : MemEqOutside [] s3 s4 := memEqOutside_of_sym_empty uwmMemBsCmp2 s3 _
            have hs4_pres : RegsPreserved [] s3 s4 := regsPreserved_of_sym uwmPresBsCmp2 s3 _
            have hs3_11 : s3.getReg .x11 = s1.getReg .x11 := (hs3_pres .x11 (by simp)).trans hs2_11
            have hs3_30 : s3.getReg .x30 = s2.getReg .x30 := hs3_pres .x30 (by simp)
            by_cases h3 : rank % 2 ^ 64 < cumAVal mid % 2 ^ 64
            · have hrc : rank < cumAVal mid := (u128_lt_hi_lo hr128 hcm_mid).mpr (Or.inr ⟨h2, h3⟩)
              have hs4_pc : s4.pc = base + 0xb0#64 := by
                rw [SymState.toState_pc]; dsimp only [uwmBsCmp2Sym.res]
                rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs3_11, hs3_30]; exact hlo_ult.mpr h3)]
                dsimp only [E.eval]; exact bv_reloc_off base 0xa4#64 0x100c#64 0xb0#64 (by decide)
              obtain ⟨sN, hst, hpcN, hprN, hmN, h5N, h6N⟩ := hgo_hi s4 hs4_pc
                ((hs4_pres .x28 (by simp)).trans ((hs3_pres .x28 (by simp)).trans hs2_28))
                ((hs4_pres .x5 (by simp)).trans ((hs3_pres .x5 (by simp)).trans hs2_5))
              exact ⟨_, _, sN, (hblkC1.trans hblkC2).trans hst, by dsimp only [uwmBsCmp1Sym.res, uwmBsCmp2Sym.res]; decide,
                hpcN, (((hs3_pres.sgWeaken (by simp)).sgComp (hs4_pres.sgWeaken (by simp))).sgComp hprN),
                (hs3_mem.trans hs4_mem).trans hmN, by rw [if_pos hrc]; exact h5N, by rw [if_pos hrc]; exact h6N⟩
            · have hrc : ¬ rank < cumAVal mid := fun h => by
                rcases (u128_lt_hi_lo hr128 hcm_mid).mp h with ha | ⟨_, hb⟩; exact h1 ha; exact h3 hb
              have hs4_pc : s4.pc = base + 0xa8#64 := by
                rw [SymState.toState_pc]; dsimp only [uwmBsCmp2Sym.res]
                rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval]; rw [hs3_11, hs3_30]; exact mt hlo_ult.mp h3))]
                dsimp only [E.eval]; exact bv_reloc_off base 0xa4#64 0x1004#64 0xa8#64 (by decide)
              obtain ⟨sN, hst, hpcN, hprN, hmN, h5N, h6N⟩ := hgo_lo s4 hs4_pc
                ((hs4_pres .x28 (by simp)).trans ((hs3_pres .x28 (by simp)).trans hs2_28))
                ((hs4_pres .x6 (by simp)).trans ((hs3_pres .x6 (by simp)).trans hs2_6))
              exact ⟨_, _, sN, (hblkC1.trans hblkC2).trans hst, by dsimp only [uwmBsCmp1Sym.res, uwmBsCmp2Sym.res]; decide,
                hpcN, (((hs3_pres.sgWeaken (by simp)).sgComp (hs4_pres.sgWeaken (by simp))).sgComp hprN),
                (hs3_mem.trans hs4_mem).trans hmN, by rw [if_neg hrc]; exact h5N, by rw [if_neg hrc]; exact h6N⟩
          · have hrc : ¬ rank < cumAVal mid := fun h => by
              rcases (u128_lt_hi_lo hr128 hcm_mid).mp h with ha | ⟨hb, _⟩; exact h1 ha; exact h2 hb
            have hs3_pc : s3.pc = base + 0xa8#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmBsCmp1Sym.res]
              rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_12, bne_iff_ne, ne_eq]
                                      exact fun heq => h2 (hhi_eq.mp (beq_iff_eq.mpr heq)))]
              dsimp only [E.eval]; exact bv_reloc_off base 0xa0#64 0x1008#64 0xa8#64 (by decide)
            obtain ⟨sN, hst, hpcN, hprN, hmN, h5N, h6N⟩ := hgo_lo s3 hs3_pc
              ((hs3_pres .x28 (by simp)).trans hs2_28) ((hs3_pres .x6 (by simp)).trans hs2_6)
            exact ⟨_, _, sN, hblkC1.trans hst, by dsimp only [uwmBsCmp1Sym.res]; decide,
              hpcN, (hs3_pres.sgWeaken (by simp)).sgComp hprN, hs3_mem.trans hmN,
              by rw [if_neg hrc]; exact h5N, by rw [if_neg hrc]; exact h6N⟩
      obtain ⟨stB, cycB, sN, hstepsB, hcycB, hNpc, hNpres2, hNmem2, hN5, hN6⟩ := hstep_branch
      have hNmem : MemEqOutside [] s sN := (hs1_mem.trans hs2_mem).trans hNmem2
      have hNpres : RegsPreserved uwmBsClob s sN :=
        ((hs1_pres.sgWeaken (by decide)).sgComp (hs2_pres.sgWeaken (by decide))).sgComp (hNpres2.sgWeaken (by decide))
      have hNcum : CumATableAt sN := hcum.of_memEqOutside hNmem (by simp)
      set loN := if rank < cumAVal mid then lo else mid
      set hiN := if rank < cumAVal mid then mid else hi
      have hdiff_lt : hiN - loN < d := by dsimp only [loN, hiN]; split_ifs <;> omega
      obtain ⟨stR, cycR, t, lo', hstepsR, hcycR, htpc, htpres, htmem, hlo'_lt, hlo'_le, hlo'_gt, ht5, ht7⟩ :=
        ih (hiN - loN) hdiff_lt loN hiN le_rfl (by dsimp only [loN, hiN]; split_ifs <;> omega)
          (by dsimp only [loN, hiN]; split_ifs <;> omega)
          (by dsimp only [loN]; split_ifs with h; exact hcmLo; omega)
          (by dsimp only [hiN]; split_ifs with h; exact h; exact hcmHi)
          sN hNpc hNcum hN5 hN6 ((hNpres .x7 (by simp [uwmBsClob])).trans h7)
          ((hNpres .x11 (by simp [uwmBsClob])).trans h11) ((hNpres .x12 (by simp [uwmBsClob])).trans h12)
      refine ⟨_, _, t, lo', ((hblkChk.trans hblkC0).trans hstepsB).trans hstepsR, ?_, htpc,
        hNpres.sgComp htpres, hNmem.trans htmem, hlo'_lt, hlo'_le, hlo'_gt, ht5, ht7⟩
      dsimp only [uwmBsChkSym.res, uwmBsCmp0Sym.res]; omega

/-! ### Section 4: Shape A Complete Split Phase (`base + 0x6c` → `base + 0x1f0`) -/

/-- Complete Shape A (`ly ∈ {0, 1, 3}`) binary search & remainder/rCnt computation (`insns 27..72`). -/
theorem uwm_bsearch_phase {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (ly rank : Nat) (hly : ly < 4) (hly2 : ly ≠ 2) (hrk : rank < N_HTX ly)
    (s1 : MachineState) (hs1_pc : s1.pc = base + 0x6c#64)
    (hdpA : Dp0TableAt s1 ADDR_DP0_A 11 43 418)
    (hcum : CumATableAt s1)
    (hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 rank)
    (hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64))
    (hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 (htV ly))
    (hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 (htW ly - 2)) :
    ∃ st cyc t,
      Steps image s1 st cyc t ∧
      cyc ≤ 18500 ∧
      t.pc = base + 0x1f0#64 ∧
      RegsPreserved uwmSplitKeepClob s1 t ∧
      MemEqOutside [] s1 t ∧
      let sp := mitmSplit ly rank
      t.getReg .x23 = BitVec.ofNat 64 sp.1 ∧
      t.getReg .x24 = BitVec.ofNat 64 sp.2.1 ∧
      t.getReg .x10 = BitVec.ofNat 64 sp.2.2.1 ∧
      t.getReg .x11 = BitVec.ofNat 64 (sp.2.2.1 / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 sp.2.2.2 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hrk0 : rank < N_HTX 0 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [N_HTX]
  have hV418 : htV ly = 418 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htV]
  have hb41 : htW ly - 2 = 41 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htW]
  -- BsInit: 27..29
  have hblkBI := symRun_reloc uwmBsInitSym uwmIndepBsInit (CodeAt.sub hcode 27 3 (by decide)) s1 hs1_pc (by trivial)
  set s2 := uwmBsInitSym.res.st.toState s1 (uwmBsInitSym.res.pc.eval s1 + ((base + 0x6c#64) - 0x1000#64))
  have hs2_pc : s2.pc = base + 0x78#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmBsInitSym.res, E.eval]
    exact bv_reloc_off base 0x6c#64 0x100c#64 0x78#64 (by decide)
  have hs2_mem : MemEqOutside [] s1 s2 := memEqOutside_of_sym_empty uwmMemBsInit s1 _
  have hs2_pres : RegsPreserved uwmSplitKeepClob s1 s2 := regsPreserved_of_sym uwmPresBsInit s1 _
  have hs2_cum : CumATableAt s2 := hcum.of_memEqOutside hs2_mem (by simp)
  -- Bsearch: 30..45
  obtain ⟨stB, cycB, s3, lo, hstepsB, hcycB, hs3_pc, hs3_pres2, hs3_mem2, hlo_lt, hlo_le, hlo_gt, hs3_5, hs3_7⟩ :=
    uwm_bsearch_loop hcode rank hrk0 838 0 838 le_rfl (by decide) le_rfl
      (by simp [cumAVal, mitmPref]) (by rw [cumAVal_838]; exact hrk0) s2 hs2_pc hs2_cum
      rfl rfl rfl
      (by rw [SymState.toState_getReg]; dsimp only [uwmBsInitSym.res, RegFile.get, E.eval]; exact hs1_11)
      (by rw [SymState.toState_getReg]; dsimp only [uwmBsInitSym.res, RegFile.get, E.eval]; exact hs1_12)
  have hs3_mem_s : MemEqOutside [] s1 s3 := hs2_mem.trans hs3_mem2
  have hs3_pres1 : RegsPreserved uwmSplitKeepClob s1 s3 := hs2_pres.sgComp (hs3_pres2.sgWeaken (by decide))
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 rank :=
    (hs3_pres2 .x11 (by simp [uwmBsClob])).trans (by rw [SymState.toState_getReg]; dsimp only [uwmBsInitSym.res, RegFile.get, E.eval]; exact hs1_11)
  have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) :=
    (hs3_pres2 .x12 (by simp [uwmBsClob])).trans (by rw [SymState.toState_getReg]; dsimp only [uwmBsInitSym.res, RegFile.get, E.eval]; exact hs1_12)
  -- BsD0: 46..52 (s7 = lo/2, s8 = lo%2, load cum_lo/hi, sltu borrow)
  have hlo16 : BitVec.ofNat 64 lo <<< 4 = BitVec.ofNat 64 (16 * lo) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have hlo_addr0 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * lo)).toNat = 0x40000 + 16 * lo := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
  have hlo_addr8 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * lo) + 8#64).toNat = 0x40000 + 16 * lo + 8 := by
    rw [BitVec.toNat_add, hlo_addr0, show (8#64 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hblkD0 := symRun_reloc uwmBsD0Sym uwmIndepBsD0 (CodeAt.sub hcode 46 7 (by decide)) s3 hs3_pc
    (by dsimp only [Result.obligs, Oblig.all, uwmBsD0Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sh_4, hs3_5, hs3_7, hlo16, BitVec.add_zero]
        exact ⟨accessValid_of_align8 (by rw [hlo_addr8]; omega) (by rw [hlo_addr8]; omega),
               accessValid_of_align8 (by rw [hlo_addr0]; omega) (by rw [hlo_addr0]; omega)⟩)
  set s4 := uwmBsD0Sym.res.st.toState s3 (uwmBsD0Sym.res.pc.eval s3 + ((base + 0xb8#64) - 0x1000#64))
  have hs4_pc : s4.pc = base + 0xd4#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmBsD0Sym.res, E.eval]
    exact bv_reloc_off base 0xb8#64 0x101c#64 0xd4#64 (by decide)
  have hs4_mem3 : MemEqOutside [] s3 s4 := memEqOutside_of_sym_empty uwmMemBsD0 s3 _
  have hs4_pres3 : RegsPreserved uwmBsD0Clob s3 s4 := regsPreserved_of_sym uwmPresBsD0 s3 _
  have hs4_23 : s4.getReg .x23 = BitVec.ofNat 64 (lo / 2) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsD0Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh_1, hs3_5]; apply BitVec.eq_of_toNat_eq
    rw [bv_shr_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; rfl
  have hs4_24 : s4.getReg .x24 = BitVec.ofNat 64 (lo % 2) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsD0Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs3_5]; apply BitVec.eq_of_toNat_eq
    rw [show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl,
      bv_and_mask_toNat _ 1 (by decide), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; rfl
  have hs4_30 : s4.getReg .x30 = BitVec.ofNat 64 (cumAVal lo) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsD0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_4, hs3_5, hs3_7, hlo16, hs3_mem_s _ (by simp)]
    exact (hcum lo (by omega)).1
  have hs4_31 : s4.getReg .x31 = BitVec.ofNat 64 (cumAVal lo / 2 ^ 64) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsD0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_4, hs3_5, hs3_7, hlo16, hs3_mem_s _ (by simp), BitVec.add_assoc,
      show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact (hcum lo (by omega)).2
  have hs4_28 : s4.getReg .x28 = if BitVec.ult (BitVec.ofNat 64 rank) (BitVec.ofNat 64 (cumAVal lo)) then 1#64 else 0#64 := by
    rw [SymState.toState_getReg]
    change (if BitVec.ult (s3.getReg .x11) (s3.getMem (s3.getReg .x7 + (s3.getReg .x5 <<< ((4#64 : Word).toNat % 64)))) then 1#64 else 0#64) = _
    rw [sh_4, hs3_5, hs3_7, hlo16, hs3_11, hs3_mem_s _ (by simp), (hcum lo (by omega)).1]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 rank := (hs4_pres3 .x11 (by simp [uwmBsD0Clob])).trans hs3_11
  have hs4_12 : s4.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) := (hs4_pres3 .x12 (by simp [uwmBsD0Clob])).trans hs3_12
  have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 418 := by rw [← hV418]; exact (hs4_pres3 .x18 (by simp [uwmBsD0Clob])).trans ((hs3_pres1 .x18 (by simp [uwmSplitKeepClob])).trans hs1_18)
  have hs4_22 : s4.getReg .x22 = BitVec.ofNat 64 41 := by rw [← hb41]; exact (hs4_pres3 .x22 (by simp [uwmBsD0Clob])).trans ((hs3_pres1 .x22 (by simp [uwmSplitKeepClob])).trans hs1_22)
  -- BsD1: 53..62 (rem = rank - cum, a2 = dp0A[11][418 - lo/2], bnez s8)
  set s0_ch := lo / 2
  set s1_ch := 418 - s0_ch
  have hs1_bv : s4.getReg .x18 - s4.getReg .x23 = BitVec.ofNat 64 s1_ch := by
    rw [hs4_18, hs4_23, bv_ofNat_sub (by omega) (by omega)]
  have hs1_sh3 : (s4.getReg .x18 - s4.getReg .x23) <<< 3 = BitVec.ofNat 64 (8 * s1_ch) := by
    rw [hs1_bv]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have hr0_base : (0x26200#64 : Word) = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512) := by decide
  have hr0_addr : (0x26200#64 : Word) + BitVec.ofNat 64 (8 * s1_ch) = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s1_ch) := by
    rw [hr0_base, BitVec.add_assoc, bv_ofNat_add]
  have hr0_nat : ((0x26200#64 : Word) + BitVec.ofNat 64 (8 * s1_ch)).toNat = 0x26200 + 8 * s1_ch := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
  have hblkD1 := symRun_reloc uwmBsD1Sym uwmIndepBsD1 (CodeAt.sub hcode 53 10 (by decide)) s4 hs4_pc
    (by dsimp only [Result.obligs, Oblig.all, uwmBsD1Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sh_3, hs1_sh3, BitVec.add_comm]
        exact accessValid_of_align8 (by rw [hr0_nat]; omega) (by rw [hr0_nat]; omega))
  set s5 := uwmBsD1Sym.res.st.toState s4 (uwmBsD1Sym.res.pc.eval s4 + ((base + 0xd4#64) - 0x1000#64))
  have hs5_mem4 : MemEqOutside [] s4 s5 := memEqOutside_of_sym_empty uwmMemBsD1 s4 _
  have hs5_pres4 : RegsPreserved uwmBsD1Clob s4 s5 := regsPreserved_of_sym uwmPresBsD1 s4 _
  have hsub := u128_sub_words hlo_le (lt_trans hrk0 (nhtx_lt_pow128 0))
  have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 (rank - cumAVal lo) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsD1Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs4_11, hs4_30]; exact hsub.1
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 ((rank - cumAVal lo) / 2 ^ 64) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsD1Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs4_12, hs4_31, hs4_28]; exact hsub.2
  have hs5_12 : s5.getReg .x12 = BitVec.ofNat 64 (dpCnt 43 41 11 0 s1_ch) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsD1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_3, hs1_sh3, BitVec.add_comm, hr0_addr, (hs3_mem_s.trans hs4_mem3) _ (by simp)]
    exact (hdpA 11 le_rfl).2 s1_ch (by unfold dp0RowLen; omega)
  have hsp := mitmSplit_from_cumA hly hly2 hlo_lt hlo_le hlo_gt
  by_cases hodd : lo % 2 = 1
  · -- c0 = 1: bnez s8 jumps directly to uwm_have_split (base + 0x1f0)!
    have hs5_pc : s5.pc = base + 0x1f0#64 := by
      rw [SymState.toState_pc]; dsimp only [uwmBsD1Sym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs4_24, hodd]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0xd4#64 0x111c#64 0x1f0#64 (by decide)
    have hpr_s1_5 : RegsPreserved uwmSplitKeepClob s1 s5 :=
      (hs3_pres1.sgComp (hs4_pres3.sgWeaken (by decide))).sgComp (hs5_pres4.sgWeaken (by decide))
    refine ⟨_, _, s5, ((hblkBI.trans hstepsB).trans hblkD0).trans hblkD1,
      by dsimp only [uwmBsInitSym.res, uwmBsD0Sym.res, uwmBsD1Sym.res]; omega,
      hs5_pc, hpr_s1_5,
      (hs3_mem_s.trans hs4_mem3).trans hs5_mem4,
      by rw [hsp]; exact (hs5_pres4 .x23 (by simp [uwmBsD1Clob])).trans hs4_23,
      by rw [hsp]; exact (hs5_pres4 .x24 (by simp [uwmBsD1Clob])).trans hs4_24,
      by rw [hsp]; exact hs5_10, by rw [hsp]; exact hs5_11,
      by rw [hsp, hodd]; simp only [Nat.sub_self, dpAtMost, ↓reduceIte]; exact hs5_12⟩
  · -- c0 = 0: fall through to BsD2 (63..72) adding 11 * dp0A[10][s1_ch - 41]
    have hev : lo % 2 = 0 := by omega
    have hs5_pc : s5.pc = base + 0xfc#64 := by
      rw [SymState.toState_pc]; dsimp only [uwmBsD1Sym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs4_24, hev]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0xd4#64 0x1028#64 0xfc#64 (by decide)
    have hs5_5 : s5.getReg .x5 = BitVec.ofNat 64 s1_ch := by
      rw [SymState.toState_getReg]; dsimp only [uwmBsD1Sym.res, RegFile.get, E.eval, BinOp.eval]; exact hs1_bv
    have hs5_22 : s5.getReg .x22 = BitVec.ofNat 64 41 := (hs5_pres4 .x22 (by simp [uwmBsD1Clob])).trans hs4_22
    have hr1_base : (0x24200#64 : Word) = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512) := by decide
    have hr1_addr : (0x24200#64 : Word) + (BitVec.ofNat 64 s1_ch - BitVec.ofNat 64 41) <<< 3 =
        ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s1_ch) - BitVec.ofNat 64 (8 * 41) := by
      have hsh_sub : (BitVec.ofNat 64 s1_ch - BitVec.ofNat 64 41) <<< 3 =
          BitVec.ofNat 64 (8 * s1_ch) - BitVec.ofNat 64 (8 * 41) := by
        have hmul : ∀ x : Word, x <<< 3 = x * 8#64 := fun x => by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul]
          simp [Nat.shiftLeft_eq]
        rw [hmul, sub_mul]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), show (8#64 : Word).toNat = 8 from rfl,
          bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; ring
      rw [hsh_sub, hr1_base, BitVec.add_assoc, ← add_sub_assoc, bv_ofNat_add, add_sub_assoc]
    have hr1_nat : ((0x24200#64 : Word) + (BitVec.ofNat 64 s1_ch - BitVec.ofNat 64 41) <<< 3).toNat =
        0x10000 + (8192 * 10 + 512 + 8 * s1_ch - 8 * 41) := by
      rw [hr1_addr, add_sub_assoc]
      have h := bv_ofNat_add (a := 8192 * 10 + 512 + 8 * s1_ch - 8 * 41) (b := 8 * 41)
      rw [show 8192 * 10 + 512 + 8 * s1_ch - 8 * 41 + 8 * 41 = 8192 * 10 + 512 + 8 * s1_ch by omega] at h
      rw [show BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s1_ch) - BitVec.ofNat 64 (8 * 41) =
          BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s1_ch - 8 * 41) by rw [← h]; abel]
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_DP0_A]; omega
    have hblkD2 := symRun_reloc uwmBsD2Sym uwmIndepBsD2 (CodeAt.sub hcode 63 10 (by decide)) s5 hs5_pc
      (by dsimp only [Result.obligs, Oblig.all, uwmBsD2Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [sh_3, hs5_5, hs5_22, BitVec.add_comm]
          exact accessValid_of_align8 (by rw [hr1_nat]; omega) (by rw [hr1_nat]; omega))
    set s6 := uwmBsD2Sym.res.st.toState s5 (uwmBsD2Sym.res.pc.eval s5 + ((base + 0xfc#64) - 0x1000#64))
    have hs6_pc : s6.pc = base + 0x1f0#64 := by
      rw [SymState.toState_pc]; dsimp only [uwmBsD2Sym.res, E.eval]
      exact bv_reloc_off base 0xfc#64 0x10f4#64 0x1f0#64 (by decide)
    have hs6_pres5 : RegsPreserved uwmBsD2Clob s5 s6 := regsPreserved_of_sym uwmPresBsD2 s5 _
    have hs6_12 : s6.getReg .x12 = BitVec.ofNat 64 (dpAtMost 43 41 11 1 s1_ch) := by
      rw [SymState.toState_getReg]; dsimp only [uwmBsD2Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [sh_3, hs5_5, hs5_22, BitVec.add_comm ((BitVec.ofNat 64 s1_ch - BitVec.ofNat 64 41) <<< 3), hr1_addr, hs5_12,
        ((hs3_mem_s.trans hs4_mem3).trans hs5_mem4) _ (by simp)]
      rw [(hdpA 10 (by decide)).read_sub (by unfold dp0RowLen; omega) (by decide)]
      have hmul : (if 41 ≤ s1_ch then BitVec.ofNat 64 (dpCnt 43 41 10 0 (s1_ch - 41)) else 0#64) * 11#64 =
          BitVec.ofNat 64 (dpCnt 43 41 11 1 s1_ch) := by
        rw [dpCnt_one_eq 43 41 (by decide) 11 s1_ch]
        split_ifs with h41
        · apply BitVec.eq_of_toNat_eq
          have hlt1 : dpCnt 43 41 10 0 (s1_ch - 41) < 2 ^ 63 :=
            dpCnt_zero_lt_pow63 (w := 43) (k := 10) (s := s1_ch - 41) (by decide) (by decide) (by decide)
          have hlt2 : 11 * dpCnt 43 41 10 0 (s1_ch - 41) < 2 ^ 63 := by
            have h := dpCnt_one_lt_pow63 (w := 43) (k := 11) (s := s1_ch) (by decide) (by decide) (by decide)
            rwa [show 43 - 2 = 41 from rfl, dpCnt_one_eq 43 41 (by decide) 11 s1_ch, if_pos h41] at h
          rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), show (11#64 : Word).toNat = 11 from rfl,
            show 11 - 1 = 10 from rfl, bv_ofNat_toNat_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
        · simp
      rw [hmul, bv_ofNat_add]
      unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.add_comm]
    have hpr_s1_6 : RegsPreserved uwmSplitKeepClob s1 s6 :=
      ((hs3_pres1.sgComp (hs4_pres3.sgWeaken (by decide))).sgComp (hs5_pres4.sgWeaken (by decide))).sgComp
        (hs6_pres5.sgWeaken (by decide))
    refine ⟨_, _, s6, (((hblkBI.trans hstepsB).trans hblkD0).trans hblkD1).trans hblkD2,
      by dsimp only [uwmBsInitSym.res, uwmBsD0Sym.res, uwmBsD1Sym.res, uwmBsD2Sym.res]; omega,
      hs6_pc, hpr_s1_6,
      ((hs3_mem_s.trans hs4_mem3).trans hs5_mem4).trans (memEqOutside_of_sym_empty uwmMemBsD2 s5 _),
      by rw [hsp]; exact (hs6_pres5 .x23 (by simp [uwmBsD2Clob])).trans ((hs5_pres4 .x23 (by simp [uwmBsD1Clob])).trans hs4_23),
      by rw [hsp]; exact (hs6_pres5 .x24 (by simp [uwmBsD2Clob])).trans ((hs5_pres4 .x24 (by simp [uwmBsD1Clob])).trans hs4_24),
      by rw [hsp]; exact (hs6_pres5 .x10 (by simp [uwmBsD2Clob])).trans hs5_10,
      by rw [hsp]; exact (hs6_pres5 .x11 (by simp [uwmBsD2Clob])).trans hs5_11,
      by rw [hsp, hev, Nat.sub_zero]; exact hs6_12⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsSplitBsearch
