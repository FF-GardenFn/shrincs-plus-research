import ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath

/-!
# `M167_2832` WOTS+C Half-DP Table Builder Proof (`VfWotsDpProof.lean`)

Proves `buildDp0Only_spec` (`CODE_build_dp0_only`, 55 insns):
given zeroed `[tblBase, tblBase + 12 * 8192)`, establishes `Dp0InMem t tblBase nh w V`
for both Shape A `(ADDR_DP0_A, 11, 43, 418)` and Shape B `(ADDR_DP0_B, 11, 53, 471)`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfWotsDpProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def dp0Init : List (BitVec 32) := sliceCode CODE_build_dp0_only 0 6
private def dp0K0   : List (BitVec 32) := sliceCode CODE_build_dp0_only 6 4
private def dp0KCl  : List (BitVec 32) := sliceCode CODE_build_dp0_only 10 1
private def dp0K1   : List (BitVec 32) := sliceCode CODE_build_dp0_only 11 8
private def dp0S0   : List (BitVec 32) := sliceCode CODE_build_dp0_only 19 7
private def dp0S1   : List (BitVec 32) := sliceCode CODE_build_dp0_only 26 7
private def dp0S2   : List (BitVec 32) := sliceCode CODE_build_dp0_only 33 7
private def dp0S3   : List (BitVec 32) := sliceCode CODE_build_dp0_only 40 7
private def dp0S4   : List (BitVec 32) := sliceCode CODE_build_dp0_only 47 4
private def dp0KEnd : List (BitVec 32) := sliceCode CODE_build_dp0_only 51 3

shrincs_block dp0SymInit := symRun {} dp0Init 0x1000#64 10
shrincs_block dp0SymK0   := symRun {} dp0K0   0x1000#64 8
shrincs_block dp0SymKCl  := symRun {} dp0KCl  0x1000#64 4
shrincs_block dp0SymK1   := symRun {} dp0K1   0x1000#64 12
shrincs_block dp0SymS0   := symRun {} dp0S0   0x1000#64 10
shrincs_block dp0SymS1   := symRun {} dp0S1   0x1000#64 10
shrincs_block dp0SymS2   := symRun {} dp0S2   0x1000#64 10
shrincs_block dp0SymS3   := symRun {} dp0S3   0x1000#64 10
shrincs_block dp0SymS4   := symRun {} dp0S4   0x1000#64 8
shrincs_block dp0SymKEnd := symRun {} dp0KEnd 0x1000#64 6

private theorem dp0IndepInit : allPcIndep dp0Init = true := rfl
private theorem dp0IndepK0   : allPcIndep dp0K0   = true := rfl
private theorem dp0IndepKCl  : allPcIndep dp0KCl  = true := rfl
private theorem dp0IndepK1   : allPcIndep dp0K1   = true := rfl
private theorem dp0IndepS0   : allPcIndep dp0S0   = true := rfl
private theorem dp0IndepS1   : allPcIndep dp0S1   = true := rfl
private theorem dp0IndepS2   : allPcIndep dp0S2   = true := rfl
private theorem dp0IndepS3   : allPcIndep dp0S3   = true := rfl
private theorem dp0IndepS4   : allPcIndep dp0S4   = true := rfl
private theorem dp0IndepKEnd : allPcIndep dp0KEnd = true := rfl

private theorem dp0MemK0   : dp0SymK0.res.st.mem   = [] := rfl
private theorem dp0MemKCl  : dp0SymKCl.res.st.mem  = [] := rfl
private theorem dp0MemK1   : dp0SymK1.res.st.mem   = [] := rfl
private theorem dp0MemS4   : dp0SymS4.res.st.mem   = [] := rfl
private theorem dp0MemKEnd : dp0SymKEnd.res.st.mem = [] := rfl

private theorem dp0_win_arith {w k sv : Nat} (hw2 : 2 ≤ w) (hw : w ≤ 54) (hk : k ≤ 10)
    (prevWin : Nat) (hprev : if sv = 0 then prevWin = 0 else prevWin = dpWin w (w - 2) k (sv - 1)) :
    let curVal := dpCnt w (w - 2) k 0 sv
    let dropVal := if w ≤ sv then dpCnt w (w - 2) k 0 (sv - w) else 0
    let bVal := if w - 2 ≤ sv then dpCnt w (w - 2) k 0 (sv - (w - 2)) else 0
    BitVec.ofNat 64 prevWin + BitVec.ofNat 64 curVal - BitVec.ofNat 64 dropVal =
      BitVec.ofNat 64 (dpWin w (w - 2) k sv) ∧
    BitVec.ofNat 64 (dpWin w (w - 2) k sv) - BitVec.ofNat 64 bVal =
      BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 sv) := by
  intro curVal dropVal bVal
  have hwin_eq : prevWin + curVal = dpWin w (w - 2) k sv + dropVal := by
    cases sv with
    | zero =>
      simp only [↓reduceIte] at hprev
      have hdrop0 : dropVal = 0 := by simp [dropVal]; omega
      rw [hprev, Nat.zero_add, hdrop0, Nat.add_zero, dpWin_zero w (w - 2) k (by omega)]
    | succ sv' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hprev
      dsimp only [curVal, dropVal]
      rw [hprev, ← dpWin_succ w (w - 2) k sv' (by omega)]
  have hwin_lt : dpWin w (w - 2) k sv < 2 ^ 60 := dpWin_le_pow w (w - 2) k sv hk hw
  have hcur_lt : curVal < 2 ^ 63 := dpCnt_zero_lt_2p63 w k sv hw2 hw (by omega)
  have hdrop_lt : dropVal < 2 ^ 63 := by
    dsimp only [dropVal]; split_ifs
    · exact dpCnt_zero_lt_2p63 w k (sv - w) hw2 hw (by omega)
    · decide
  have hprev_lt : prevWin < 2 ^ 60 := by
    cases sv with
    | zero => simp at hprev; omega
    | succ sv' => simp at hprev; rw [hprev]; exact dpWin_le_pow w (w - 2) k sv' hk hw
  have hsum_lt : prevWin + curVal < 2 ^ 64 := by omega
  have hdp_eq := dpCnt_zero_succ_eq_win_sub w (w - 2) k sv (by omega)
  refine ⟨?_, ?_⟩
  · rw [bv_ofNat_add, bv_ofNat_sub (by omega) hsum_lt]; congr 1; omega
  · rw [bv_ofNat_sub (by omega) (by omega)]; congr 1; omega

private theorem dp0_and_neg4 (n : Nat) (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& signExtend12 (-4#12)) = BitVec.ofNat 64 ((n / 4) * 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    show (signExtend12 (-4#12)).toNat = 2 ^ 64 - 4 by decide]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 2
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      (simp [show (2 ^ 64 - 4 : Nat).testBit 0 = false by decide,
             show (2 ^ 64 - 4 : Nat).testBit 1 = false by decide,
             Nat.testBit_eq_decide_div_mod_eq]; omega)
  · by_cases hi64 : i < 64
    · have h1 : (2 ^ 64 - 4 : Nat).testBit i = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
        have hpow : 4 ∣ 2 ^ i := by
          rw [show (4 : Nat) = 2 ^ 2 from rfl]; exact Nat.pow_dvd_pow 2 (by omega)
        have hdiv : (2 ^ 64 - 4) / 2 ^ i = 2 ^ (64 - i) - 1 := by
          have h64 : 2 ^ 64 = 2 ^ (64 - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have h1' : 0 < 2 ^ i := Nat.pow_pos (by decide)
          have h4le : 4 ≤ 2 ^ i := Nat.le_of_dvd h1' hpow
          have hq : 1 ≤ 2 ^ (64 - i) := Nat.pow_pos (by decide)
          have hsplit : 2 ^ 64 - 4 = (2 ^ (64 - i) - 1) * 2 ^ i + (2 ^ i - 4) := by
            rw [h64, Nat.sub_mul, Nat.one_mul]
            have : 2 ^ i ≤ 2 ^ (64 - i) * 2 ^ i := Nat.le_mul_of_pos_left _ hq
            omega
          rw [hsplit, Nat.mul_comm _ (2 ^ i), Nat.mul_add_div h1', Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [hdiv]
        have h2pos : 0 < 2 ^ (64 - i) := Nat.pow_pos (by decide)
        have heven : 2 ∣ 2 ^ (64 - i) := by
          rw [show (2 : Nat) = 2 ^ 1 from rfl]; exact Nat.pow_dvd_pow 2 (by omega)
        omega
      rw [h1, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv_eq : n / 2 ^ i = ((n / 4) * 4) / 2 ^ i := by
        have h4 : 2 ^ i = 4 * 2 ^ (i - 2) := by
          rw [show (4 : Nat) = 2 ^ 2 from rfl, ← pow_add, show 2 + (i - 2) = i by omega]
        rw [h4, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
      rw [hdiv_eq]
    · have hlt1 : n < 2 ^ i := lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      have hlt2 : (n / 4) * 4 < 2 ^ i := lt_of_le_of_lt (by omega) hlt1
      simp [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private theorem dp0_read_prev_row {s : MachineState} {tblBase : Word} {w V k : Nat}
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (_hw2 : 2 ≤ w) (_hw : w ≤ 54) (hV : V ≤ 500) (hk : k ≤ 10)
    (hprevZ : ∀ j < 64, s.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 8 * j)) = 0#64)
    (hprevR : ∀ sv < ((V + 4) / 4) * 4, s.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv)) =
      BitVec.ofNat 64 (dpCnt w (w - 2) k 0 sv))
    (sv lag : Nat) (hlag : lag ≤ 64) (hsv : sv < ((V + 4) / 4) * 4) :
    let addr := tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * lag)
    accessValid addr 8 = true ∧
    s.getMem addr = BitVec.ofNat 64 (if lag ≤ sv then dpCnt w (w - 2) k 0 (sv - lag) else 0) := by
  intro addr
  have haddr_eq : addr = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv - 8 * lag) := by
    dsimp only [addr]; rw [add_sub_assoc]; congr 1; exact bv_ofNat_sub (by omega) (by omega)
  have haddr_toNat : addr.toNat = tblBase.toNat + (8192 * k + 512 + 8 * sv - 8 * lag) := by
    rw [haddr_eq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)
  refine ⟨accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES at *; omega) (by rw [haddr_toNat]; omega), ?_⟩
  rw [haddr_eq]
  by_cases hls : lag ≤ sv
  · rw [if_pos hls, show 8192 * k + 512 + 8 * sv - 8 * lag = 8192 * k + 512 + 8 * (sv - lag) by omega]
    exact hprevR (sv - lag) (by omega)
  · rw [if_neg hls, show 8192 * k + 512 + 8 * sv - 8 * lag = 8192 * k + 8 * (64 + sv - lag) by omega]
    exact hprevZ (64 + sv - lag) (by omega)

/-- One 4-element unrolled iteration (`[19..50]`, 32 steps / 32 cycles) of `dp0_s_loop`. -/
private theorem dp0_s_iter_spec {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (w V k sv endS : Nat) (hw2 : 2 ≤ w) (hw : w ≤ 54) (hV : V ≤ 500) (hk : k ≤ 10)
    (hend : endS ≤ ((V + 4) / 4) * 4) (_hend4 : endS % 4 = 0) (_hsv4 : sv % 4 = 0) (hsvLt : sv + 4 ≤ endS)
    (prevWin : Nat) (hprev : if sv = 0 then prevWin = 0 else prevWin = dpWin w (w - 2) k (sv - 1))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 19))
    (hprevZ : ∀ j < 64, s.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 8 * j)) = 0#64)
    (hprevR : ∀ x < ((V + 4) / 4) * 4, s.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * x)) =
      BitVec.ofNat 64 (dpCnt w (w - 2) k 0 x))
    (hx7  : s.getReg .x7  = BitVec.ofNat 64 prevWin)
    (hx10 : s.getReg .x10 = tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv))
    (hx28 : s.getReg .x28 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv))
    (hx30 : s.getReg .x30 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * w))
    (hx31 : s.getReg .x31 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * endS)) :
    ∃ t : MachineState,
      Steps image s 32 32 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if sv + 4 < endS then 19 else 51)) ∧
      t.getReg .x7  = BitVec.ofNat 64 (dpWin w (w - 2) k (sv + 3)) ∧
      t.getReg .x10 = tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (sv + 4)) ∧
      t.getReg .x28 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + 4)) ∧
      t.getReg .x30 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + 4)) - BitVec.ofNat 64 (8 * w) ∧
      (∀ d < 4, t.getMem (tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (sv + d))) =
        BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 (sv + d))) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x30] s t ∧
      MemEqOutside [(tblBase.toNat + 8192 * (k + 1) + 512 + 8 * sv,
                     tblBase.toNat + 8192 * (k + 1) + 512 + 8 * (sv + 4))] s t := by
  have hdst_add : ∀ d < 4,
      tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv) + BitVec.ofNat 64 (8 * d) =
        tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (sv + d)) := fun d hd => by
    rw [BitVec.add_assoc, bv_ofNat_add]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
  have hdst_toNat : ∀ d < 4,
      (tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (sv + d))).toNat =
        tblBase.toNat + 8192 * (k + 1) + 512 + 8 * (sv + d) := fun d hd => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega
  have hdst_valid : ∀ d < 4, accessValid (tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (sv + d))) 8 = true :=
    fun d hd => accessValid_of_nat _ 8 (by rw [hdst_toNat d hd]; unfold MEMORY_BYTES at *; omega)
      (by rw [hdst_toNat d hd]; omega)
  have hsrc_add : ∀ d < 4,
      tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) + BitVec.ofNat 64 (8 * d) =
        tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + d)) - BitVec.ofNat 64 (8 * 0) := fun d hd => by
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, BitVec.add_assoc, bv_ofNat_add]
    congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
  have hlag_w : ∀ d < 4,
      tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * d) =
        tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + d)) - BitVec.ofNat 64 (8 * w) := fun d hd => by
    rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_ofNat_add]
    congr 2; exact congrArg (BitVec.ofNat 64) (by omega)
  have hlag_b : ∀ d < 4,
      tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 (8 * d + 16) =
        tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + d)) - BitVec.ofNat 64 (8 * (w - 2)) := fun d hd => by
    have h1 : BitVec.ofNat 64 (8 * w) = BitVec.ofNat 64 (8 * (w - 2)) + BitVec.ofNat 64 16 := by
      rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have h2 : BitVec.ofNat 64 (8 * d + 16) = BitVec.ofNat 64 (8 * d) + BitVec.ofNat 64 16 := by rw [bv_ofNat_add]
    have h3 : tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) -
        (BitVec.ofNat 64 (8 * (w - 2)) + BitVec.ofNat 64 16) +
        (BitVec.ofNat 64 (8 * d) + BitVec.ofNat 64 16) =
        tblBase + (BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) + BitVec.ofNat 64 (8 * d)) -
        BitVec.ofNat 64 (8 * (w - 2)) := by abel
    rw [h1, h2, h3, bv_ofNat_add]
    congr 2; exact congrArg (BitVec.ofNat 64) (by omega)
  have hprev_after : ∀ (u : MachineState) (dHi : Nat), dHi ≤ 4 →
      MemEqOutside [(tblBase.toNat + 8192 * (k + 1) + 512 + 8 * sv,
                     tblBase.toNat + 8192 * (k + 1) + 512 + 8 * (sv + dHi))] s u →
      (∀ j < 64, u.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 8 * j)) = 0#64) ∧
      (∀ x < ((V + 4) / 4) * 4, u.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * x)) =
        BitVec.ofNat 64 (dpCnt w (w - 2) k 0 x)) := by
    intro u dHi hdHi hmu
    refine ⟨fun j hj => ?_, fun x hx => ?_⟩
    · rw [hmu _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left
                    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                      Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega)]
      exact hprevZ j hj
    · rw [hmu _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left
                    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                      Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega)]
      exact hprevR x hx
  -- Lane 0 `[19..25]`
  have hr0_c := dp0_read_prev_row htbl8 htblHi hw2 hw hV hk hprevZ hprevR sv 0 (by decide) (by omega)
  have hr0_c1 : accessValid (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv)) 8 = true := by
    simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] using hr0_c.1
  have hr0_c2 : s.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv)) =
      BitVec.ofNat 64 (dpCnt w (w - 2) k 0 sv) := by
    simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero] using hr0_c.2
  have hr0_w := dp0_read_prev_row htbl8 htblHi hw2 hw hV hk hprevZ hprevR sv w (by omega) (by omega)
  have hr0_b := dp0_read_prev_row htbl8 htblHi hw2 hw hV hk hprevZ hprevR sv (w - 2) (by omega) (by omega)
  have ha0 := dp0_win_arith hw2 hw hk prevWin hprev
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) dp0S0 := by
    simpa [dp0S0] using CodeAt.sub hcode 19 7 (by decide)
  have hobl0 : dp0SymS0.res.obligs s := by
    simp only [Result.obligs, dp0SymS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx10, hx28, hx30, BitVec.add_zero, and_true]
    have h0b := hlag_b 0 (by decide); simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, show BitVec.ofNat 64 16 = 16#64 from rfl] at h0b
    have h0d := hdst_valid 0 (by decide); simp only [Nat.add_zero] at h0d
    exact ⟨h0d, by rw [h0b]; exact hr0_b.1, hr0_w.1, hr0_c1⟩
  have hst0 := symRun_reloc dp0SymS0 dp0IndepS0 hsub0 s hpc hobl0
  set u1 := dp0SymS0.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 26) := by
    simp only [hu1, SymState.toState_pc, dp0SymS0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg0 : RegsPreserved [.x5, .x6, .x7] s u1 := SymState.regsPreserved (by decide) s _
  have hmem0 : MemEqOutside [(tblBase.toNat + 8192 * (k + 1) + 512 + 8 * sv,
                              tblBase.toNat + 8192 * (k + 1) + 512 + 8 * (sv + 1))] s u1 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
      intro kv hkv; simp only [dp0SymS0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hx10, BitVec.add_zero] at h1
      have h2 := hdst_toNat 0 (by decide); simp only [Nat.add_zero] at h2; rw [h2] at h1; omega)]
  have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (dpWin w (w - 2) k sv) := by
    simp only [hu1, SymState.toState_getReg, dp0SymS0.res, RegFile.get, E.eval, BinOp.eval,
      hx7, hx28, hx30, BitVec.add_zero, hr0_c2, hr0_w.2]
    exact ha0.1
  have hu1_slot : u1.getMem (tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (sv + 0))) =
      BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 (sv + 0)) := by
    have h0b := hlag_b 0 (by decide); simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, show BitVec.ofNat 64 16 = 16#64 from rfl] at h0b
    simp only [hu1, SymState.toState_getMem, dp0SymS0.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hx7, hx10, hx28, hx30, BitVec.add_zero, Nat.add_zero, ↓reduceIte, h0b,
      hr0_c2, hr0_w.2, hr0_b.2]
    rw [ha0.1, ha0.2]
  -- Lane 1 `[26..32]`
  have hpr1 := hprev_after u1 1 (by decide) hmem0
  have hr1_c := dp0_read_prev_row htbl8 htblHi hw2 hw hV hk hpr1.1 hpr1.2 (sv + 1) 0 (by decide) (by omega)
  have hr1_w := dp0_read_prev_row htbl8 htblHi hw2 hw hV hk hpr1.1 hpr1.2 (sv + 1) w (by omega) (by omega)
  have hr1_b := dp0_read_prev_row htbl8 htblHi hw2 hw hV hk hpr1.1 hpr1.2 (sv + 1) (w - 2) (by omega) (by omega)
  have ha1 := dp0_win_arith (sv := sv + 1) hw2 hw hk (dpWin w (w - 2) k sv) (by simp)
  have hu1_10 : u1.getReg .x10 = tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv) := by rw [hreg0 .x10 (by decide), hx10]
  have hu1_28 : u1.getReg .x28 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) := by rw [hreg0 .x28 (by decide), hx28]
  have hu1_30 : u1.getReg .x30 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * w) := by rw [hreg0 .x30 (by decide), hx30]
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) dp0S1 := by
    simpa [dp0S1] using CodeAt.sub hcode 26 7 (by decide)
  have hobl1 : dp0SymS1.res.obligs u1 := by
    simp only [Result.obligs, dp0SymS1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu1_10, hu1_28, hu1_30, and_true]
    have h1d := hdst_add 1 (by decide); have h1c := hsrc_add 1 (by decide)
    have h1w := hlag_w 1 (by decide); have h1b := hlag_b 1 (by decide)
    exact ⟨by rw [h1d]; exact hdst_valid 1 (by decide), by rw [h1b]; exact hr1_b.1,
      by rw [h1w]; exact hr1_w.1, by rw [h1c]; exact hr1_c.1⟩
  have hst1 := symRun_reloc dp0SymS1 dp0IndepS1 hsub1 u1 hu1pc hobl1
  set u2 := dp0SymS1.res.st.toState u1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 33) := by
    simp only [hu2, SymState.toState_pc, dp0SymS1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg1 : RegsPreserved [.x5, .x6, .x7] u1 u2 := SymState.regsPreserved (by decide) u1 _
  have hmem1 : MemEqOutside [(tblBase.toNat + 8192 * (k + 1) + 512 + 8 * (sv + 1),
                              tblBase.toNat + 8192 * (k + 1) + 512 + 8 * (sv + 2))] u1 u2 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu2, SymState.toState_getMem, memEval_eq_of_ne u1 _ a (by
      intro kv hkv; simp only [dp0SymS1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu1_10] at h1
      rw [hdst_add 1 (by decide), hdst_toNat 1 (by decide)] at h1; omega)]
  have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (dpWin w (w - 2) k (sv + 1)) := by
    have h1c := hsrc_add 1 (by decide); have h1w := hlag_w 1 (by decide)
    simp only [hu2, SymState.toState_getReg, dp0SymS1.res, RegFile.get, E.eval, BinOp.eval,
      hu1_7, hu1_28, hu1_30, h1c, h1w, hr1_c.2, hr1_w.2, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact ha1.1
  have hu2_slot : u2.getMem (tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (sv + 1))) =
      BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 (sv + 1)) := by
    have h1d := hdst_add 1 (by decide); have h1c := hsrc_add 1 (by decide)
    have h1w := hlag_w 1 (by decide); have h1b := hlag_b 1 (by decide)
    simp only [hu2, SymState.toState_getMem, dp0SymS1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu1_7, hu1_10, hu1_28, hu1_30, h1d, h1c, h1w, h1b, ↓reduceIte,
      hr1_c.2, hr1_w.2, hr1_b.2, Nat.zero_le, Nat.sub_zero]
    rw [ha1.1, ha1.2]
  -- Lane 2 `[33..39]`
  have hmem_s2 : MemEqOutside [(tblBase.toNat + 8192 * (k + 1) + 512 + 8 * sv,
                                tblBase.toNat + 8192 * (k + 1) + 512 + 8 * (sv + 2))] s u2 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hmem1 a (by intro r hr; simp at hr; subst hr; omega),
      hmem0 a (by intro r hr; simp at hr; subst hr; omega)]
  have hpr2 := hprev_after u2 2 (by decide) hmem_s2
  have hr2_c := dp0_read_prev_row htbl8 htblHi hw2 hw hV hk hpr2.1 hpr2.2 (sv + 2) 0 (by decide) (by omega)
  have hr2_w := dp0_read_prev_row htbl8 htblHi hw2 hw hV hk hpr2.1 hpr2.2 (sv + 2) w (by omega) (by omega)
  have hr2_b := dp0_read_prev_row htbl8 htblHi hw2 hw hV hk hpr2.1 hpr2.2 (sv + 2) (w - 2) (by omega) (by omega)
  have ha2 := dp0_win_arith (sv := sv + 2) hw2 hw hk (dpWin w (w - 2) k (sv + 1)) (by simp)
  have hu2_10 : u2.getReg .x10 = tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv) := by rw [hreg1 .x10 (by decide), hu1_10]
  have hu2_28 : u2.getReg .x28 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) := by rw [hreg1 .x28 (by decide), hu1_28]
  have hu2_30 : u2.getReg .x30 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * w) := by rw [hreg1 .x30 (by decide), hu1_30]
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) dp0S2 := by
    simpa [dp0S2] using CodeAt.sub hcode 33 7 (by decide)
  have hobl2 : dp0SymS2.res.obligs u2 := by
    simp only [Result.obligs, dp0SymS2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu2_10, hu2_28, hu2_30, and_true]
    have h2d := hdst_add 2 (by decide); have h2c := hsrc_add 2 (by decide)
    have h2w := hlag_w 2 (by decide); have h2b := hlag_b 2 (by decide)
    exact ⟨by rw [h2d]; exact hdst_valid 2 (by decide), by rw [h2b]; exact hr2_b.1,
      by rw [h2w]; exact hr2_w.1, by rw [h2c]; exact hr2_c.1⟩
  have hst2 := symRun_reloc dp0SymS2 dp0IndepS2 hsub2 u2 hu2pc hobl2
  set u3 := dp0SymS2.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 40) := by
    simp only [hu3, SymState.toState_pc, dp0SymS2.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg2 : RegsPreserved [.x5, .x6, .x7] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmem2 : MemEqOutside [(tblBase.toNat + 8192 * (k + 1) + 512 + 8 * (sv + 2),
                              tblBase.toNat + 8192 * (k + 1) + 512 + 8 * (sv + 3))] u2 u3 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
      intro kv hkv; simp only [dp0SymS2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu2_10] at h1
      rw [hdst_add 2 (by decide), hdst_toNat 2 (by decide)] at h1; omega)]
  have hu3_7 : u3.getReg .x7 = BitVec.ofNat 64 (dpWin w (w - 2) k (sv + 2)) := by
    have h2c := hsrc_add 2 (by decide); have h2w := hlag_w 2 (by decide)
    simp only [hu3, SymState.toState_getReg, dp0SymS2.res, RegFile.get, E.eval, BinOp.eval,
      hu2_7, hu2_28, hu2_30, h2c, h2w, hr2_c.2, hr2_w.2, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact ha2.1
  have hu3_slot : u3.getMem (tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (sv + 2))) =
      BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 (sv + 2)) := by
    have h2d := hdst_add 2 (by decide); have h2c := hsrc_add 2 (by decide)
    have h2w := hlag_w 2 (by decide); have h2b := hlag_b 2 (by decide)
    simp only [hu3, SymState.toState_getMem, dp0SymS2.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu2_7, hu2_10, hu2_28, hu2_30, h2d, h2c, h2w, h2b, ↓reduceIte,
      hr2_c.2, hr2_w.2, hr2_b.2, Nat.zero_le, Nat.sub_zero]
    rw [ha2.1, ha2.2]
  -- Lane 3 `[40..46]`
  have hmem_s3 : MemEqOutside [(tblBase.toNat + 8192 * (k + 1) + 512 + 8 * sv,
                                tblBase.toNat + 8192 * (k + 1) + 512 + 8 * (sv + 3))] s u3 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hmem2 a (by intro r hr; simp at hr; subst hr; omega),
      hmem_s2 a (by intro r hr; simp at hr; subst hr; omega)]
  have hpr3 := hprev_after u3 3 (by decide) hmem_s3
  have hr3_c := dp0_read_prev_row htbl8 htblHi hw2 hw hV hk hpr3.1 hpr3.2 (sv + 3) 0 (by decide) (by omega)
  have hr3_w := dp0_read_prev_row htbl8 htblHi hw2 hw hV hk hpr3.1 hpr3.2 (sv + 3) w (by omega) (by omega)
  have hr3_b := dp0_read_prev_row htbl8 htblHi hw2 hw hV hk hpr3.1 hpr3.2 (sv + 3) (w - 2) (by omega) (by omega)
  have ha3 := dp0_win_arith (sv := sv + 3) hw2 hw hk (dpWin w (w - 2) k (sv + 2)) (by simp)
  have hu3_10 : u3.getReg .x10 = tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv) := by rw [hreg2 .x10 (by decide), hu2_10]
  have hu3_28 : u3.getReg .x28 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) := by rw [hreg2 .x28 (by decide), hu2_28]
  have hu3_30 : u3.getReg .x30 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * w) := by rw [hreg2 .x30 (by decide), hu2_30]
  have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) dp0S3 := by
    simpa [dp0S3] using CodeAt.sub hcode 40 7 (by decide)
  have hobl3 : dp0SymS3.res.obligs u3 := by
    simp only [Result.obligs, dp0SymS3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu3_10, hu3_28, hu3_30, and_true]
    have h3d := hdst_add 3 (by decide); have h3c := hsrc_add 3 (by decide)
    have h3w := hlag_w 3 (by decide); have h3b := hlag_b 3 (by decide)
    exact ⟨by rw [h3d]; exact hdst_valid 3 (by decide), by rw [h3b]; exact hr3_b.1,
      by rw [h3w]; exact hr3_w.1, by rw [h3c]; exact hr3_c.1⟩
  have hst3 := symRun_reloc dp0SymS3 dp0IndepS3 hsub3 u3 hu3pc hobl3
  set u4 := dp0SymS3.res.st.toState u3 _ with hu4
  have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 47) := by
    simp only [hu4, SymState.toState_pc, dp0SymS3.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg3 : RegsPreserved [.x5, .x6, .x7] u3 u4 := SymState.regsPreserved (by decide) u3 _
  have hmem3 : MemEqOutside [(tblBase.toNat + 8192 * (k + 1) + 512 + 8 * (sv + 3),
                              tblBase.toNat + 8192 * (k + 1) + 512 + 8 * (sv + 4))] u3 u4 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
      intro kv hkv; simp only [dp0SymS3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu3_10] at h1
      rw [hdst_add 3 (by decide), hdst_toNat 3 (by decide)] at h1; omega)]
  have hu4_7 : u4.getReg .x7 = BitVec.ofNat 64 (dpWin w (w - 2) k (sv + 3)) := by
    have h3c := hsrc_add 3 (by decide); have h3w := hlag_w 3 (by decide)
    simp only [hu4, SymState.toState_getReg, dp0SymS3.res, RegFile.get, E.eval, BinOp.eval,
      hu3_7, hu3_28, hu3_30, h3c, h3w, hr3_c.2, hr3_w.2, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact ha3.1
  have hu4_slot : u4.getMem (tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (sv + 3))) =
      BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 (sv + 3)) := by
    have h3d := hdst_add 3 (by decide); have h3c := hsrc_add 3 (by decide)
    have h3w := hlag_w 3 (by decide); have h3b := hlag_b 3 (by decide)
    simp only [hu4, SymState.toState_getMem, dp0SymS3.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu3_7, hu3_10, hu3_28, hu3_30, h3d, h3c, h3w, h3b, ↓reduceIte,
      hr3_c.2, hr3_w.2, hr3_b.2, Nat.zero_le, Nat.sub_zero]
    rw [ha3.1, ha3.2]
  -- `[47..50]` dp0S4
  have hreg_s4 : RegsPreserved [.x5, .x6, .x7] s u4 :=
    hreg0.trans (hreg1.trans (hreg2.trans hreg3 (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  have hu4_10 : u4.getReg .x10 = tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv) := by rw [hreg_s4 .x10 (by decide), hx10]
  have hu4_28 : u4.getReg .x28 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) := by rw [hreg_s4 .x28 (by decide), hx28]
  have hu4_30 : u4.getReg .x30 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * w) := by rw [hreg_s4 .x30 (by decide), hx30]
  have hu4_31 : u4.getReg .x31 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * endS) := by rw [hreg_s4 .x31 (by decide), hx31]
  have hsub4 : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) dp0S4 := by
    simpa [dp0S4] using CodeAt.sub hcode 47 4 (by decide)
  have hst4 := symRun_reloc dp0SymS4 dp0IndepS4 hsub4 u4 hu4pc
    (by simp [Result.obligs, dp0SymS4.res, Oblig.all])
  set t := dp0SymS4.res.st.toState u4 _ with ht
  have hreg4 : RegsPreserved [.x10, .x28, .x30] u4 t := SymState.regsPreserved (by decide) u4 _
  have hmem4 : ∀ a, t.getMem a = u4.getMem a := SymState.memEq_of_nil dp0MemS4 u4 _
  have hnxt10 : tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv) + 32#64 =
      tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (sv + 4)) := by
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 8192 * (k + 1) + 512 + 8 * sv + 32 = 8192 * (k + 1) + 512 + 8 * (sv + 4) by omega]
  have hnxt28 : tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) + 32#64 =
      tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + 4)) := by
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 8192 * k + 512 + 8 * sv + 32 = 8192 * k + 512 + 8 * (sv + 4) by omega]
  have hnxt30 : tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * w) + 32#64 =
      tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + 4)) - BitVec.ofNat 64 (8 * w) := by
    rw [BitVec.sub_add_comm, hnxt28]
  have hult_eq : (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + 4))).ult
      (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * endS)) = decide (sv + 4 < endS) := by
    rw [bv_ult_eq, BitVec.toNat_add, BitVec.toNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega),
      Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]
    by_cases h : sv + 4 < endS <;> simp [h, show sv + 4 < endS ↔
      tblBase.toNat + (8192 * k + 512 + 8 * (sv + 4)) < tblBase.toNat + (8192 * k + 512 + 8 * endS) by omega]
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * (if sv + 4 < endS then 19 else 51)) := by
    simp only [ht, SymState.toState_pc, dp0SymS4.res, E.eval, BinOp.eval, CmpOp.eval,
      hu4_28, hu4_31, hnxt28, hult_eq]
    by_cases h : sv + 4 < endS
    · simp only [h, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
  refine ⟨t,
    Steps.of_eq (hst0.trans (hst1.trans (hst2.trans (hst3.trans hst4))))
      (by simp [dp0SymS0.res, dp0SymS1.res, dp0SymS2.res, dp0SymS3.res, dp0SymS4.res])
      (by simp [dp0SymS0.res, dp0SymS1.res, dp0SymS2.res, dp0SymS3.res, dp0SymS4.res]),
    htpc,
    by rw [hreg4 .x7 (by decide), hu4_7],
    by simp only [ht, SymState.toState_getReg, dp0SymS4.res, RegFile.get, E.eval, BinOp.eval, hu4_10, hnxt10],
    by simp only [ht, SymState.toState_getReg, dp0SymS4.res, RegFile.get, E.eval, BinOp.eval, hu4_28, hnxt28],
    by simp only [ht, SymState.toState_getReg, dp0SymS4.res, RegFile.get, E.eval, BinOp.eval, hu4_30, hnxt30],
    ?_,
    (hreg_s4.mono (by decide)).trans (hreg4.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmem4, hmem3 a (by intro r hr; simp at hr; subst hr; omega),
        hmem_s3 a (by intro r hr; simp at hr; subst hr; omega)]⟩
  intro d hd
  rw [hmem4]
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [hmem3 _ (by intro r hr; simp at hr; subst hr; left; rw [hdst_toNat 0 (by decide)]; omega),
      hmem2 _ (by intro r hr; simp at hr; subst hr; left; rw [hdst_toNat 0 (by decide)]; omega),
      hmem1 _ (by intro r hr; simp at hr; subst hr; left; rw [hdst_toNat 0 (by decide)]; omega)]
    exact hu1_slot
  · rw [hmem3 _ (by intro r hr; simp at hr; subst hr; left; rw [hdst_toNat 1 (by decide)]; omega),
      hmem2 _ (by intro r hr; simp at hr; subst hr; left; rw [hdst_toNat 1 (by decide)]; omega)]
    exact hu2_slot
  · rw [hmem3 _ (by intro r hr; simp at hr; subst hr; left; rw [hdst_toNat 2 (by decide)]; omega)]
    exact hu3_slot
  · exact hu4_slot

private theorem dp0_s_loop_spec {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (w V k endS : Nat) (hw2 : 2 ≤ w) (hw : w ≤ 54) (hV : V ≤ 500) (hk : k ≤ 10)
    (hend : endS ≤ ((V + 4) / 4) * 4) (hend4 : endS % 4 = 0) :
    ∀ (rem sv : Nat) (_hsv : sv + 4 * (rem + 1) = endS) (prevWin : Nat)
      (_hprev : if sv = 0 then prevWin = 0 else prevWin = dpWin w (w - 2) k (sv - 1))
      (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 19) →
      (∀ j < 64, s.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 8 * j)) = 0#64) →
      (∀ x < ((V + 4) / 4) * 4, s.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * x)) =
        BitVec.ofNat 64 (dpCnt w (w - 2) k 0 x)) →
      s.getReg .x7  = BitVec.ofNat 64 prevWin →
      s.getReg .x10 = tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv) →
      s.getReg .x28 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) →
      s.getReg .x30 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * w) →
      s.getReg .x31 = tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * endS) →
      ∃ t : MachineState,
        Steps image s (32 * (rem + 1)) (32 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 51) ∧
        (∀ x, sv ≤ x → x < endS → t.getMem (tblBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * x)) =
          BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 x)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x30] s t ∧
        MemEqOutside [(tblBase.toNat + 8192 * (k + 1) + 512 + 8 * sv,
                       tblBase.toNat + 8192 * (k + 1) + 512 + 8 * endS)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro sv hsv prevWin hprev s hpc hprevZ hprevR hx7 hx10 hx28 hx30 hx31
    obtain ⟨t, hst, htpc, _, _, _, _, htMem, hreg, hmem⟩ :=
      dp0_s_iter_spec hcode htbl8 htblHi w V k sv endS hw2 hw hV hk hend hend4 (by omega) (by omega)
        prevWin hprev s hpc hprevZ hprevR hx7 hx10 hx28 hx30 hx31
    rw [if_neg (by omega : ¬ sv + 4 < endS)] at htpc
    refine ⟨t, Steps.of_eq hst (by omega) (by omega), htpc, ?_, hreg, ?_⟩
    · intro x hx1 hx2; have h := htMem (x - sv) (by omega); simpa only [show sv + (x - sv) = x by omega] using h
    · simpa only [show sv + 4 = endS by omega] using hmem
  | succ rem ih =>
    intro sv hsv prevWin hprev s hpc hprevZ hprevR hx7 hx10 hx28 hx30 hx31
    obtain ⟨u1, hst1, hu1pc, hu1_7, hu1_10, hu1_28, hu1_30, hu1Mem, hreg1, hmem1⟩ :=
      dp0_s_iter_spec hcode htbl8 htblHi w V k sv endS hw2 hw hV hk hend hend4 (by omega) (by omega)
        prevWin hprev s hpc hprevZ hprevR hx7 hx10 hx28 hx30 hx31
    rw [if_pos (by omega : sv + 4 < endS)] at hu1pc
    have hprevZ1 : ∀ j < 64, u1.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 8 * j)) = 0#64 := fun j hj => by
      rw [hmem1 _ (by intro r hr; simp at hr; subst hr; left
                      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                        Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega)]
      exact hprevZ j hj
    have hprevR1 : ∀ x < ((V + 4) / 4) * 4, u1.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * x)) =
        BitVec.ofNat 64 (dpCnt w (w - 2) k 0 x) := fun x hx => by
      rw [hmem1 _ (by intro r hr; simp at hr; subst hr; left
                      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                        Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega)]
      exact hprevR x hx
    obtain ⟨t, hstT, htpc, htMem, hregT, hmemT⟩ :=
      ih (sv + 4) (by omega) (dpWin w (w - 2) k (sv + 3)) (by simp) u1 hu1pc hprevZ1 hprevR1
        hu1_7 hu1_10 hu1_28 hu1_30 (by rw [hreg1 .x31 (by decide), hx31])
    refine ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, ?_,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
    · intro x hx1 hx2
      by_cases h4 : x < sv + 4
      · rw [hmemT _ (by intro r hr; simp at hr; subst hr; left
                        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                          Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega)]
        have h := hu1Mem (x - sv) (by omega); simpa only [show sv + (x - sv) = x by omega] using h
      · exact htMem x (by omega) hx2
    · intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
        hmem1 a (by intro r hr; simp at hr; subst hr; omega)]

/-- Exact per-row step/cycle bound of `build_dp0_only` for row `k` (clamped at `min (k*(w-1)) V`). -/
def dp0RowCost (c0 w V k : Nat) : Nat :=
  c0 + 8 * (((min (k * (w - 1)) V + 4) / 4) * 4)

/-- Cumulative step/cycle bound over `rem + 1` rows starting from `k`. -/
def dp0RowsCost (c0 w V : Nat) : Nat → Nat → Nat
  | 0, k => dp0RowCost c0 w V k
  | rem + 1, k => dp0RowCost c0 w V k + dp0RowsCost c0 w V rem (k + 1)

theorem dp0RowsCost_A_st  : 7 + dp0RowsCost 16 43 418 10 1 ≤ 22300 := by decide
theorem dp0RowsCost_A_cyc : 7 + dp0RowsCost 19 43 418 10 1 ≤ 22300 := by decide
theorem dp0RowsCost_B_st  : 7 + dp0RowsCost 16 53 471 10 1 ≤ 26800 := by decide
theorem dp0RowsCost_B_cyc : 7 + dp0RowsCost 19 53 471 10 1 ≤ 26800 := by decide

/-- Single outer `k`-iteration (`[6..53]`) computing row `k` from row `k - 1`. -/
private theorem dp0_k_iter_spec {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (nh w V k : Nat) (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 54) (hV : V ≤ 500)
    (hk1 : 1 ≤ k) (hknh : k ≤ nh) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 6))
    (hprevZ : ∀ j < 64, s.getMem (tblBase + BitVec.ofNat 64 (8192 * (k - 1) + 8 * j)) = 0#64)
    (hprevR : ∀ x < ((V + 4) / 4) * 4, s.getMem (tblBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * x)) =
      BitVec.ofNat 64 (dpCnt w (w - 2) (k - 1) 0 x))
    (hcurZ : ∀ j < 64, s.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 8 * j)) = 0#64)
    (hcurR : ∀ x < ((V + 4) / 4) * 4, s.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * x)) = 0#64)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 nh)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 V)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (w - 1))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (8 * w))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 k)
    (hx17 : s.getReg .x17 = tblBase + BitVec.ofNat 64 (8192 * (k - 1) + 512)) :
    ∃ t : MachineState, ∃ steps cyc : Nat,
      steps ≤ dp0RowCost 16 w V k ∧
      cyc ≤ dp0RowCost 19 w V k ∧
      Steps image s steps cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if k < nh then 6 else 54)) ∧
      t.getReg .x16 = BitVec.ofNat 64 (k + 1) ∧
      t.getReg .x17 = tblBase + BitVec.ofNat 64 (8192 * k + 512) ∧
      (∀ j < 64, t.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 8 * j)) = 0#64) ∧
      (∀ x < ((V + 4) / 4) * 4, t.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * x)) =
        BitVec.ofNat 64 (dpCnt w (w - 2) k 0 x)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(tblBase.toNat + 8192 * k, tblBase.toNat + 8192 * (k + 1))] s t := by
  set kPrev := k - 1
  have hkPrev : kPrev + 1 = k := by omega
  have hsubK0 : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) dp0K0 := by
    simpa [dp0K0] using CodeAt.sub hcode 6 4 (by decide)
  have hstK0 := symRun_reloc dp0SymK0 dp0IndepK0 hsubK0 s hpc
    (by simp [Result.obligs, dp0SymK0.res, Oblig.all])
  set u1 := dp0SymK0.res.st.toState s _ with hu1
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil dp0MemK0 s _
  have hreg1 : RegsPreserved [.x5, .x29, .x30] s u1 := SymState.regsPreserved (by decide) s _
  have hu1_29 : u1.getReg .x29 = tblBase + BitVec.ofNat 64 (8192 * k + 512) := by
    simp only [hu1, SymState.toState_getReg, dp0SymK0.res, RegFile.get, E.eval, BinOp.eval, hx17]
    rw [show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 8192 * (k - 1) + 512 + 8192 = 8192 * k + 512 by omega]
  have hprod_eq : BitVec.ofNat 64 k * BitVec.ofNat 64 (w - 1) = BitVec.ofNat 64 (k * (w - 1)) := by
    rw [bv_ofNat_mul]
  set maxS := min (k * (w - 1)) V
  have hmax_step : ∃ u2 : MachineState, ∃ kCl : Nat, kCl ≤ 1 ∧ Steps image u1 kCl kCl u2 ∧
      u2.pc = base + BitVec.ofNat 64 (4 * 11) ∧ u2.getReg .x5 = BitVec.ofNat 64 maxS ∧
      RegsPreserved [.x5] u1 u2 ∧ (∀ a, u2.getMem a = s.getMem a) := by
    have hkw_lt : k * (w - 1) < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.mul_le_mul (by omega : k ≤ 11) (by omega : w - 1 ≤ 54)) (by decide)
    have hult : (BitVec.ofNat 64 (k * (w - 1))).ult (BitVec.ofNat 64 V) = decide (k * (w - 1) < V) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hkw_lt, bv_ofNat_toNat_of_lt (by omega)]
    by_cases hlt : k * (w - 1) < V
    · refine ⟨u1, 0, by omega, Steps.refl u1, ?_, ?_, fun _ _ => rfl, hmem1⟩
      · simp only [hu1, SymState.toState_pc, dp0SymK0.res, E.eval, BinOp.eval, CmpOp.eval,
          hx16, hx14, hx13, hprod_eq, hult, decide_eq_true hlt, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      · simp only [hu1, SymState.toState_getReg, dp0SymK0.res, RegFile.get, E.eval, BinOp.eval,
          hx16, hx14, hprod_eq, show maxS = k * (w - 1) by omega]
    · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 10) := by
        simp only [hu1, SymState.toState_pc, dp0SymK0.res, E.eval, BinOp.eval, CmpOp.eval,
          hx16, hx14, hx13, hprod_eq, hult, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubCl : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) dp0KCl := by
        simpa [dp0KCl] using CodeAt.sub hcode 10 1 (by decide)
      have hstCl := symRun_reloc dp0SymKCl dp0IndepKCl hsubCl u1 hu1pc
        (by simp [Result.obligs, dp0SymKCl.res, Oblig.all])
      set v := dp0SymKCl.res.st.toState u1 _ with hv
      refine ⟨v, 1, le_rfl, Steps.of_eq hstCl (by simp [dp0SymKCl.res]) (by simp [dp0SymKCl.res]),
        by simp only [hv, SymState.toState_pc, dp0SymKCl.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp only [hv, SymState.toState_getReg, dp0SymKCl.res, RegFile.get, E.eval, BinOp.eval,
             hreg1 .x13 (by decide), hx13, BitVec.add_zero, show maxS = V by omega],
        SymState.regsPreserved (by decide) u1 _,
        fun a => by rw [SymState.memEq_of_nil dp0MemKCl, hmem1]⟩
  obtain ⟨u2, kCl, hkCl, hstCl, hu2pc, hu2_5, hregCl, hmem2⟩ := hmax_step
  have hsubK1 : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) dp0K1 := by
    simpa [dp0K1] using CodeAt.sub hcode 11 8 (by decide)
  have hstK1 := symRun_reloc dp0SymK1 dp0IndepK1 hsubK1 u2 hu2pc
    (by simp [Result.obligs, dp0SymK1.res, Oblig.all])
  set u3 := dp0SymK1.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 19) := by
    simp only [hu3, SymState.toState_pc, dp0SymK1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil dp0MemK1, hmem2]
  have hregK1 : RegsPreserved [.x5, .x7, .x10, .x28, .x30, .x31] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hreg_s3 : RegsPreserved [.x5, .x7, .x10, .x28, .x29, .x30, .x31] s u3 :=
    (hreg1.mono (by decide)).trans ((hregCl.mono (by decide)).trans (hregK1.mono (by decide))
      (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  set endS := ((maxS + 4) / 4) * 4
  have hu2_15 : u2.getReg .x15 = BitVec.ofNat 64 (8 * w) := by rw [hregCl .x15 (by decide), hreg1 .x15 (by decide), hx15]
  have hu2_17 : u2.getReg .x17 = tblBase + BitVec.ofNat 64 (8192 * kPrev + 512) := by
    rw [hregCl .x17 (by decide), hreg1 .x17 (by decide), hx17]
  have hu2_29 : u2.getReg .x29 = tblBase + BitVec.ofNat 64 (8192 * (kPrev + 1) + 512) := by
    rw [hregCl .x29 (by decide), hu1_29, hkPrev]
  have hu3_31 : u3.getReg .x31 = tblBase + BitVec.ofNat 64 (8192 * kPrev + 512 + 8 * endS) := by
    simp only [hu3, SymState.toState_getReg, dp0SymK1.res, RegFile.get, E.eval, BinOp.eval,
      hu2_5, hu2_17, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
      show (18446744073709551612#64 : Word) = signExtend12 (-4#12) from rfl,
      dp0_and_neg4 (maxS + 4) (by omega), show (3#64 : Word).toNat % 64 = 3 from rfl]
    rw [bv_shl_ofNat_eq endS 3 (by decide) (by omega), show endS * 2 ^ 3 = 8 * endS by omega,
      BitVec.add_assoc, bv_ofNat_add]
  obtain ⟨u4, hstS, hu4pc, hu4Mem, hregS, hmemS⟩ :=
    dp0_s_loop_spec hcode htbl8 htblHi w V kPrev endS hw2 hw hV (by omega) (by omega) (by omega)
      (endS / 4 - 1) 0 (by omega) 0 rfl u3 hu3pc
      (fun j hj => by rw [hmem3]; exact hprevZ j hj)
      (fun x hx => by rw [hmem3]; exact hprevR x hx)
      (by simp [hu3, dp0SymK1.res, RegFile.get, E.eval])
      (by simp only [hu3, SymState.toState_getReg, dp0SymK1.res, RegFile.get, E.eval, BinOp.eval,
            hu2_29, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
      (by simp only [hu3, SymState.toState_getReg, dp0SymK1.res, RegFile.get, E.eval, BinOp.eval,
            hu2_17, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
      (by simp only [hu3, SymState.toState_getReg, dp0SymK1.res, RegFile.get, E.eval, BinOp.eval,
            hu2_17, hu2_15, Nat.mul_zero, Nat.add_zero])
      hu3_31
  have hreg_s4 : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31] s u4 :=
    (hreg_s3.mono (by decide)).trans (hregS.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hsubEnd : CodeAt image (base + BitVec.ofNat 64 (4 * 51)) dp0KEnd := by
    simpa [dp0KEnd] using CodeAt.sub hcode 51 3 (by decide)
  have hstEnd := symRun_reloc dp0SymKEnd dp0IndepKEnd hsubEnd u4 hu4pc
    (by simp [Result.obligs, dp0SymKEnd.res, Oblig.all])
  set t := dp0SymKEnd.res.st.toState u4 _ with ht
  have hmemEnd : ∀ a, t.getMem a = u4.getMem a := SymState.memEq_of_nil dp0MemKEnd u4 _
  have hregEnd : RegsPreserved [.x16, .x17] u4 t := SymState.regsPreserved (by decide) u4 _
  have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 nh := by rw [hreg_s4 .x11 (by decide), hx11]
  have hu4_16 : u4.getReg .x16 = BitVec.ofNat 64 k := by rw [hreg_s4 .x16 (by decide), hx16]
  have hu4_29 : u4.getReg .x29 = tblBase + BitVec.ofNat 64 (8192 * k + 512) := by
    rw [hregS .x29 (by decide), hregK1 .x29 (by decide), hu2_29, hkPrev]
  have hk1_add : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hge_eq : (!(BitVec.ofNat 64 nh).ult (BitVec.ofNat 64 (k + 1))) = decide (k < nh) := by
    rw [bv_uge_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h : k < nh <;> simp [h, show k + 1 ≤ nh ↔ k < nh by omega]
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * (if k < nh then 6 else 54)) := by
    simp only [ht, SymState.toState_pc, dp0SymKEnd.res, E.eval, BinOp.eval, CmpOp.eval,
      hu4_11, hu4_16, hk1_add, hge_eq]
    by_cases h : k < nh
    · simp only [h, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
  refine ⟨t, 4 + kCl + 8 + 32 * (endS / 4) + 3, 7 + kCl + 8 + 32 * (endS / 4) + 3,
    by dsimp only [dp0RowCost, endS, maxS]; omega,
    by dsimp only [dp0RowCost, endS, maxS]; omega,
    Steps.of_eq (hstK0.trans (hstCl.trans (hstK1.trans (hstS.trans hstEnd))))
      (by simp [dp0SymK0.res, dp0SymK1.res, dp0SymKEnd.res]; omega)
      (by simp [dp0SymK0.res, dp0SymK1.res, dp0SymKEnd.res]; omega),
    htpc,
    by simp only [ht, SymState.toState_getReg, dp0SymKEnd.res, RegFile.get, E.eval, BinOp.eval, hu4_16, hk1_add],
    by simp only [ht, SymState.toState_getReg, dp0SymKEnd.res, RegFile.get, E.eval, BinOp.eval, hu4_29, BitVec.add_zero],
    fun j hj => by
      rw [hmemEnd, hmemS _ (by intro rng hrng; simp at hrng; subst hrng; left
                               rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                                 Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega), hmem3]
      exact hcurZ j hj,
    fun x hx => by
      by_cases hxe : x < endS
      · rw [hmemEnd]; simpa only [hkPrev] using hu4Mem x (Nat.zero_le _) hxe
      · rw [hmemEnd, hmemS _ (by intro rng hrng; simp at hrng; subst hrng; right
                                 rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                                   Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega),
          hmem3, hcurR x hx, dpCnt_zero_above w (w - 2) k x (by omega)],
    (hreg_s4.mono (by decide)).trans (hregEnd.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmemEnd, hmemS a (by intro r hr; simp at hr; subst hr; omega), hmem3]⟩

private theorem dp0_k_loop_spec {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (nh w V : Nat) (_hnh1 : 1 ≤ nh) (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 54) (hV : V ≤ 500) :
    ∀ (rem k : Nat) (_hk : k + rem = nh) (_hk1 : 1 ≤ k) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 6) →
      (∀ r < k,
        (∀ j < 64, s.getMem (tblBase + BitVec.ofNat 64 (8192 * r + 8 * j)) = 0#64) ∧
        (∀ x < ((V + 4) / 4) * 4, s.getMem (tblBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)) =
          BitVec.ofNat 64 (dpCnt w (w - 2) r 0 x))) →
      (∀ r, k ≤ r → r ≤ nh →
        (∀ j < 64, s.getMem (tblBase + BitVec.ofNat 64 (8192 * r + 8 * j)) = 0#64) ∧
        (∀ x < ((V + 4) / 4) * 4, s.getMem (tblBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)) = 0#64)) →
      s.getReg .x11 = BitVec.ofNat 64 nh →
      s.getReg .x13 = BitVec.ofNat 64 V →
      s.getReg .x14 = BitVec.ofNat 64 (w - 1) →
      s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
      s.getReg .x16 = BitVec.ofNat 64 k →
      s.getReg .x17 = tblBase + BitVec.ofNat 64 (8192 * (k - 1) + 512) →
      ∃ t : MachineState, ∃ steps cyc : Nat,
        steps ≤ dp0RowsCost 16 w V rem k ∧
        cyc ≤ dp0RowsCost 19 w V rem k ∧
        Steps image s steps cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 54) ∧
        Dp0InMem t tblBase nh w V ∧
        RegsPreserved wotsDpClob s t ∧
        MemEqOutside [(tblBase.toNat + 8192 * k, tblBase.toNat + 8192 * (nh + 1))] s t := by
  intro rem
  induction rem with
  | zero =>
    intro k hk hk1 s hpc hdone hzero hx11 hx13 hx14 hx15 hx16 hx17
    obtain ⟨t, st, cyc, hstLe, hcycLe, hst, htpc, _, _, htZ, htR, hreg, hmem⟩ :=
      dp0_k_iter_spec hcode htbl8 htblHi nh w V k hnh hw2 hw hV hk1 (by omega) s hpc
        (hdone (k - 1) (by omega)).1 (hdone (k - 1) (by omega)).2
        (hzero k le_rfl (by omega)).1 (hzero k le_rfl (by omega)).2
        hx11 hx13 hx14 hx15 hx16 hx17
    rw [if_neg (by omega : ¬ k < nh)] at htpc
    have hkeq : k = nh := by omega
    refine ⟨t, st, cyc, hstLe, hcycLe, hst, htpc, ?_, hreg.mono (by decide),
      by simpa only [hkeq] using hmem⟩
    intro r hr
    by_cases hrk : r < k
    · refine ⟨fun j hj => ?_, fun x hx => ?_⟩
      · rw [hmem _ (by intro rng hrng; simp at hrng; subst hrng; left
                       rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                         Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega)]
        exact (hdone r hrk).1 j hj
      · rw [hmem _ (by intro rng hrng; simp at hrng; subst hrng; left
                       rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                         Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega)]
        exact (hdone r hrk).2 x hx
    · have heq : r = k := by omega
      subst heq; exact ⟨htZ, htR⟩
  | succ rem ih =>
    intro k hk hk1 s hpc hdone hzero hx11 hx13 hx14 hx15 hx16 hx17
    obtain ⟨u1, st1, cyc1, hst1Le, hcyc1Le, hst1, hu1pc, hu1_16, hu1_17, hu1Z, hu1R, hreg1, hmem1⟩ :=
      dp0_k_iter_spec hcode htbl8 htblHi nh w V k hnh hw2 hw hV hk1 (by omega) s hpc
        (hdone (k - 1) (by omega)).1 (hdone (k - 1) (by omega)).2
        (hzero k le_rfl (by omega)).1 (hzero k le_rfl (by omega)).2
        hx11 hx13 hx14 hx15 hx16 hx17
    rw [if_pos (by omega : k < nh)] at hu1pc
    have hdone1 : ∀ r < k + 1,
        (∀ j < 64, u1.getMem (tblBase + BitVec.ofNat 64 (8192 * r + 8 * j)) = 0#64) ∧
        (∀ x < ((V + 4) / 4) * 4, u1.getMem (tblBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)) =
          BitVec.ofNat 64 (dpCnt w (w - 2) r 0 x)) := by
      intro r hr
      by_cases hrk : r < k
      · refine ⟨fun j hj => ?_, fun x hx => ?_⟩
        · rw [hmem1 _ (by intro rng hrng; simp at hrng; subst hrng; left
                          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                            Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega)]
          exact (hdone r hrk).1 j hj
        · rw [hmem1 _ (by intro rng hrng; simp at hrng; subst hrng; left
                          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                            Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega)]
          exact (hdone r hrk).2 x hx
      · have heq : r = k := by omega
        subst heq; exact ⟨hu1Z, hu1R⟩
    have hrow_toNat : ∀ r ≤ nh, ∀ off < 8192,
        (tblBase + BitVec.ofNat 64 (8192 * r + off)).toNat = tblBase.toNat + 8192 * r + off := fun r hr off hoff => by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
      have hlt : tblBase.toNat + (8192 * r + off) < 2 ^ 64 := by unfold MEMORY_BYTES at htblHi; omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    have hzero1 : ∀ r, k + 1 ≤ r → r ≤ nh →
        (∀ j < 64, u1.getMem (tblBase + BitVec.ofNat 64 (8192 * r + 8 * j)) = 0#64) ∧
        (∀ x < ((V + 4) / 4) * 4, u1.getMem (tblBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)) = 0#64) := by
      intro r hr1 hr2
      refine ⟨fun j hj => ?_, fun x hx => ?_⟩
      · rw [hmem1 _ (by intro rng hrng; simp at hrng; subst hrng; right
                        rw [hrow_toNat r hr2 (8 * j) (by omega)]
                        have hle : 8192 * (k + 1) ≤ 8192 * r := Nat.mul_le_mul_left 8192 hr1
                        exact le_trans (Nat.add_le_add_left hle _) (Nat.le_add_right _ _))]
        exact (hzero r (by omega) hr2).1 j hj
      · rw [hmem1 _ (by intro rng hrng; simp at hrng; subst hrng; right
                        rw [show 8192 * r + 512 + 8 * x = 8192 * r + (512 + 8 * x) by omega,
                          hrow_toNat r hr2 (512 + 8 * x) (by omega)]
                        have hle : 8192 * (k + 1) ≤ 8192 * r := Nat.mul_le_mul_left 8192 hr1
                        exact le_trans (Nat.add_le_add_left hle _) (Nat.le_add_right _ _))]
        exact (hzero r (by omega) hr2).2 x hx
    obtain ⟨t, stT, cycT, hstTLe, hcycTLe, hstT, htpc, hdpT, hregT, hmemT⟩ :=
      ih (k + 1) (by omega) (by omega) u1 hu1pc hdone1 hzero1
        (by rw [hreg1 .x11 (by decide), hx11]) (by rw [hreg1 .x13 (by decide), hx13])
        (by rw [hreg1 .x14 (by decide), hx14]) (by rw [hreg1 .x15 (by decide), hx15])
        hu1_16 (by simpa only [Nat.add_sub_cancel] using hu1_17)
    refine ⟨t, st1 + stT, cyc1 + cycT,
      Nat.add_le_add hst1Le hstTLe,
      Nat.add_le_add hcyc1Le hcycTLe,
      hst1.trans hstT, htpc, hdpT,
      (hreg1.mono (by decide)).trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have hlo : tblBase.toNat + 8192 * k ≤ tblBase.toNat + 8192 * (k + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 8192 (Nat.le_succ k)) _
        have hhi : tblBase.toNat + 8192 * (k + 1) ≤ tblBase.toNat + 8192 * (nh + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 8192 (by omega)) _
        rw [hmemT a (by intro r hr; simp at hr; subst hr; exact h0.imp (fun h => lt_of_lt_of_le h hlo) id),
          hmem1 a (by intro r hr; simp at hr; subst hr; exact h0.imp id (fun h => le_trans hhi h))]⟩

/-- Complete specification of `CODE_build_dp0_only` (`0x1658`, 55 insns). -/
theorem buildDp0Only_spec {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (nh w V : Nat) (hnh1 : 1 ≤ nh) (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 54) (hV : V ≤ 500)
    (s : MachineState) (hpc : s.pc = base)
    (hzero : ∀ a : Word, tblBase.toNat ≤ a.toNat → a.toNat < tblBase.toNat + 12 * 8192 → s.getMem a = 0#64)
    (ha0 : s.getReg .x10 = tblBase)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 nh)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 w)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 V) :
    ∃ t : MachineState, ∃ steps cyc : Nat,
      steps ≤ 7 + dp0RowsCost 16 w V (nh - 1) 1 ∧
      cyc ≤ 7 + dp0RowsCost 19 w V (nh - 1) 1 ∧
      Steps image s steps cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Dp0InMem t tblBase nh w V ∧
      RegsPreserved wotsDpClob s t ∧
      MemEqOutside [(tblBase.toNat, tblBase.toNat + 12 * 8192)] s t := by
  have h512_toNat : (tblBase + 512#64).toNat = tblBase.toNat + 512 := by
    rw [BitVec.toNat_add, show (512#64 : Word).toNat = 512 from rfl]
    exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)
  have hsubInit : CodeAt image base dp0Init := by simpa [dp0Init, sliceCode] using CodeAt.sub hcode 0 6 (by decide)
  have hoblInit : dp0SymInit.res.obligs s := by
    simp only [Result.obligs, dp0SymInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0, and_true]
    exact accessValid_of_nat _ 8 (by rw [h512_toNat]; unfold MEMORY_BYTES at *; omega) (by rw [h512_toNat]; omega)
  have hstInit := symRun_reloc dp0SymInit dp0IndepInit hsubInit s hpc hoblInit
  set u1 := dp0SymInit.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu1, SymState.toState_pc, dp0SymInit.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregInit : RegsPreserved [.x5, .x14, .x15, .x16, .x17] s u1 := SymState.regsPreserved (by decide) s _
  have hmemInit : MemEqOutside [(tblBase.toNat + 512, tblBase.toNat + 520)] s u1 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
      intro kv hkv; simp only [dp0SymInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, ha0, h512_toNat] at h1; omega)]
  have hdone1 : ∀ r < 1,
      (∀ j < 64, u1.getMem (tblBase + BitVec.ofNat 64 (8192 * r + 8 * j)) = 0#64) ∧
      (∀ x < ((V + 4) / 4) * 4, u1.getMem (tblBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)) =
        BitVec.ofNat 64 (dpCnt w (w - 2) r 0 x)) := by
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    refine ⟨fun j hj => ?_, fun x hx => ?_⟩
    · have htoNat : (tblBase + BitVec.ofNat 64 (8192 * 0 + 8 * j)).toNat = tblBase.toNat + 8 * j := by
        rw [Nat.mul_zero, Nat.zero_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
        exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)
      rw [hmemInit _ (by intro rng hrng; simp at hrng; subst hrng; left; omega)]
      exact hzero _ (by omega) (by omega)
    · cases x with
      | zero =>
        simp only [hu1, SymState.toState_getMem, dp0SymInit.res, memEval, Addr.eval, E.eval, BinOp.eval,
          ha0, Nat.mul_zero, Nat.zero_add, Nat.add_zero, show BitVec.ofNat 64 512 = 512#64 from rfl, ↓reduceIte]
        rfl
      | succ x' =>
        have htoNat : (tblBase + BitVec.ofNat 64 (8192 * 0 + 512 + 8 * (x' + 1))).toNat =
            tblBase.toNat + 512 + 8 * (x' + 1) := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega
        rw [hmemInit _ (by intro rng hrng; simp at hrng; subst hrng; right; omega),
          hzero _ (by omega) (by omega)]
        simp [dpCnt]
  have hzero1 : ∀ r, 1 ≤ r → r ≤ nh →
      (∀ j < 64, u1.getMem (tblBase + BitVec.ofNat 64 (8192 * r + 8 * j)) = 0#64) ∧
      (∀ x < ((V + 4) / 4) * 4, u1.getMem (tblBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)) = 0#64) := by
    intro r hr1 hr2
    refine ⟨fun j hj => ?_, fun x hx => ?_⟩
    · have htoNat : (tblBase + BitVec.ofNat 64 (8192 * r + 8 * j)).toNat = tblBase.toNat + 8192 * r + 8 * j := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega
      rw [hmemInit _ (by intro rng hrng; simp at hrng; subst hrng; right; omega)]
      exact hzero _ (by omega) (by omega)
    · have htoNat : (tblBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)).toNat =
          tblBase.toNat + 8192 * r + 512 + 8 * x := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)]; omega
      rw [hmemInit _ (by intro rng hrng; simp at hrng; subst hrng; right; omega)]
      exact hzero _ (by omega) (by omega)
  have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (w - 1) := by
    simp only [hu1, SymState.toState_getReg, dp0SymInit.res, RegFile.get, E.eval, BinOp.eval, ha2]
    rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
  have hu1_15 : u1.getReg .x15 = BitVec.ofNat 64 (8 * w) := by
    simp only [hu1, SymState.toState_getReg, dp0SymInit.res, RegFile.get, E.eval, BinOp.eval, ha2,
      show (3#64 : Word).toNat % 64 = 3 from rfl]
    rw [bv_shl_ofNat_eq w 3 (by decide) (by omega), show w * 2 ^ 3 = 8 * w by omega]
  obtain ⟨u2, stL, cycL, hstL_le, hcycL_le, hstL, hu2pc, hdp2, hregL, hmemL⟩ :=
    dp0_k_loop_spec hcode htbl8 htblHi nh w V hnh1 hnh hw2 hw hV (nh - 1) 1 (by omega) le_rfl u1 hu1pc
      hdone1 hzero1 (by rw [hregInit .x11 (by decide), ha1]) (by rw [hregInit .x13 (by decide), ha3])
      hu1_14 hu1_15
      (by simp [hu1, dp0SymInit.res, RegFile.get, E.eval])
      (by simp only [hu1, SymState.toState_getReg, dp0SymInit.res, RegFile.get, E.eval, BinOp.eval,
            ha0, Nat.sub_self, Nat.mul_zero, Nat.zero_add])
  have hret := Steps.of_ret hcode 54 rfl u2 hu2pc
  have hregAll : RegsPreserved wotsDpClob s u2 :=
    (hregInit.mono (by decide)).trans hregL (fun _ h => h) (fun _ h => h)
  refine ⟨u2.setPC (u2.getReg .x1 &&& ~~~1#64), 6 + stL + 1, 6 + cycL + 1,
    by omega,
    by omega,
    Steps.of_eq (hstInit.trans (hstL.trans hret))
      (by simp [dp0SymInit.res]; omega) (by simp [dp0SymInit.res]; omega),
    by change u2.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)],
    fun k hk => ⟨fun j hj => by rw [MachineState.getMem_setPC]; exact (hdp2 k hk).1 j hj,
                 fun sv hsv => by rw [MachineState.getMem_setPC]; exact (hdp2 k hk).2 sv hsv⟩,
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregAll r hr,
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [MachineState.getMem_setPC,
        hmemL a (by intro r hr; simp at hr; subst hr; omega),
        hmemInit a (by intro r hr; simp at hr; subst hr; omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfWotsDpProof
