-- New file of the 2,831-byte entry (Apache 2.0); see the submission note.
import ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers

/-!
# Pilot late restoration of the opposite top half (`PilotLastJoin.lean`)

Part of the 2,831-byte pilot. Machine proof of the two blocks reached only from the layer-3,
`k = 8` sibling site of `ht_verify` (`t0 = ADDR_AUTH_TOP`, computed half `x` in `s4:s5:s6`):

* `restore_byte` (`0x28d4`, 6 insns, appended): `a1 := r` (the saved message residue at
  `POS + 40`), `t4 := (99 * (x.lo - r)) mod 256`, jump to `restore_product`;
* `restore_product` (`0x107c`, 21 insns, the reused early block of `vf_start`):
  `q := q0 | t4 = q0 + t4` (the zero-holed quotient has a zero low byte), `y := 83531 q + r` in
  two-limb arithmetic, `hv_fail` iff `y ≥ MERKLE_RADIX` (equality included), otherwise
  `NodeAt AUTH_TOP y` and a jump to `hv_sib_ready` (`ht_verify[197]`).

`vf_restore_spec` matches `Codec.authTopRestore q0 r x` exactly. Both blocks are addressed relative to
the `ht_verify` base (`+0x460`, `-0x13f8`) so the generic HT proofs can carry them.
-/

namespace ShrincsGolfCandidate.M167_2831.Machine.PilotLastJoin

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Arithmetic -/

/-- The restored low byte of the opposite half's quotient (`99` inverts `83531` modulo `256`). -/
def restoreByte (carry : Nat) (x : Node) : Nat := (99 * (x.toNat + 255 * carry)) % 256

theorem restoreByte_lt (carry : Nat) (x : Node) : restoreByte carry x < 256 := Nat.mod_lt _ (by decide)

theorem authTopRestore_eq (q0 carry : Nat) (x : Node) :
    authTopRestore q0 carry x = authTopReconstruct (q0 + restoreByte carry x) carry := rfl

/-- `restore_byte`: `((x.lo - r) * 99) & 255` (wrapping `SUB`/`MUL`) is the Nat byte of `authTopRestore`. -/
theorem restore_byte_word (x : Node) (carry : Nat) (hc : carry < 2 ^ 64) :
    (nodeLo0 x - BitVec.ofNat 64 carry) * 99#64 &&& 255#64 =
      BitVec.ofNat 64 (restoreByte carry x) := by
  have hx : (nodeLo0 x).toNat = x.toNat % 2 ^ 64 := by
    simp [nodeLo0, BitVec.extractLsb'_toNat]
  apply BitVec.eq_of_toNat_eq
  rw [show (255#64 : Word) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, bv_and_mask_toNat _ 8 (by decide),
    BitVec.toNat_mul, BitVec.toNat_sub, hx, bv_ofNat_toNat_of_lt hc,
    bv_ofNat_toNat_of_lt (lt_trans (restoreByte_lt carry x) (by decide))]
  unfold restoreByte
  have h99 : (99#64 : Word).toNat = 99 := rfl
  rw [h99]
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have h8 : (2 : Nat) ^ 8 = 256 := by norm_num
  rw [h64, h8]
  rw [h64] at hc
  omega

/-- `or t1, t1, t4`: the zero low byte of `q0` makes the OR an addition, without carry into the high limb. -/
theorem restore_q_words {q0 d : Nat} (hq0 : q0 % 256 = 0) (hd : d < 256) :
    BitVec.ofNat 64 (q0 % 2 ^ 64) ||| BitVec.ofNat 64 d = BitVec.ofNat 64 ((q0 + d) % 2 ^ 64) ∧
    BitVec.ofNat 64 (q0 / 2 ^ 64) = BitVec.ofNat 64 ((q0 + d) / 2 ^ 64) := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have hlo : (q0 + d) % 2 ^ 64 = q0 % 2 ^ 64 + d := by rw [h64]; omega
  have hhi : (q0 + d) / 2 ^ 64 = q0 / 2 ^ 64 := by rw [h64]; omega
  refine ⟨?_, by rw [hhi]⟩
  have hA : q0 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hsum : q0 % 2 ^ 64 + d < 2 ^ 64 := by rw [← hlo]; exact Nat.mod_lt _ (by positivity)
  have hd64 : d < 2 ^ 64 := by omega
  rw [hlo, BitVec.or_comm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt hd64, bv_ofNat_toNat_of_lt hA, bv_ofNat_toNat_of_lt hsum]
  set a := q0 % 2 ^ 64 with ha_def
  have ha256 : a % 256 = 0 := by rw [ha_def, h64]; omega
  have ha : a = (a / 256) <<< 8 := by rw [Nat.shiftLeft_eq]; norm_num; omega
  have hd8 : d < 2 ^ 8 := by norm_num; omega
  calc d ||| a = d ||| ((a / 256) <<< 8) := by rw [← ha]
    _ = d + a / 256 * 2 ^ 8 := nat_lor_eq_add_of_shift hd8
    _ = a + d := by norm_num; omega

/-- Clearing the low byte cannot push the restored quotient over its radix (`132 * 2^104` is a multiple of 256). -/
theorem restore_q_lt {q0 d : Nat} (hq0 : q0 % 256 = 0) (hq0lt : q0 < AUTH_TOP_HI_RADIX * 2 ^ 104)
    (hd : d < 256) : q0 + d < AUTH_TOP_HI_RADIX * 2 ^ 104 := by
  have h : AUTH_TOP_HI_RADIX * 2 ^ 104 = 2677278067682020495961037169754112 := by
    norm_num [AUTH_TOP_HI_RADIX]
  rw [h] at hq0lt ⊢
  omega

/-- Local copy of `VfStartStages.authTopRem_fit` (that module sits above the climb proofs). -/
theorem pilot_authTopRem_fit {rem carry : Nat}
    (hrem : rem < AUTH_TOP_HI_RADIX * 2 ^ 104) (hcarry : carry < HMSG_T_MSG) :
    rem * HMSG_T_MSG + carry < 2 ^ 128 := by
  have hrem1 : rem + 1 ≤ 132 * 2 ^ 104 := hrem
  have hmul : (rem + 1) * 83531 ≤ 132 * 2 ^ 104 * 83531 := Nat.mul_le_mul_right 83531 hrem1
  have h1 : rem * 83531 + carry < (rem + 1) * 83531 := by
    rw [Nat.add_mul, Nat.one_mul]; unfold HMSG_T_MSG at hcarry; omega
  have hcoef : 132 * 83531 ≤ 2 ^ 24 := by decide
  have h2 : 132 * 2 ^ 104 * 83531 ≤ 2 ^ 24 * 2 ^ 104 := by
    rw [show 132 * 2 ^ 104 * 83531 = (132 * 83531) * 2 ^ 104 by ring]
    exact Nat.mul_le_mul_right _ hcoef
  have h128 : 2 ^ 24 * 2 ^ 104 = 2 ^ 128 := by rw [← pow_add]
  unfold HMSG_T_MSG; omega

/-! ### Symbolic blocks -/

private def pjRB : List (BitVec 32) := CODE_VF_restore_byte
shrincs_block pjSymRB := symRun {} pjRB 0x1000#64 10
private theorem pjIndepRB : allPcIndep pjRB = true := rfl
private theorem pjMemRB   : pjSymRB.res.st.mem = [] := rfl
private theorem pjPresRB  : regFilePreserved [.x11, .x29, .x30] pjSymRB.res.st.regs = true := rfl

private def pjRPA : List (BitVec 32) := sliceCode CODE_VF_restore_product 0 16
shrincs_block pjSymRPA := symRun {} pjRPA 0x1000#64 20
private theorem pjIndepRPA : allPcIndep pjRPA = true := rfl
private theorem pjMemRPA   : pjSymRPA.res.st.mem = [] := rfl
private theorem pjPresRPA  :
    regFilePreserved [.x6, .x7, .x28, .x29, .x30, .x31] pjSymRPA.res.st.regs = true := rfl

private def pjRPBad : List (BitVec 32) := sliceCode CODE_VF_restore_product 16 1
shrincs_block pjSymRPBad := symRun {} pjRPBad 0x1000#64 4
private theorem pjIndepRPBad : allPcIndep pjRPBad = true := rfl
private theorem pjMemRPBad   : pjSymRPBad.res.st.mem = [] := rfl
private theorem pjPresRPBad  : regFilePreserved [] pjSymRPBad.res.st.regs = true := rfl

private def pjRPGood : List (BitVec 32) := sliceCode CODE_VF_restore_product 17 4
shrincs_block pjSymRPGood := symRun {} pjRPGood 0x1000#64 8
private theorem pjIndepRPGood : allPcIndep pjRPGood = true := rfl
private theorem pjPresRPGood  : regFilePreserved [] pjSymRPGood.res.st.regs = true := rfl

private theorem pc_add (base a b c : Word) (h : a + b = c) : base + a + b = base + c := by
  rw [BitVec.add_assoc, h]

/-- Registers written by `restore_byte` + `restore_product` on either outcome. -/
def restoreClob : List Reg := [.x6, .x7, .x11, .x28, .x29, .x30, .x31]

/-! ### `restore_byte` + `restore_product` -/

/-- Late restoration and range check of the opposite top half (`authTopRestore`), entered at
    `restore_byte` with `t0 = ADDR_AUTH_TOP` and the computed half's low word in `s4`.
    Failure: `hv_fail` (`ht_verify[255]`), no store. Success: `NodeAt AUTH_TOP y`,
    `hv_sib_ready` (`ht_verify[197]`) with `t0` unchanged. -/
theorem vf_restore_spec {image : Image} {base : Word}
    (hrb : CodeAt image (base + 0x460#64) CODE_VF_restore_byte)
    (hrp : CodeAt image (base - 0x13f8#64) CODE_VF_restore_product)
    (q0 carry : Nat) (x : Node)
    (hq0 : q0 % 256 = 0) (hq0lt : q0 < AUTH_TOP_HI_RADIX * 2 ^ 104) (hcarry : carry < HMSG_T_MSG)
    (s : MachineState) (hro : RodataAt s)
    (hpc : s.pc = base + 0x460#64)
    (hx5 : s.getReg .x5 = ADDR_AUTH_TOP)
    (hx20 : s.getReg .x20 = nodeLo0 x)
    (hqLo : s.getMem ADDR_CARRY_REM = BitVec.ofNat 64 (q0 % 2 ^ 64))
    (hqHi : s.getMem (ADDR_CARRY_REM + 8#64) = BitVec.ofNat 64 (q0 / 2 ^ 64))
    (hcm : s.getMem (ADDR_POS + 40#64) = BitVec.ofNat 64 carry) :
    match authTopRestore q0 carry x with
    | none =>
        ∃ st cyc t, st ≤ 23 ∧ cyc ≤ 35 ∧ Steps image s st cyc t ∧
          t.pc = base + BitVec.ofNat 64 (4 * 255) ∧
          RegsPreserved restoreClob s t ∧ (∀ a, t.getMem a = s.getMem a)
    | some y =>
        ∃ st cyc t, st ≤ 26 ∧ cyc ≤ 38 ∧ Steps image s st cyc t ∧
          t.pc = base + BitVec.ofNat 64 (4 * 197) ∧
          NodeAt t ADDR_AUTH_TOP y ∧
          RegsPreserved restoreClob s t ∧
          MemEqOutside [(0x1340, 0x1358)] s t := by
  rw [authTopRestore_eq]
  unfold authTopReconstruct
  dsimp only
  have hx5' : s.getReg .x5 = 4928#64 := hx5
  have hqLo' : s.getMem 4240#64 = BitVec.ofNat 64 (q0 % 2 ^ 64) := hqLo
  have hqHi0 : s.getMem 4248#64 = BitVec.ofNat 64 (q0 / 2 ^ 64) := hqHi
  have hcm' : s.getMem 4360#64 = BitVec.ofNat 64 carry := hcm
  have hTmsg : s.getMem 16776736#64 = BitVec.ofNat 64 HMSG_T_MSG := hro.hmsgConsts.2.2.2.2.2.2.1
  -- `t0 = 0x1340` plus the sign-extended offsets of `restore_byte` / `restore_product` and the three stores
  have hA1108 : (4928#64 : Word) + 18446744073709551048#64 = 4360#64 := rfl
  have hA1090 : (4928#64 : Word) + 18446744073709550928#64 = 4240#64 := rfl
  have hA1098 : (4928#64 : Word) + 18446744073709550936#64 = 4248#64 := rfl
  have hS0 : (4928#64 : Word) + 0#64 = 4928#64 := rfl
  have hS8 : (4928#64 : Word) + 8#64 = 4936#64 := rfl
  have hS16 : (4928#64 : Word) + 16#64 = 4944#64 := rfl
  have hcarry64 : carry < 2 ^ 64 := by unfold HMSG_T_MSG at hcarry; omega
  set d := restoreByte carry x with hd_def
  have hd256 : d < 256 := restoreByte_lt carry x
  have hqw := restore_q_words hq0 hd256
  have hqHi' : s.getMem 4248#64 = BitVec.ofNat 64 ((q0 + d) / 2 ^ 64) := hqHi0.trans hqw.2
  -- `[restore_byte]` 6 insns
  have hst1 := symRun_reloc pjSymRB pjIndepRB hrb s hpc
    (by simp only [Result.obligs, pjSymRB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5'] <;> decide)
  set u1 := pjSymRB.res.st.toState s (pjSymRB.res.pc.eval s + ((base + 0x460#64) - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved [.x11, .x29, .x30] s u1 := SymState.regsPreserved pjPresRB s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil pjMemRB s _
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 carry := by
    simp only [hu1, SymState.toState_getReg, pjSymRB.res, RegFile.get, E.eval, BinOp.eval, hx5', hA1108, hcm']
  have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 d := by
    simp only [hu1, SymState.toState_getReg, pjSymRB.res, RegFile.get, E.eval, BinOp.eval, hx5', hA1108, hcm', hx20]
    exact restore_byte_word x carry hcarry64
  have hu1_5 : u1.getReg .x5 = 4928#64 := by rw [hreg1 .x5 (by decide), hx5']
  have hrp' : CodeAt image (base + 0xffffffffffffec08#64) CODE_VF_restore_product := by
    have h : base - 0x13f8#64 = base + 0xffffffffffffec08#64 := by
      rw [BitVec.sub_eq_add_neg]; exact congrArg (base + ·) (by decide)
    rw [← h]; exact hrp
  have hu1pc : u1.pc = base + 0xffffffffffffec08#64 := by
    simp only [hu1, SymState.toState_pc, pjSymRB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  -- `[restore_product 0..15]` through the range branch
  have hsubA : CodeAt image (base + 0xffffffffffffec08#64) pjRPA := by
    simpa [pjRPA, sliceCode] using CodeAt.sub hrp' 0 16 (by decide)
  have hst2 := symRun_reloc pjSymRPA pjIndepRPA hsubA u1 hu1pc
    (by simp only [Result.obligs, pjSymRPA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1_5] <;>
      decide)
  set u2 := pjSymRPA.res.st.toState u1
    (pjSymRPA.res.pc.eval u1 + ((base + 0xffffffffffffec08#64) - 0x1000#64)) with hu2
  have hreg2 : RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] u1 u2 := SymState.regsPreserved pjPresRPA u1 _
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil pjMemRPA u1 _ a).trans (hmem1 a)
  have hqLo1 : u1.getMem 4240#64 = BitVec.ofNat 64 (q0 % 2 ^ 64) := (hmem1 _).trans hqLo'
  have hqHi1 : u1.getMem 4248#64 = BitVec.ofNat 64 ((q0 + d) / 2 ^ 64) := (hmem1 _).trans hqHi'
  have hTmsg1 : u1.getMem 16776736#64 = BitVec.ofNat 64 HMSG_T_MSG := (hmem1 _).trans hTmsg
  have hfit := pilot_authTopRem_fit (restore_q_lt hq0 hq0lt hd256) hcarry
  have hm := u128_mul_add_merkle (rem := q0 + d) (T := HMSG_T_MSG) (carry := carry)
    (by decide) hcarry64 hfit
  dsimp only at hm
  set lo : Word := BitVec.ofNat 64 ((q0 + d) % 2 ^ 64) * BitVec.ofNat 64 HMSG_T_MSG + BitVec.ofNat 64 carry
  set cr : Word := if lo.ult (BitVec.ofNat 64 carry) = true then 1 else 0
  set hi : Word := rv64_mulhu (BitVec.ofNat 64 ((q0 + d) % 2 ^ 64)) (BitVec.ofNat 64 HMSG_T_MSG) +
    BitVec.ofNat 64 ((q0 + d) / 2 ^ 64) * BitVec.ofNat 64 HMSG_T_MSG + cr
  have hu2_29 : u2.getReg .x29 = lo := by
    simp only [hu2, SymState.toState_getReg, pjSymRPA.res, RegFile.get, E.eval, BinOp.eval,
      hu1_5, hA1090, hA1098, hqLo1, hTmsg1, hu1_29, hu1_11, hqw.1, lo]
  have hu2_30 : u2.getReg .x30 = hi := by
    simp only [hu2, SymState.toState_getReg, pjSymRPA.res, RegFile.get, E.eval, BinOp.eval,
      hu1_5, hA1090, hA1098, hqLo1, hqHi1, hTmsg1, hu1_29, hu1_11, hqw.1, hi, cr, lo, BitVec.ult]
  have hu2_5 : u2.getReg .x5 = 4928#64 := by rw [hreg2 .x5 (by decide), hu1_5]
  have hreg12 : RegsPreserved restoreClob s u2 :=
    (hreg1.mono (by decide)).trans (hreg2.mono (by decide)) (fun _ h => h) (fun _ h => h)
  by_cases hlt : (q0 + d) * HMSG_T_MSG + carry < MERKLE_RADIX
  · rw [if_pos hlt]
    have hult_true : (hi >>> 56).ult 167#64 = true := hm.2.2.1.mpr hlt
    have hu2pc : u2.pc = base + 0xffffffffffffec4c#64 := by
      rw [hu2, SymState.toState_pc]
      simp only [pjSymRPA.res, E.eval, BinOp.eval, CmpOp.eval, hu1_5, hA1090, hA1098, hqLo1, hqHi1, hTmsg1,
        hu1_29, hu1_11, hqw.1, show (56#64 : Word).toNat % 64 = 56 from rfl]
      change (if ((hi >>> 56).ult 167#64) then _ else _) + _ = _
      rw [hult_true, if_pos rfl]
      exact bv_reloc_off base _ _ _ rfl
    have hsubG : CodeAt image (base + 0xffffffffffffec4c#64) pjRPGood := by
      have h := CodeAt.sub hrp' 17 4 (by decide)
      rwa [pc_add base _ _ 0xffffffffffffec4c#64 (by decide)] at h
    have hst3 := symRun_reloc pjSymRPGood pjIndepRPGood hsubG u2 hu2pc
      (by simp only [Result.obligs, pjSymRPGood.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hu2_5] <;> decide)
    set u3 := pjSymRPGood.res.st.toState u2
      (pjSymRPGood.res.pc.eval u2 + ((base + 0xffffffffffffec4c#64) - 0x1000#64)) with hu3
    have hreg3 : RegsPreserved [] u2 u3 := SymState.regsPreserved pjPresRPGood u2 _
    have hparts := hm.2.2.2 hlt
    refine ⟨pjSymRB.res.steps + pjSymRPA.res.steps + pjSymRPGood.res.steps,
      pjSymRB.res.cycles + pjSymRPA.res.cycles + pjSymRPGood.res.cycles, u3,
      by simp [pjSymRB.res, pjSymRPA.res, pjSymRPGood.res],
      by simp [pjSymRB.res, pjSymRPA.res, pjSymRPGood.res],
      (hst1.trans hst2).trans hst3,
      by rw [hu3, SymState.toState_pc]; simp only [pjSymRPGood.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      ⟨by rw [hu3, SymState.toState_getMem]
          simp only [pjSymRPGood.res, memEval, Addr.eval, E.eval, BinOp.eval, hu2_5, hS0, hS8, hS16, ADDR_AUTH_TOP,
            hu2_29, hparts.1,
            show (4928#64 : Word) ≠ 4944#64 by decide, show (4928#64 : Word) ≠ 4936#64 by decide, ↓reduceIte],
       by rw [hu3, SymState.toState_getMem]
          simp only [pjSymRPGood.res, memEval, Addr.eval, E.eval, BinOp.eval, hu2_5, hS0, hS8, hS16, ADDR_AUTH_TOP,
            hu2_30, hparts.2.1, show (4936#64 : Word) ≠ 4928#64 by decide,
            show (4936#64 : Word) ≠ 4944#64 by decide, show (4928#64 : Word) + 8#64 = 4936#64 from rfl, ↓reduceIte],
       by rw [hu3, SymState.toState_getMem]
          simp only [pjSymRPGood.res, memEval, Addr.eval, E.eval, BinOp.eval, hu2_5, hS0, hS8, hS16, ADDR_AUTH_TOP,
            hparts.2.2, show (4944#64 : Word) ≠ 4928#64 by decide, show (4944#64 : Word) ≠ 4936#64 by decide,
            show (4928#64 : Word) + 16#64 = 4944#64 from rfl, ↓reduceIte]⟩,
      hreg12.trans (hreg3.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
          intro kv hkv; simp only [pjSymRPGood.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;> (
            intro heq; have h1 := congrArg BitVec.toNat heq
            simp only [Addr.eval, E.eval, BinOp.eval, hu2_5, hS0, hS8, hS16] at h1
            first | (change a.toNat = 0x1340 at h1; omega)
                  | (change a.toNat = 0x1348 at h1; omega)
                  | (change a.toNat = 0x1350 at h1; omega))), hmem2]⟩
  · rw [if_neg hlt]
    have hult_false : (hi >>> 56).ult 167#64 = false := by
      cases hc : (hi >>> 56).ult 167#64
      · rfl
      · exact False.elim (hlt (hm.2.2.1.mp hc))
    have hu2pc : u2.pc = base + 0xffffffffffffec48#64 := by
      rw [hu2, SymState.toState_pc]
      simp only [pjSymRPA.res, E.eval, BinOp.eval, CmpOp.eval, hu1_5, hA1090, hA1098, hqLo1, hqHi1, hTmsg1,
        hu1_29, hu1_11, hqw.1, show (56#64 : Word).toNat % 64 = 56 from rfl]
      change (if ((hi >>> 56).ult 167#64) then _ else _) + _ = _
      rw [hult_false, if_neg (by decide)]
      exact bv_reloc_off base _ _ _ rfl
    have hsubB : CodeAt image (base + 0xffffffffffffec48#64) pjRPBad := by
      have h := CodeAt.sub hrp' 16 1 (by decide)
      rwa [pc_add base _ _ 0xffffffffffffec48#64 (by decide)] at h
    have hst3 := symRun_reloc pjSymRPBad pjIndepRPBad hsubB u2 hu2pc
      (by simp [Result.obligs, pjSymRPBad.res, Oblig.all])
    set u3 := pjSymRPBad.res.st.toState u2
      (pjSymRPBad.res.pc.eval u2 + ((base + 0xffffffffffffec48#64) - 0x1000#64)) with hu3
    have hreg3 : RegsPreserved [] u2 u3 := SymState.regsPreserved pjPresRPBad u2 _
    refine ⟨pjSymRB.res.steps + pjSymRPA.res.steps + pjSymRPBad.res.steps,
      pjSymRB.res.cycles + pjSymRPA.res.cycles + pjSymRPBad.res.cycles, u3,
      by simp [pjSymRB.res, pjSymRPA.res, pjSymRPBad.res],
      by simp [pjSymRB.res, pjSymRPA.res, pjSymRPBad.res],
      (hst1.trans hst2).trans hst3,
      by rw [hu3, SymState.toState_pc]; simp only [pjSymRPBad.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      hreg12.trans (hreg3.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => (SymState.memEq_of_nil pjMemRPBad u2 _ a).trans (hmem2 a)⟩

end ShrincsGolfCandidate.M167_2831.Machine.PilotLastJoin
