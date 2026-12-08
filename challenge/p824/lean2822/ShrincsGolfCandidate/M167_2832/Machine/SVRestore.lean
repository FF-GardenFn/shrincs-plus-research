import ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
import ShrincsGolfCandidate.M167_2832.Machine.SVVerifyCode

/-! Restoration of the travelling sibling. All addresses below are relative to ht_verify.
    The normalized quotient is q; the value in the Wide carry slot is 256*q. -/
namespace ShrincsGolfCandidate.M167_2832.Machine.SVRestore

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.SVVerifyCode
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Arithmetic -/

private abbrev W (n : Nat) : Word := BitVec.ofNat 64 n

/-- Low and high words after SRLI/SLLI/OR/SRLI discard the staged zero byte. -/
theorem unstage_words (q : Nat) (hq : q < 111 * 2^96) :
    let z := 256*q
    (W (z % 2^64) >>> 8 ||| (W (z / 2^64) <<< 56)) = W (q % 2^64) ∧
    W (z / 2^64) >>> 8 = W (q / 2^64) := by
  dsimp only
  have hz : 256*q / 2^64 < 2^64 := by omega
  have hlo : (W (256*q % 2^64) >>> 8).toNat = q % 2^56 := by
    rw [bv_shr_ofNat_toNat _ _ (Nat.mod_lt _ (by decide))]; omega
  have hhi : (W (256*q / 2^64) <<< 56).toNat = ((q / 2^56) % 256) <<< 56 := by
    simp only [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt hz, Nat.shiftLeft_eq]; omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, hlo, hhi, nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide : 0 < 2^56)),
        bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [bv_shr_ofNat_toNat _ _ hz, bv_ofNat_toNat_of_lt (by omega)]; omega

private def digit (x : Node) (r : Nat) := (22 * (x.toNat % 161 + 161 - r % 161)) % 161

/-- REMU on each of two limbs; the added 161 prevents underflow even if x < r.
    No congruence modulo 2^64 is used for a subtraction modulo 161. -/
theorem digit_words (x : Node) (hx : InMerkle x) (r : Nat) (hr : r < HMSG_T_MSG) :
    rv64_remu (((rv64_remu (nodeLo0 x) 161#64 + rv64_remu (nodeLo1 x) 161#64 * 121#64
      + 161#64) - rv64_remu (W r) 161#64) * 22#64) 161#64 = W (digit x r) := by
  let l := (nodeLo0 x).toNat
  let h := (nodeLo1 x).toNat
  have hx128 := lt_trans hx merkleRadix_lt
  have hl : l = x.toNat % 2^64 := by simp [l, nodeLo0, BitVec.extractLsb'_toNat]
  have hh : h = x.toNat / 2^64 := by
    simp only [h, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have splitX : x.toNat = 2^64*h + l := by rw [hl,hh,Nat.div_add_mod]
  have modX : x.toNat % 161 = (l%161 + h%161*121) % 161 := by
    calc
      x.toNat % 161 = (2^64*h + l) % 161 := congrArg (· % 161) splitX
      _ = _ := by
        rw [Nat.add_mod (2^64*h) l, Nat.mul_mod (2^64) h, show 2^64 % 161 = 121 from rfl,
          Nat.mod_add_mod, Nat.mul_comm 121, Nat.add_comm]
  have rr : r < 2^64 := by change r < 128500 at hr; omega
  have remW (w : Word) : rv64_remu w 161#64 = W (w.toNat % 161) := by
    have divisor : (161#64 : Word).toNat = 161 :=
      bv_ofNat_toNat_of_lt (n := 161) (by decide)
    have hfit : w.toNat % 161 < 2^64 :=
      lt_trans (Nat.mod_lt _ (by decide : 0 < 161)) (by decide : 161 < 2^64)
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat w 161#64 (by decide), divisor, bv_ofNat_toNat_of_lt hfit]
  change rv64_remu (((rv64_remu (nodeLo0 x) 161#64 + rv64_remu (nodeLo1 x) 161#64 * W 121
    + W 161) - rv64_remu (W r) 161#64) * W 22) 161#64 = _
  rw [remW (nodeLo0 x), remW (nodeLo1 x), remW (W r), bv_ofNat_toNat_of_lt rr]
  change rv64_remu (((W (l%161) + W (h%161) * W 121 + W 161) - W (r%161)) * W 22) 161#64 = _
  rw [bv_ofNat_mul (h%161) 121, bv_ofNat_add (l%161) _, bv_ofNat_add _ 161,
    bv_ofNat_sub (by omega) (by omega), bv_ofNat_mul _ 22, rv64_remu_ofNat _ 161 (by omega) (by decide) (by decide)]
  unfold digit
  rw [modX]
  apply congrArg W
  let m := l%161 + h%161*121
  let k := r%161
  change ((m + 161 - k) * 22) % 161 = (22 * (m%161 + 161 - k)) % 161
  have hk : k < 161 := Nat.mod_lt _ (by decide)
  have splitM : m+161-k = (m%161+161-k) + (m/161)*161 := by omega
  rw [splitM, Nat.add_mul, show (m/161)*161*22 = ((m/161)*22)*161 by ring,
    Nat.add_mul_mod_self_right, Nat.mul_comm]

/-- Reinsert the low byte without changing either of the other two node words. -/
theorem lower_parts (wire : VerifyWireLaws) (y x : Node) (hz : y.toNat % 256 = 0) :
    nodeLo0 (restoreLower y x) = nodeLo0 y ||| (nodeLo0 x &&& 255#64) ∧
    nodeLo1 (restoreLower y x) = nodeLo1 y ∧ nodeHiBit (restoreLower y x) = nodeHiBit y := by
  rw [wire.lowerEq y x hz]
  have mask (j : Nat) (hj : 8 ≤ j) : (255 : Nat).testBit j = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 255 < 2^8) (Nat.pow_le_pow_right (by decide) hj))
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeLo0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_ofNat, Nat.zero_add, hi, show i < 129 by omega, decide_true, Bool.true_and]
  · constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [nodeLo1, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_ofNat, hi, show 64+i < 129 by omega, decide_true, Bool.true_and,
        mask (64+i) (by omega), Bool.and_false, Bool.or_false]
    · simp [nodeHiBit, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, mask 128 (by decide)]

/-! ### Symbolic blocks -/

private abbrev sliceCode (code : List (BitVec 32)) (off len : Nat) : List (BitVec 32) :=
  (code.drop off).take len

private def pjRB : List (BitVec 32) := CODE_restore_top
shrincs_block pjSymRB := symRun {} pjRB 0x1000#64 28
private theorem pjIndepRB : allPcIndep pjRB = true := rfl
private theorem pjMemRB   : pjSymRB.res.st.mem = [] := rfl
private theorem pjPresRB  : regFilePreserved [.x6,.x7,.x11,.x12,.x29,.x30,.x31] pjSymRB.res.st.regs = true := rfl

private def pjRPA : List (BitVec 32) := sliceCode SVVerifyCode.CODE_VF_restore_add 0 16
shrincs_block pjSymRPA := symRun {} pjRPA 0x1000#64 20
private theorem pjIndepRPA : allPcIndep pjRPA = true := rfl
private theorem pjMemRPA   : pjSymRPA.res.st.mem = [] := rfl
private theorem pjPresRPA  :
    regFilePreserved [.x6, .x7, .x28, .x29, .x30, .x31] pjSymRPA.res.st.regs = true := rfl

private def pjRPBad : List (BitVec 32) := sliceCode SVVerifyCode.CODE_VF_restore_add 16 1
shrincs_block pjSymRPBad := symRun {} pjRPBad 0x1000#64 4
private theorem pjIndepRPBad : allPcIndep pjRPBad = true := rfl
private theorem pjMemRPBad   : pjSymRPBad.res.st.mem = [] := rfl
private theorem pjPresRPBad  : regFilePreserved [] pjSymRPBad.res.st.regs = true := rfl

private def pjRPGood : List (BitVec 32) := sliceCode SVVerifyCode.CODE_VF_restore_add 17 4
shrincs_block pjSymRPGood := symRun {} pjRPGood 0x1000#64 8
private theorem pjIndepRPGood : allPcIndep pjRPGood = true := rfl
private theorem pjPresRPGood  : regFilePreserved [] pjSymRPGood.res.st.regs = true := rfl

private theorem pc_add (base a b c : Word) (h : a + b = c) : base + a + b = base + c := by
  rw [BitVec.add_assoc, h]

/-- Registers written by `restore_top` + `restore_add` on either outcome. -/
def restoreClob : List Reg := [.x6, .x7, .x11, .x12, .x28, .x29, .x30, .x31]

private theorem reconstruct_choice (q r : Nat) :
    authTopReconstruct q r =
      (if q * HMSG_T_MSG + r < MERKLE_RADIX then
        some (BitVec.ofNat 129 (q * HMSG_T_MSG + r)) else none) := rfl

/-- From the top tail through the branch in vf_start. A range failure makes no store. -/
theorem vf_restore_spec (wire : VerifyWireLaws) {image : Image} {base : Word}
    (hrb : CodeAt image (base + 0x4b0#64) CODE_restore_top)
    (hrp : CodeAt image (base - 0x13f8#64) SVVerifyCode.CODE_VF_restore_add)
    (q carry : Nat) (x : Node) (hx : InMerkle x)
    (hq : q < 111 * 2^96) (hcarry : carry < HMSG_T_MSG)
    (s : MachineState) (hro : RodataAt s)
    (hpc : s.pc = base + 0x4b0#64)
    (hx5 : s.getReg .x5 = ADDR_AUTH_TOP)
    (hx20 : s.getReg .x20 = nodeLo0 x) (hx21 : s.getReg .x21 = nodeLo1 x)
    (hqLo : s.getMem ADDR_CARRY_REM = BitVec.ofNat 64 (256*q % 2 ^ 64))
    (hqHi : s.getMem (ADDR_CARRY_REM + 8#64) = BitVec.ofNat 64 (256*q / 2 ^ 64))
    (hcm : s.getMem (ADDR_POS + 40#64) = BitVec.ofNat 64 carry) :
    match restoreTop q x carry with
    | none =>
        ∃ t, Steps image s 41 77 t ∧
          t.pc = base + BitVec.ofNat 64 (4 * 255) ∧
          RegsPreserved restoreClob s t ∧ (∀ a, t.getMem a = s.getMem a)
    | some y =>
        ∃ t, Steps image s 44 80 t ∧
          t.pc = base + BitVec.ofNat 64 (4 * 197) ∧
          NodeAt t ADDR_AUTH_TOP y ∧
          RegsPreserved restoreClob s t ∧
          MemEqOutside [(0x1340, 0x1358)] s t := by
  have hx5' : s.getReg .x5 = 4928#64 := hx5
  have hqLo' : s.getMem 4240#64 = BitVec.ofNat 64 (256*q % 2 ^ 64) := hqLo
  have hqHi0 : s.getMem 4248#64 = BitVec.ofNat 64 (256*q / 2 ^ 64) := hqHi
  have hcm' : s.getMem 4360#64 = BitVec.ofNat 64 carry := hcm
  have hTmsg : s.getMem 16776736#64 = BitVec.ofNat 64 HMSG_T_MSG := hro.hmsgConsts.2.2.2.2.2.2.1
  -- `t0 = 0x1340` plus the sign-extended offsets of `restore_top` / `restore_add` and the three stores
  have hA1108 : (4928#64 : Word) + 18446744073709551048#64 = 4360#64 := rfl
  have hA1090 : (4928#64 : Word) + 18446744073709550928#64 = 4240#64 := rfl
  have hA1098 : (4928#64 : Word) + 18446744073709550936#64 = 4248#64 := rfl
  have hS0 : (4928#64 : Word) + 0#64 = 4928#64 := rfl
  have hS8 : (4928#64 : Word) + 8#64 = 4936#64 := rfl
  have hS16 : (4928#64 : Word) + 16#64 = 4944#64 := rfl
  have hcarry64 : carry < 2 ^ 64 := by unfold HMSG_T_MSG at hcarry; omega
  let d := digit x carry
  let Q := 161*q+d
  have top : restoreTop q x carry = authTopReconstruct Q carry :=
    wire.topEq q x carry hq hx hcarry
  have choice := top.trans (reconstruct_choice Q carry)
  have hd : d < 161 := Nat.mod_lt _ (by decide)
  have hfit : Q * HMSG_T_MSG + carry < 2^128 := by
    change carry < 128500 at hcarry
    change (161*q+d)*128500+carry < 2^128
    omega
  have hsh := unstage_words q hq
  dsimp only at hsh
  have hm161 := u128_mul_add_merkle (rem := q) (T := 161) (carry := d)
    (by decide) (by omega) (by omega : q*161+d < 2^128)
  dsimp only at hm161
  have hQ : q*161+d = Q := by dsimp [Q]; omega
  rw [hQ] at hm161
  have hst1 := symRun_reloc pjSymRB pjIndepRB hrb s hpc
    (by simp only [Result.obligs, pjSymRB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5'] <;> decide)
  set u1 := pjSymRB.res.st.toState s (pjSymRB.res.pc.eval s + ((base + 0x4b0#64) - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved [.x6,.x7,.x11,.x12,.x29,.x30,.x31] s u1 := SymState.regsPreserved pjPresRB s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil pjMemRB s _
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 carry := by
    simp only [hu1, SymState.toState_getReg, pjSymRB.res, RegFile.get, E.eval, BinOp.eval, hx5', hA1108, hcm']
  have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 d := by
    simpa only [hu1, SymState.toState_getReg, pjSymRB.res, RegFile.get, E.eval, BinOp.eval, hx5',
      hA1108, hcm', hx20,hx21] using digit_words x hx carry hcarry
  have hprod0 : u1.getReg .x6 = W (q % 2^64) * 161#64 := by
    simp only [hu1, SymState.toState_getReg, pjSymRB.res, RegFile.get, E.eval, BinOp.eval, hx5',
      hA1090, hA1098, hqLo', hqHi0, show (8#64 : Word).toNat % 64 = 8 from rfl,
      show (56#64 : Word).toNat % 64 = 56 from rfl, hsh.1]
  have hprod1 : u1.getReg .x7 = rv64_mulhu (W (q % 2^64)) 161#64 + W (q / 2^64) * 161#64 := by
    simp only [hu1, SymState.toState_getReg, pjSymRB.res, RegFile.get, E.eval, BinOp.eval, hx5',
      hA1090, hA1098, hqLo', hqHi0, show (8#64 : Word).toNat % 64 = 8 from rfl,
      show (56#64 : Word).toNat % 64 = 56 from rfl, hsh.1, hsh.2]
    exact BitVec.add_comm _ _
  have hu1_5 : u1.getReg .x5 = 4928#64 := by rw [hreg1 .x5 (by decide), hx5']
  have hrp' : CodeAt image (base + 0xffffffffffffec08#64) SVVerifyCode.CODE_VF_restore_add := by
    have h : base - 0x13f8#64 = base + 0xffffffffffffec08#64 := by
      rw [BitVec.sub_eq_add_neg]; exact congrArg (base + ·) (by decide)
    rw [← h]; exact hrp
  have hu1pc : u1.pc = base + 0xffffffffffffec08#64 := by
    simp only [hu1, SymState.toState_pc, pjSymRB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  -- `[restore_add 0..15]` through the range branch
  have hsubA : CodeAt image (base + 0xffffffffffffec08#64) pjRPA := by
    simpa [pjRPA, sliceCode] using CodeAt.sub hrp' 0 16 (by decide)
  have hst2 := symRun_reloc pjSymRPA pjIndepRPA hsubA u1 hu1pc
    (by simp only [Result.obligs, pjSymRPA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1_5] <;>
      decide)
  set u2 := pjSymRPA.res.st.toState u1
    (pjSymRPA.res.pc.eval u1 + ((base + 0xffffffffffffec08#64) - 0x1000#64)) with hu2
  have hreg2 : RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] u1 u2 := SymState.regsPreserved pjPresRPA u1 _
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil pjMemRPA u1 _ a).trans (hmem1 a)
  have hTmsg1 : u1.getMem 16776736#64 = W HMSG_T_MSG := (hmem1 _).trans hTmsg
  have hsum0 : u1.getReg .x6 + u1.getReg .x29 = W (Q % 2^64) := by
    rw [hprod0, hu1_29]; exact hm161.1
  have hsum1 : u1.getReg .x7 +
      (if (u1.getReg .x6 + u1.getReg .x29).ult (u1.getReg .x29) then 1 else 0) = W (Q / 2^64) := by
    rw [hprod1,hprod0,hu1_29]; exact hm161.2.1
  rw [hsum0] at hsum1
  have hm := u128_mul_add_merkle (rem := Q) (T := HMSG_T_MSG) (carry := carry)
    (by decide) hcarry64 hfit
  dsimp only at hm
  set lo : Word := BitVec.ofNat 64 (Q % 2 ^ 64) * BitVec.ofNat 64 HMSG_T_MSG + BitVec.ofNat 64 carry
  set cr : Word := if lo.ult (BitVec.ofNat 64 carry) = true then 1 else 0
  set hi : Word := rv64_mulhu (BitVec.ofNat 64 (Q % 2 ^ 64)) (BitVec.ofNat 64 HMSG_T_MSG) +
    BitVec.ofNat 64 (Q / 2 ^ 64) * BitVec.ofNat 64 HMSG_T_MSG + cr
  have hu2_29 : u2.getReg .x29 = lo := by
    simp only [hu2, SymState.toState_getReg, pjSymRPA.res, RegFile.get, E.eval, BinOp.eval,
      hsum1, hsum0, hTmsg1, hu1_11, lo]
  have hu2_30 : u2.getReg .x30 = hi := by
    simp only [hu2, SymState.toState_getReg, pjSymRPA.res, RegFile.get, E.eval, BinOp.eval,
      hsum0, hsum1, hTmsg1, hu1_11, hi, cr, lo]
  have branchPC : u2.pc = (if (hi >>> 56).ult 136#64 then 0x1044#64 else 0x1040#64) +
      ((base + 0xffffffffffffec08#64) - 0x1000#64) := by
    rw [hu2, SymState.toState_pc]
    simp only [pjSymRPA.res, E.eval, BinOp.eval, CmpOp.eval, hsum0, hsum1, hTmsg1, hu1_11,
      show (56#64 : Word).toNat % 64 = 56 from rfl, hi, cr, lo]
  have hu2_5 : u2.getReg .x5 = 4928#64 := by rw [hreg2 .x5 (by decide), hu1_5]
  have hreg12 : RegsPreserved restoreClob s u2 :=
    (hreg1.mono (by decide)).trans (hreg2.mono (by decide)) (fun _ h => h) (fun _ h => h)
  by_cases hlt : Q * HMSG_T_MSG + carry < MERKLE_RADIX
  · rw [choice.trans (if_pos hlt)]
    have hult_true : (hi >>> 56).ult 136#64 = true := hm.2.2.1.mpr hlt
    have hu2pc : u2.pc = base + 0xffffffffffffec4c#64 := by
      rw [branchPC, if_pos hult_true]
      exact bv_reloc_off base 0xffffffffffffec08#64 0x1044#64 0xffffffffffffec4c#64 rfl
    have hsubG : CodeAt image (base + 0xffffffffffffec4c#64) pjRPGood := by
      rw [← pc_add base 0xffffffffffffec08#64 (W (4 * 17)) 0xffffffffffffec4c#64 rfl]
      exact CodeAt.sub hrp' 17 4 (by decide)
    have hst3 := symRun_reloc pjSymRPGood pjIndepRPGood hsubG u2 hu2pc
      (by simp only [Result.obligs, pjSymRPGood.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hu2_5] <;> decide)
    set u3 := pjSymRPGood.res.st.toState u2
      (pjSymRPGood.res.pc.eval u2 + ((base + 0xffffffffffffec4c#64) - 0x1000#64)) with hu3
    have hreg3 : RegsPreserved [] u2 u3 := SymState.regsPreserved pjPresRPGood u2 _
    have hparts := hm.2.2.2 hlt
    refine ⟨u3, Steps.of_eq ((hst1.trans hst2).trans hst3)
      (by simp [pjSymRB.res, pjSymRPA.res, pjSymRPGood.res])
      (by simp [pjSymRB.res, pjSymRPA.res, pjSymRPGood.res]),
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
  · rw [choice.trans (if_neg hlt)]
    have hult_false : ¬ ((hi >>> 56).ult 136#64 = true) := fun h => hlt (hm.2.2.1.mp h)
    have hu2pc : u2.pc = base + 0xffffffffffffec48#64 := by
      rw [branchPC, if_neg hult_false]
      exact bv_reloc_off base 0xffffffffffffec08#64 0x1040#64 0xffffffffffffec48#64 rfl
    have hsubB : CodeAt image (base + 0xffffffffffffec48#64) pjRPBad := by
      rw [← pc_add base 0xffffffffffffec08#64 (W (4 * 16)) 0xffffffffffffec48#64 rfl]
      exact CodeAt.sub hrp' 16 1 (by decide)
    have hst3 := symRun_reloc pjSymRPBad pjIndepRPBad hsubB u2 hu2pc
      (by simp [Result.obligs, pjSymRPBad.res, Oblig.all])
    set u3 := pjSymRPBad.res.st.toState u2
      (pjSymRPBad.res.pc.eval u2 + ((base + 0xffffffffffffec48#64) - 0x1000#64)) with hu3
    have hreg3 : RegsPreserved [] u2 u3 := SymState.regsPreserved pjPresRPBad u2 _
    refine ⟨u3, Steps.of_eq ((hst1.trans hst2).trans hst3)
      (by simp [pjSymRB.res, pjSymRPA.res, pjSymRPBad.res])
      (by simp [pjSymRB.res, pjSymRPA.res, pjSymRPBad.res]),
      by rw [hu3, SymState.toState_pc]; simp only [pjSymRPBad.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      hreg12.trans (hreg3.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => (SymState.memEq_of_nil pjMemRPBad u2 _ a).trans (hmem2 a)⟩



/-- Only the two searched lower layers replace the travelling byte. -/
def travel (ly : Nat) (y x : Node) : Node :=
  if padEnabled ly then restoreLower y x else y

private def lowerHead := CODE_restore_lower.take 3
private def lowerInsert := (CODE_restore_lower.drop 3).take 2
private def lowerJump := CODE_restore_lower.drop 5
shrincs_block lowerH := symRun {} lowerHead 0x1000#64 5
shrincs_block lowerI := symRun {} lowerInsert 0x1000#64 4
shrincs_block lowerJ := symRun {} lowerJump 0x1000#64 3

/-- The pointer survives the detour. The continuing loads at 281c and 2820
    still supply precisely the two high words of the restored node. -/
theorem vf_lower_spec (wire : VerifyWireLaws) {image : Image} {base : Word}
    (code : CodeAt image (base + 0x498#64) CODE_restore_lower)
    (ly : Nat) (hly : ly < 3) (y x : Node)
    (hz : padEnabled ly = true → y.toNat % 256 = 0)
    (s : MachineState) (addr : Word) (hpc : s.pc = base+0x498#64)
    (h5 : s.getReg .x5 = addr) (valid : accessValid addr 8 = true)
    (hy : s.getMem addr = nodeLo0 y)
    (h8 : s.getReg .x8 = W ly) (h20 : s.getReg .x20 = nodeLo0 x) :
    ∃ t, Steps image s (if ly=2 then 4 else 6) (if ly=2 then 4 else 6) t ∧
      t.pc = base + 0x3a8#64 ∧ t.getReg .x6 = nodeLo0 (travel ly y x) ∧
      nodeLo1 (travel ly y x) = nodeLo1 y ∧ nodeHiBit (travel ly y x) = nodeHiBit y ∧
      RegsPreserved [.x6,.x7] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hc : CodeAt image (base+0x498#64) lowerHead := by
    simpa [lowerHead] using CodeAt.sub code 0 3 (by decide)
  have hI : CodeAt image (base+0x4a4#64) lowerInsert := by
    have hp := pc_add base 0x498#64 (W (4 * 3)) 0x4a4#64 rfl
    rw [← hp]
    exact CodeAt.sub code 3 2 (by decide)
  have hJ : CodeAt image (base+0x4ac#64) lowerJump := by
    rw [← pc_add base 0x498#64 (W (4 * 5)) 0x4ac#64 rfl]
    exact CodeAt.sub code 5 1 (by decide)
  have stH := symRun_reloc lowerH (by decide) hc s hpc
    (by simp [Result.obligs, lowerH.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,h5,valid])
  set u := lowerH.res.st.toState s _ with hu
  have regH : RegsPreserved [.x6,.x7] s u := SymState.regsPreserved (show regFilePreserved [.x6,.x7] lowerH.res.st.regs = true from rfl) s _
  have memH : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil (show lowerH.res.st.mem = [] from rfl) s _
  have u6 : u.getReg .x6 = nodeLo0 y := by simp [hu,lowerH.res,RegFile.get,E.eval,BinOp.eval,h5,hy]
  have flag : (!(W ly).ult 2#64) = decide (2 ≤ ly) := by
    have hly64 : ly < 2^64 := lt_trans hly (by decide : 3 < 2^64)
    have layer : (W ly).toNat = ly := bv_ofNat_toNat_of_lt hly64
    have two : (2#64 : Word).toNat = 2 := bv_ofNat_toNat_of_lt (n := 2) (by decide)
    rw [bv_uge_eq (W ly) 2#64, two, layer]
  have mid : ∃ v, Steps image s (if ly=2 then 3 else 5) (if ly=2 then 3 else 5) v ∧
      v.pc = base+0x4ac#64 ∧ v.getReg .x6 = nodeLo0 (travel ly y x) ∧
      nodeLo1 (travel ly y x) = nodeLo1 y ∧ nodeHiBit (travel ly y x) = nodeHiBit y ∧
      RegsPreserved [.x6,.x7] s v ∧ (∀ a, v.getMem a = s.getMem a) := by
    by_cases h2 : ly = 2
    · subst ly
      exact ⟨u, Steps.of_eq stH rfl rfl,
        by simp only [hu,SymState.toState_pc,lowerH.res,E.eval,CmpOp.eval,h8,flag,decide_true,↓reduceIte]
           exact bv_reloc_off base _ _ _ rfl, u6, rfl, rfl, regH, memH⟩
    · have hen : padEnabled ly = true := by
        rcases (show ly = 0 ∨ ly = 1 by omega) with rfl | rfl <;> decide
      have pts := lower_parts wire y x (hz hen)
      have upc : u.pc = base + 0x4a4#64 := by
        simp only [hu,SymState.toState_pc,lowerH.res,E.eval,CmpOp.eval,h8,flag,
          decide_eq_false (by omega : ¬2 ≤ ly),Bool.false_eq_true,↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have stI := symRun_reloc lowerI (by decide) hI u upc (by simp [Result.obligs,lowerI.res,Oblig.all])
      set v := lowerI.res.st.toState u _ with hv
      have regI : RegsPreserved [.x6,.x7] u v := SymState.regsPreserved (show regFilePreserved [.x6,.x7] lowerI.res.st.regs = true from rfl) u _
      simp only [h2,↓reduceIte,travel,hen] 
      exact ⟨v, Steps.of_eq (stH.trans stI) rfl rfl,
        by simp only [hv,SymState.toState_pc,lowerI.res,E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [hv,lowerI.res,RegFile.get,E.eval,BinOp.eval,u6,regH .x20 (by decide),h20,pts.1],
        pts.2.1,pts.2.2,regH.trans regI (fun _ h => h) (fun _ h => h),
        fun a => (SymState.memEq_of_nil (show lowerI.res.st.mem = [] from rfl) u _ a).trans (memH a)⟩
  obtain ⟨v, st, vp, v6, hi, bit, regs, mem⟩ := mid
  have sj := symRun_reloc lowerJ (by decide) hJ v vp (by simp [Result.obligs,lowerJ.res,Oblig.all])
  set t := lowerJ.res.st.toState v _ with ht
  have rj : ∀ a, t.getReg a = v.getReg a :=
    fun a => SymState.regsPreserved (show regFilePreserved [] lowerJ.res.st.regs = true from rfl) v _ a (by simp)
  exact ⟨t, Steps.of_eq (st.trans sj) (by split_ifs <;> rfl) (by split_ifs <;> rfl),
    by simp only [ht,SymState.toState_pc,lowerJ.res,E.eval]; exact bv_reloc_off base _ _ _ rfl,
    (rj _).trans v6,hi,bit,fun a ha => (rj _).trans (regs a ha),
    fun a => (SymState.memEq_of_nil (show lowerJ.res.st.mem = [] from rfl) v _ a).trans (mem a)⟩

end ShrincsGolfCandidate.M167_2832.Machine.SVRestore
