import ShrincsGolfCandidate.F5_2871.Machine.Base

/-! Derived from the accepted leader's `F5_2871/Machine/CommonHelpers.lean` (organizer master `de9b7034946b`;
Apache 2.0). What changed (the dense images, `f5/asm/LAYOUT.md`): `rodataAt_initial_sign` and
`rodataAt_initial_verify` keep their statements; their proofs no longer fold the initial state by `rfl` (false for
the dense data at `IMAGE_DATA_BASE`) and use the patched `Base.rodataAt_initialState_sign` / `_verify`. Nothing
else changed. -/

namespace ShrincsGolfCandidate.F5_2871.Machine.CommonSub

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.OccOwner
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: Shared Arithmetic, BitVec, Frame, `RodataAt`, and `Submission.run` Helpers
    ============================================================================ -/

theorem bv_ult_eq (a b : Word) : a.ult b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

theorem bv_uge_eq (a b : Word) : (!a.ult b) = decide (b.toNat ≤ a.toNat) := by
  rw [bv_ult_eq]; by_cases h : a.toNat < b.toNat
  · simp [h]
  · simp [h]; omega

theorem reg_mem_of_subset {a b : List Reg} (h : a.all (fun r => b.contains r) = true)
    {r : Reg} (hr : r ∈ a) : r ∈ b := by
  have h1 := List.all_eq_true.mp h r hr
  simpa [List.contains_iff_mem] using h1

theorem jal_getReg_x1 (s : MachineState) (v pc : Word) :
    ((s.setReg .x1 v).setPC pc).getReg .x1 = v := by
  rw [MachineState.getReg_setPC]; rfl

theorem jal_getReg_ne (s : MachineState) (v pc : Word) {r : Reg} (hne : r ≠ .x1) :
    ((s.setReg .x1 v).setPC pc).getReg r = s.getReg r := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 r v hne.symm]

theorem jal_getMem (s : MachineState) (v pc a : Word) :
    ((s.setReg .x1 v).setPC pc).getMem a = s.getMem a := by
  rw [MachineState.getMem_setPC]; rfl

theorem jal_getByte (s : MachineState) (v pc a : Word) :
    ((s.setReg .x1 v).setPC pc).getByte a = s.getByte a := rfl

theorem bv_shl_ofNat_toNat (n k : Nat) (_hk : k < 64) (hbound : n * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< k).toNat = n * 2 ^ k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hn : n < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right n (by omega)) hbound
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hbound]

theorem bv_shr_ofNat_toNat (n k : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> k).toNat = n / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]

theorem bv_and_mask_toNat (x : Word) (k : Nat) (hk : k < 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hlt : 2 ^ k - 1 < 2 ^ 64 := by
    have : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk; omega
  have h1 : x &&& BitVec.ofNat 64 (2 ^ k - 1) = (x.extractLsb' 0 k).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      Nat.testBit_two_pow_sub_one, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', Nat.zero_add]
    by_cases hik : i < k <;> simp [hik]
  rw [h1, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by positivity)) (Nat.pow_lt_pow_right (by decide) hk))]

theorem bv_ofNat_zext8 (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem rv64_divu_toNat (a b : Word) (hb : b.toNat ≠ 0) :
    (rv64_divu a b).toNat = a.toNat / b.toNat := by
  unfold rv64_divu
  have hne : (b == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; exact hb (by rw [h]; rfl)
  rw [hne]; simp [BitVec.toNat_udiv]

theorem rv64_remu_toNat (a b : Word) (hb : b.toNat ≠ 0) :
    (rv64_remu a b).toNat = a.toNat % b.toNat := by
  unfold rv64_remu
  have hne : (b == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; exact hb (by rw [h]; rfl)
  rw [hne]; simp [BitVec.toNat_umod]

theorem rv64_divu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_divu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt hb]; omega),
    bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb,
    bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem rv64_remu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a % b) := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_remu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt hb]; omega),
    bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hb0) hb)]

theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

/-! ### Polymorphic `Submission.run` Bridge Lemmas (Never Unfold `Riscv.execute` at `CYCLE_LIMIT`) -/

theorem eval_run_output (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).output =
      let e := evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))
      if e.exit = .success then some (readOutput sub.sizes sub.layout prog e.state) else none := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem eval_run_compressions (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).compressions := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem eval_run_cycles (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).cycles := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem hashCalls_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    Spec.hashCalls h (sub.run prog inp) =
      Spec.hashCalls h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp)) := by
  unfold Submission.run; rw [hashCalls_bind]; simp only [hashCalls_pure, Nat.add_zero]

theorem allQueriesBounded_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog)
    (hb : AllQueriesBounded (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))) :
    AllQueriesBounded (sub.run prog inp) := by
  unfold Submission.run; exact allQueriesBounded_bind hb fun _ => trivial

/-! ### `RodataAt` Initial State Loading & `BGS_CONSTS` -/

theorem rodataAt_of_memEq {s t : MachineState} (hro : RodataAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : RodataAt t :=
  hro.of_getMem_eq fun a _ => hm a

theorem rodataAt_of_writeBytesAsWords_below {s : MachineState} (hro : RodataAt s)
    (base : Word) (bs : List Byte) (_hal : base.toNat % 8 = 0)
    (hbelow : base.toNat + bs.length + 8 ≤ RODATA_LO) :
    RodataAt (s.writeBytesAsWords base bs) :=
  hro.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => by
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [RODATA_LO] at hbelow; omega),
      Nat.mod_eq_of_lt (by simp [RODATA_LO] at hbelow; omega)] at this
    omega

/-- The leader's statement; on the dense images the loader writes `denseData` at `IMAGE_DATA_BASE`, so the proof
is the patched Base's (`Base.rodataAt_initialState_sign`), not the leader's `rfl` fold. -/
theorem rodataAt_initial_sign (sk : SecretKey) (msg : Message) :
    RodataAt (initialState submission .sign (sk, msg)) :=
  rodataAt_initialState_sign sk msg

/-- The leader's statement, through `Base.rodataAt_initialState_verify` (see `rodataAt_initial_sign`). -/
theorem rodataAt_initial_verify (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    RodataAt (initialState submission .verify (msg, pk, raw)) :=
  rodataAt_initialState_verify msg pk raw

/-! ### `RodataAt.bgsConsts` Helper (`BGS_LIM2`, `BGS_M2`, `BGS_LIM3`, `BGS_M3` at `DATA_BASE + 512`) -/

theorem rodataAt_bgsConsts {s : MachineState} (h : RodataAt s) :
    s.getMem (DATA_BASE + 512#64) = BitVec.ofNat 64 BGS_LIM2 ∧
    s.getMem (DATA_BASE + 520#64) = BitVec.ofNat 64 BGS_M2 ∧
    s.getMem (DATA_BASE + 528#64) = BitVec.ofNat 64 BGS_LIM3 ∧
    s.getMem (DATA_BASE + 536#64) = BitVec.ofNat 64 BGS_M3 :=
  h.bgsConsts


end ShrincsGolfCandidate.F5_2871.Machine.CommonSub
