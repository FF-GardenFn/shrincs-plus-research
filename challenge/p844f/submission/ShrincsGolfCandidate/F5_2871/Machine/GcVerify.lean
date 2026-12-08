import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers

/-!
# gc-F5 Verify Stub (`GcVerify.lean`)

Machine semantics of the gc-F5 gate-carry hook appended after the F5_2871 verify image:
- `gcHook_spec` (`VF_CODE_gc_hook`, 11 insns at `0x22c0`, entered by `jal ra` from verify word 28 right
  after the `H_MSG` query): the digest word `w0` at `0x1060` becomes `(w0 <<< 16) >>> 16` (answer bits
  `48..63` cleared), Merkle slot 40 `lo64` at `0x3600` becomes `lo64 ||| (w0 >>> 48)`, then `jal zero`
  to `check_hmsg` (`0x12d0`), which returns through the caller's `ra` to word 29. Clobbers
  `x5 x6 x7 x28` only (a subset of `check_hmsg`'s clobbers).
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.GcVerify

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub

set_option maxRecDepth 8000

private def gcBlkHook : List (BitVec 32) := VF_CODE_gc_hook

shrincs_block gcSymHook := symRun {} gcBlkHook 0x1000#64 14

private theorem gcIndepHook : allPcIndep gcBlkHook = true := by decide

private theorem gcHookCode : CodeAt verifyImage 0x22c0#64 gcBlkHook := codeAt_VF_gc_hook

/-- `(w <<< 16) >>> 16` keeps exactly the low 48 bits. -/
theorem gc_clear_top16 (w : Word) : (w <<< 16) >>> 16 = w &&& BitVec.ofNat 64 (2 ^ 48 - 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  by_cases h48 : i < 48
  · have h1 : 16 + i < 64 := by omega
    simp only [h1, decide_true, Bool.true_and, show ¬ (16 + i < 16) by omega, decide_false,
      Bool.not_false, h48, Bool.and_true, show 16 + i - 16 = i by omega]
  · have h1 : ¬ (16 + i < 64) := by omega
    simp [h1, h48]

/-- The gate-carry hook: `w0` bits `48..63` cleared in the digest buffer, `w0 >>> 48` OR-ed into Merkle
slot 40 `lo64` (`0x3600`), then a jump to `check_hmsg` (`0x12d0`) with the caller's `ra` intact. -/
theorem gcHook_spec (s : MachineState) (hpc : s.pc = 0x22c0#64) :
    ∃ t, Steps verifyImage s 11 11 t ∧
      t.pc = 0x12d0#64 ∧
      t.getMem 0x1060#64 = s.getMem 0x1060#64 &&& BitVec.ofNat 64 (2 ^ 48 - 1) ∧
      t.getMem 0x3600#64 = s.getMem 0x3600#64 ||| (s.getMem 0x1060#64 >>> 48) ∧
      MemEqOutside [(0x1060, 0x1068), (0x3600, 0x3608)] s t ∧
      RegsPreserved [.x5, .x6, .x7, .x28] s t := by
  have hst := symRun_reloc gcSymHook gcIndepHook gcHookCode s hpc
    (by simp [Result.obligs, gcSymHook.res, Oblig.all])
  set t := gcSymHook.res.st.toState s (gcSymHook.res.pc.eval s + (0x22c0#64 - 0x1000#64)) with ht
  refine ⟨t, Steps.of_eq hst (by simp [gcSymHook.res]) (by simp [gcSymHook.res]), ?_, ?_, ?_, ?_,
    SymState.regsPreserved (by decide) s _⟩
  · rw [ht, SymState.toState_pc]; simp only [gcSymHook.res, E.eval]; decide
  · rw [ht, SymState.toState_getMem, ← gc_clear_top16]
    simp [gcSymHook.res, memEval, Addr.eval, E.eval, BinOp.eval]
  · rw [ht, SymState.toState_getMem]
    simp [gcSymHook.res, memEval, Addr.eval, E.eval, BinOp.eval]
  · rw [ht]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1060, 0x1068) (by simp)
    have h1 := ha (0x3600, 0x3608) (by simp)
    simp only [gcSymHook.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq
       have := congrArg BitVec.toNat heq; simp at h0 h1 this; omega)

end ShrincsGolfCandidate.F5_2871.Machine.GcVerify
