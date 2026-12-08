import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers

/-!
# F5_2871 Signature Wire Codec Helpers and Leaf Subroutines (`SigCodecHelpers.lean`)

Proves the 6 pure-`Steps` leaf subroutines used by `unpack_sig` (verify) and `pack_sig` (sign):
1. `divmodU32_spec` (`VF_CODE_divmod_u32`, 15 insns, 167 steps, 287 cycles)
2. `muladdU32_spec` (`SG_CODE_muladd_u32`, 15 insns, 186 steps, 246 cycles)
3. `bitGet_spec` (`VF_CODE_bit_get`, 21 insns, 21 steps/cycles)
4. `bitPut_spec` (`SG_CODE_bit_put`, 22 insns, 22 steps/cycles)
5. `loadLeBytes_spec` (`VF_CODE_load_le_bytes`, 12 insns, `5 + 7*n` steps/cycles)
6. `storeLeBytes_spec` (`SG_CODE_store_le_bytes`, 7 insns, `2 + 5*n` steps/cycles, byte-level frame)

Plus shared memory invariants (`TailLimbsHold`, `MidBufHolds`, `CarryCleared`, `CtrInBounds`,
`SigInMem.of_memEqOutside`).
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: Memory Predicates & Shared BitVec/Nat Bridges
    ============================================================================ -/

/-- Canonical carry-cleared condition for all 4 HT layers' `auth[l][0]`. -/
def CarryCleared (sig : Sig) : Prop :=
  ∀ l : Fin 4, carryTarget l ((sig.ht l).auth ⟨0, by fin_cases l <;> decide⟩) = 0

/-- Canonical L2 counter bound (`ctr2 < 2^23`). -/
def CtrInBounds (sig : Sig) : Prop :=
  (sig.ht ⟨2, by decide⟩).ctr.toNat < 2 ^ 23

/-- `ADDR_TAIL[0..35]` holds the 36 base-`2^32` limbs of `N < 2^1152`. -/
def TailLimbsHold (s : MachineState) (N : Nat) : Prop :=
  ∀ i : Fin 36,
    s.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 ((N / 2 ^ (32 * i.val)) % 2 ^ 32)

/-- `ADDR_MIDBUF[0..127]` holds the 128 bytes of `M : BitVec 1024`. -/
def MidBufHolds (s : MachineState) (M : BitVec 1024) : Prop :=
  ∀ i : Nat, i < 128 →
    s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) = M.extractLsb' (8 * i) 8

theorem SigInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {sig : Sig} (hs : SigInMem s sig) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges,
      (rng.2 ≤ ADDR_SALT.toNat ∨ ADDR_CTRS.toNat + 32 ≤ rng.1) ∧
      (rng.2 ≤ ADDR_NARR.toNat ∨ ADDR_NARR.toNat + 32 * N_NODES ≤ rng.1)) :
    SigInMem t sig := by
  have hlo : ∀ a : Word, ADDR_SALT.toNat ≤ a.toNat → a.toNat < ADDR_CTRS.toNat + 32 →
      t.getMem a = s.getMem a := fun a h1 h2 =>
    hm a (fun rng hrng => by rcases (hdisj rng hrng).1 with h | h <;> omega)
  have hhi : ∀ a : Word, ADDR_NARR.toNat ≤ a.toNat → a.toNat < ADDR_NARR.toNat + 32 * N_NODES →
      t.getMem a = s.getMem a := fun a h1 h2 =>
    hm a (fun rng hrng => by rcases (hdisj rng hrng).2 with h | h <;> omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := i.isLt; unfold N_CHAIN at hi
    refine ⟨?_, ?_, ?_⟩
    · rw [hhi _ (by simp [ADDR_NARR, BitVec.toNat_add]; omega) (by simp [ADDR_NARR, N_NODES, BitVec.toNat_add]; omega)]; exact (hs.1 i).1
    · rw [hhi _ (by simp [ADDR_NARR, BitVec.toNat_add]; omega) (by simp [ADDR_NARR, N_NODES, BitVec.toNat_add]; omega)]; exact (hs.1 i).2.1
    · rw [hhi _ (by simp [ADDR_NARR, BitVec.toNat_add]; omega) (by simp [ADDR_NARR, N_NODES, BitVec.toNat_add]; omega)]; exact (hs.1 i).2.2
  · intro j
    have hj := j.isLt; unfold N_MERKLE at hj
    refine ⟨?_, ?_, ?_⟩
    · rw [hhi _ (by simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega) (by simp [ADDR_NARR, N_CHAIN, N_NODES, BitVec.toNat_add]; omega)]; exact (hs.2.1 j).1
    · rw [hhi _ (by simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega) (by simp [ADDR_NARR, N_CHAIN, N_NODES, BitVec.toNat_add]; omega)]; exact (hs.2.1 j).2.1
    · rw [hhi _ (by simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega) (by simp [ADDR_NARR, N_CHAIN, N_NODES, BitVec.toNat_add]; omega)]; exact (hs.2.1 j).2.2
  · rw [hlo _ (by decide) (by decide)]; exact hs.2.2.1
  · rw [hlo _ (by decide) (by decide)]; exact hs.2.2.2.1
  · rw [hlo _ (by decide) (by decide)]; exact hs.2.2.2.2.1
  · intro l
    have hl := l.isLt
    rw [hlo _ (by simp [ADDR_SALT, ADDR_CTRS, BitVec.toNat_add]; omega)
      (by simp [ADDR_CTRS, BitVec.toNat_add]; omega)]
    exact hs.2.2.2.2.2 l

theorem bv_or_shift_eq_add_bv (a b : Word) (k : Nat) (ha : a.toNat < 2 ^ k) (hk : k ≤ 64)
    (hb : b.toNat * 2 ^ k < 2 ^ 64) :
    (a ||| (b <<< k)) = BitVec.ofNat 64 (a.toNat + b.toNat * 2 ^ k) := by
  have ha_eq : a = BitVec.ofNat 64 a.toNat := BitVec.eq_of_toNat_eq (by simp)
  have hb_eq : b = BitVec.ofNat 64 b.toNat := BitVec.eq_of_toNat_eq (by simp)
  conv_lhs => rw [ha_eq, hb_eq]
  exact bv_or_shift_eq_add ha hk (by omega)

theorem getMem_eq_of_getByte_range {s t : MachineState} {a : Word}
    (h : ∀ b : Nat, b < 8 → t.getByte (alignToDword a + BitVec.ofNat 64 b) =
      s.getByte (alignToDword a + BitVec.ofNat 64 b))
    (hal : a.toNat % 8 = 0) (ha : a.toNat + 8 < 2 ^ 64) :
    t.getMem a = s.getMem a := by
  have halign : alignToDword a = a := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  set b := bit / 8
  set r := bit % 8
  have hb : b < 8 := by omega
  have hr : r < 8 := by omega
  have h1 := congrArg (fun x : BitVec 8 => x.getLsbD r) (h b hb)
  rw [halign] at h1
  have hgt := getByte_aligned_eq t a hal 0 b hb (by omega)
  have hgs := getByte_aligned_eq s a hal 0 b hb (by omega)
  have ha0 : a + BitVec.ofNat 64 (8 * 0) = a := by simp
  have hab : BitVec.ofNat 64 (a.toNat + (8 * 0 + b)) = a + BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ha0, hab] at hgt hgs
  rw [hgt, hgs, extractByte_getLsbD, extractByte_getLsbD] at h1
  have hmul : b * 8 + r = bit := by omega
  simpa [hr, hmul] using h1

/-! ============================================================================
    SECTION 2: `divmod_u32` (`VF_CODE_divmod_u32`, 15 insns)
    ============================================================================ -/

private def dmBlkSetup : List (BitVec 32) := VF_CODE_divmod_u32.take 5
private def dmBlkLoop : List (BitVec 32) := (VF_CODE_divmod_u32.drop 5).take 8
private def dmBlkEp : List (BitVec 32) := (VF_CODE_divmod_u32.drop 13).take 1

shrincs_block dmSymSetup := symRun {} dmBlkSetup 0x1000#64 8
shrincs_block dmSymLoop := symRun {} dmBlkLoop 0x1000#64 12
shrincs_block dmSymEp := symRun {} dmBlkEp 0x1000#64 4

private theorem dmIndepSetup : allPcIndep dmBlkSetup = true := by decide
private theorem dmIndepLoop : allPcIndep dmBlkLoop = true := by decide
private theorem dmIndepEp : allPcIndep dmBlkEp = true := by decide
private theorem dmMemNilSetup : dmSymSetup.res.st.mem = [] := rfl
private theorem dmMemNilEp : dmSymEp.res.st.mem = [] := rfl

private theorem divmod_step_math (N D i : Nat) (hD : 0 < D) :
    let qhi := N / 2 ^ (32 * (i + 1))
    let rem := qhi % D
    let limb := (N / 2 ^ (32 * i)) % 2 ^ 32
    let val := rem * 2 ^ 32 + limb
    val / D = ((N / D) / 2 ^ (32 * i)) % 2 ^ 32 ∧
    val % D = (N / 2 ^ (32 * i)) % D := by
  intro qhi rem limb val
  have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by rw [Nat.mul_succ, pow_add]
  have hqhi : qhi = (N / 2 ^ (32 * i)) / 2 ^ 32 := by
    dsimp only [qhi]; rw [hpow, Nat.div_div_eq_div_mul]
  have hdecomp : N / 2 ^ (32 * i) = qhi * 2 ^ 32 + limb := by
    dsimp only [limb]; rw [hqhi, mul_comm _ (2 ^ 32), Nat.div_add_mod]
  have hqhi_d : qhi = (qhi / D) * D + rem := by
    dsimp only [rem]; rw [mul_comm _ D, Nat.div_add_mod]
  have hval_eq : N / 2 ^ (32 * i) = D * (qhi / D * 2 ^ 32) + val := by
    dsimp only [val]; conv_lhs => rw [hdecomp, hqhi_d]
    ring
  have hval_lt : val < 2 ^ 32 * D := by
    have hrem : rem + 1 ≤ D := Nat.mod_lt _ hD
    have hlimb : limb < 2 ^ 32 := Nat.mod_lt _ (by decide)
    dsimp only [val]
    have h1 : rem * 2 ^ 32 + 2 ^ 32 = (rem + 1) * 2 ^ 32 := by ring
    have h2 : (rem + 1) * 2 ^ 32 ≤ D * 2 ^ 32 := Nat.mul_le_mul_right _ hrem
    rw [mul_comm D (2 ^ 32)] at h2; omega
  have hdiv_lt : val / D < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hval_lt)
  constructor
  · have h1 : (N / D) / 2 ^ (32 * i) = (N / 2 ^ (32 * i)) / D := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    rw [h1, hval_eq, Nat.mul_add_div hD, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdiv_lt]
  · rw [hval_eq, Nat.mul_add_mod_self_left]

private theorem divmod_loop {image : Image} {base : Word}
    (hcode : CodeAt image base VF_CODE_divmod_u32) (N D : Nat) (hN : N < 2 ^ 1152)
    (hD0 : 0 < D) (hD : D < 2 ^ 32) :
    ∀ (cnt : Nat) (hcnt : 0 < cnt) (hle : cnt ≤ 36) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 5) →
      s.getReg .x10 = BitVec.ofNat 64 D →
      s.getReg .x5 = ADDR_TAIL + BitVec.ofNat 64 (8 * (cnt - 1)) →
      s.getReg .x6 = ADDR_TAIL →
      s.getReg .x7 = BitVec.ofNat 64 ((N / 2 ^ (32 * cnt)) % D) →
      (∀ k : Fin 36, k.val < cnt →
        s.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k.val)) =
          BitVec.ofNat 64 ((N / 2 ^ (32 * k.val)) % 2 ^ 32)) →
      ∃ t,
        Steps image s (8 * cnt) (14 * cnt) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 13) ∧
        t.getReg .x7 = BitVec.ofNat 64 (N % D) ∧
        (∀ k : Fin 36, k.val < cnt →
          t.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k.val)) =
            BitVec.ofNat 64 (((N / D) / 2 ^ (32 * k.val)) % 2 ^ 32)) ∧
        RegsPreserved [.x5, .x7, .x28, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 8 * cnt)] s t := by
  intro cnt
  induction cnt with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ hle s hpc h10 h5 h6 h7 hmem
    have hsubL : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) dmBlkLoop := by
      simpa [dmBlkLoop] using CodeAt.sub hcode 5 8 (by decide)
    have hoblL : dmSymLoop.res.obligs s := by
      simp only [Result.obligs, dmSymLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5,
        BitVec.add_zero, and_true, true_and]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstL := symRun_reloc dmSymLoop dmIndepLoop hsubL s hpc hoblL
    set s1 := dmSymLoop.res.st.toState s (dmSymLoop.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs1
    have hregL : RegsPreserved [.x5, .x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved (by decide) s _
    have hmemL : MemEqOutside [(ADDR_TAIL.toNat + 8 * m, ADDR_TAIL.toNat + 8 * (m + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_TAIL.toNat + 8 * m, ADDR_TAIL.toNat + 8 * (m + 1)) (by simp)
      simp only [dmSymLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; simp only [Addr.eval, E.eval, h5, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq
      simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hm_limb : s.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * m)) =
        BitVec.ofNat 64 ((N / 2 ^ (32 * m)) % 2 ^ 32) := by
      simpa using hmem ⟨m, by omega⟩ (by dsimp; omega)
    set rem := (N / 2 ^ (32 * (m + 1))) % D
    set limb := (N / 2 ^ (32 * m)) % 2 ^ 32
    set val := rem * 2 ^ 32 + limb
    have hrem_lt : rem < D := Nat.mod_lt _ hD0
    have hlimb_lt : limb < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hval_lt : val < 2 ^ 64 := by
      have h1 : rem * 2 ^ 32 + limb < D * 2 ^ 32 := by
        have : (rem + 1) * 2 ^ 32 ≤ D * 2 ^ 32 := Nat.mul_le_mul_right _ hrem_lt
        have : rem * 2 ^ 32 + 2 ^ 32 = (rem + 1) * 2 ^ 32 := by ring
        omega
      have h2 : D * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hD (by decide)
      exact lt_trans h1 (lt_of_lt_of_le h2 (by decide))
    have hval_bv : ((BitVec.ofNat 64 rem <<< ((32#64 : Word).toNat % 64)) ||| BitVec.ofNat 64 limb) =
        BitVec.ofNat 64 val := by
      rw [show (32#64 : Word).toNat % 64 = 32 from rfl, BitVec.or_comm]
      have h1 := bv_or_shift_eq_add (a := limb) (b := rem) (k := 32) hlimb_lt (by decide)
        (lt_of_le_of_lt (Nat.le_add_right _ _) hval_lt)
      simpa [val, Nat.add_comm] using h1
    obtain ⟨hdiv_eq, hmod_eq⟩ := divmod_step_math N D m hD0
    have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 ((N / 2 ^ (32 * m)) % D) := by
      rw [hs1, SymState.toState_getReg]; simp only [dmSymLoop.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        h5, h7, h10, BitVec.add_zero, show m + 1 - 1 = m by omega, hm_limb, hval_bv]
      rw [rv64_remu_ofNat val D hval_lt hD0 (by omega)]; exact congrArg (BitVec.ofNat 64) hmod_eq
    have hs1_m : s1.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * m)) =
        BitVec.ofNat 64 (((N / D) / 2 ^ (32 * m)) % 2 ^ 32) := by
      rw [hs1, SymState.toState_getMem]; simp only [dmSymLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h5, h7, h10, BitVec.add_zero, show m + 1 - 1 = m by omega, ↓reduceIte, hm_limb, hval_bv]
      rw [rv64_divu_ofNat val D hval_lt hD0 (by omega)]; exact congrArg (BitVec.ofNat 64) hdiv_eq
    have hnext_ptr : (ADDR_TAIL + BitVec.ofNat 64 (8 * m) + 0xfffffffffffffff8#64).toNat =
        ADDR_TAIL.toNat + 8 * m - 8 := by
      have hsub : ADDR_TAIL + BitVec.ofNat 64 (8 * m) + 0xfffffffffffffff8#64 =
          ADDR_TAIL + BitVec.ofNat 64 (8 * m) - 8#64 := by
        rw [show (0xfffffffffffffff8#64 : Word) = -8#64 from rfl, BitVec.sub_eq_add_neg]
      rw [hsub]
      have h1 : ADDR_TAIL + BitVec.ofNat 64 (8 * m) = BitVec.ofNat 64 (ADDR_TAIL.toNat + 8 * m) := by
        apply BitVec.eq_of_toNat_eq; simp [ADDR_TAIL, BitVec.toNat_add]
      rw [h1, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
        bv_ofNat_sub (by simp [ADDR_TAIL]; omega) (by simp [ADDR_TAIL]; omega),
        bv_ofNat_toNat_of_lt (by simp [ADDR_TAIL]; omega)]
    have hcmp : (!((ADDR_TAIL + BitVec.ofNat 64 (8 * m) + 0xfffffffffffffff8#64).ult ADDR_TAIL)) =
        decide (0 < m) := by
      rw [bv_uge_eq, hnext_ptr]; by_cases hm0 : 0 < m
      · simp [hm0]; omega
      · simp [hm0]; omega
    cases m with
    | zero =>
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
        rw [hs1, SymState.toState_pc]; simp only [dmSymLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, show 0 + 1 - 1 = 0 by omega, hcmp, show ¬ (0 < 0) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨s1, Steps.of_eq hstL (by simp [dmSymLoop.res]) (by simp [dmSymLoop.res]), hs1_pc,
        by simpa using hs1_7, ?_, hregL, ?_⟩
      · intro k hk; have hk0 : k.val = 0 := by omega
        simpa [hk0] using hs1_m
      · simpa using hmemL
    | succ m' =>
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
        rw [hs1, SymState.toState_pc]; simp only [dmSymLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, show m' + 1 + 1 - 1 = m' + 1 by omega, hcmp, show 0 < m' + 1 by omega, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hs1_5 : s1.getReg .x5 = ADDR_TAIL + BitVec.ofNat 64 (8 * m') := by
        rw [hs1, SymState.toState_getReg]; simp only [dmSymLoop.res, RegFile.get, E.eval, BinOp.eval,
          h5, show m' + 1 + 1 - 1 = m' + 1 by omega]
        apply BitVec.eq_of_toNat_eq; rw [hnext_ptr]; simp [ADDR_TAIL, BitVec.toNat_add]; omega
      obtain ⟨t, hstT, htpc, ht7, htmem, hregT, hmemT⟩ :=
        ih (by omega) (by omega) s1 hs1_pc (by rw [hregL .x10 (by decide), h10]) hs1_5
          (by rw [hregL .x6 (by decide), h6]) hs1_7
          (fun k hk => by
            rw [hmemL _ (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
            exact hmem k (by omega))
      refine ⟨t, Steps.of_eq (hstL.trans hstT) (by simp [dmSymLoop.res]; omega) (by simp [dmSymLoop.res]; omega),
        htpc, ht7, ?_, hregL.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        by_cases hlt : k.val < m' + 1
        · exact htmem k hlt
        · have hkeq : k.val = m' + 1 := by omega
          rw [hmemT _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; right
            simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
          simpa [hkeq] using hs1_m
      · refine (hmemL.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 8 * (m' + 1 + 1)) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 8 * (m' + 1 + 1)) (by simp); omega

def divmodClob : List Reg := [.x5, .x6, .x7, .x10, .x28, .x29, .x30]

/-- Full specification of `divmod_u32` (`VF_CODE_divmod_u32`, 15 insns, 295 steps, 511 cycles). -/
theorem divmodU32_spec {image : Image} {base : Word}
    (hcode : CodeAt image base VF_CODE_divmod_u32) (s : MachineState) (hpc : s.pc = base)
    (N D : Nat) (hN : N < 2 ^ 1152) (hD0 : 0 < D) (hD : D < 2 ^ 32)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 D) (htail : TailLimbsHold s N) :
    ∃ t,
      Steps image s 295 511 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (N % D) ∧
      TailLimbsHold t (N / D) ∧
      RegsPreserved divmodClob s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)] s t := by
  have hsubS : CodeAt image base dmBlkSetup := by simpa [dmBlkSetup] using CodeAt.sub hcode 0 5 (by decide)
  have hstS := symRun_reloc dmSymSetup dmIndepSetup hsubS s hpc (by simp [Result.obligs, dmSymSetup.res, Oblig.all])
  set s1 := dmSymSetup.res.st.toState s (dmSymSetup.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
    rw [hs1, SymState.toState_pc]; simp only [dmSymSetup.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregS : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved (by decide) s _
  have hmemS : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dmMemNilSetup s _
  have hdiv0 : N / 2 ^ (32 * 36) = 0 := Nat.div_eq_of_lt hN
  obtain ⟨s2, hstL, hs2_pc, hs2_7, hs2_tail, hregL, hmemL⟩ :=
    divmod_loop hcode N D hN hD0 hD 36 (by decide) le_rfl s1 hs1_pc
      (by rw [hregS .x10 (by decide), h10])
      (by rw [hs1, SymState.toState_getReg]; simp [dmSymSetup.res, RegFile.get, E.eval, ADDR_TAIL])
      (by rw [hs1, SymState.toState_getReg]; simp [dmSymSetup.res, RegFile.get, E.eval, ADDR_TAIL])
      (by rw [hdiv0]; rw [hs1, SymState.toState_getReg]; simp [dmSymSetup.res, RegFile.get, E.eval])
      (fun k _ => by rw [hmemS]; exact htail k)
  have hsubE : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) dmBlkEp := by
    simpa [dmBlkEp] using CodeAt.sub hcode 13 1 (by decide)
  have hstE := symRun_reloc dmSymEp dmIndepEp hsubE s2 hs2_pc (by simp [Result.obligs, dmSymEp.res, Oblig.all])
  set s3 := dmSymEp.res.st.toState s2 (dmSymEp.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 14) := by
    rw [hs3, SymState.toState_pc]; simp only [dmSymEp.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregE : RegsPreserved [.x10] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmemE : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil dmMemNilEp s2 _
  have hret := Steps.of_ret hcode 14 rfl s3 hs3_pc
  refine ⟨s3.setPC (s3.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (((hstS.trans hstL).trans hstE).trans hret)
      (by simp [dmSymSetup.res, dmSymEp.res]) (by simp [dmSymSetup.res, dmSymEp.res]),
    ?_, ?_, ?_, ?_, ?_⟩
  · change s3.getReg .x1 &&& ~~~1#64 = _
    rw [hregE .x1 (by decide), hregL .x1 (by decide), hregS .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hs3, SymState.toState_getReg]
    simp only [dmSymEp.res, RegFile.get, E.eval, BinOp.eval, hs2_7, BitVec.add_zero]
  · intro k; rw [MachineState.getMem_setPC, hmemE]; exact hs2_tail k k.isLt
  · intro r hr
    rw [MachineState.getReg_setPC,
      hregE r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregL r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregS r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha; rw [MachineState.getMem_setPC, hmemE, hmemL a ha, hmemS]

/-! ============================================================================
    SECTION 3: `muladd_u32` (`SG_CODE_muladd_u32`, 15 insns)
    ============================================================================ -/

private def maBlkSetup : List (BitVec 32) := SG_CODE_muladd_u32.take 5
private def maBlkLoop : List (BitVec 32) := (SG_CODE_muladd_u32.drop 5).take 9

shrincs_block maSymSetup := symRun {} maBlkSetup 0x1000#64 8
shrincs_block maSymLoop := symRun {} maBlkLoop 0x1000#64 12

private theorem maIndepSetup : allPcIndep maBlkSetup = true := by decide
private theorem maIndepLoop : allPcIndep maBlkLoop = true := by decide
private theorem maMemNilSetup : maSymSetup.res.st.mem = [] := rfl

private theorem muladd_step_math (N D addend i : Nat) :
    let B := 2 ^ (32 * i)
    let limb := (N / B) % 2 ^ 32
    let carry := ((N % B) * D + addend) / B
    let t := limb * D + carry
    t % 2 ^ 32 = ((N * D + addend) / B) % 2 ^ 32 ∧
    t / 2 ^ 32 = ((N % (2 ^ (32 * (i + 1)))) * D + addend) / 2 ^ (32 * (i + 1)) := by
  intro B limb carry t
  have hB : 0 < B := by positivity
  have hpow : 2 ^ (32 * (i + 1)) = B * 2 ^ 32 := by dsimp only [B]; rw [Nat.mul_succ, pow_add]
  have hNsplit : N = (N / B) * B + N % B := by rw [mul_comm _ B, Nat.div_add_mod]
  have hdivB : (N * D + addend) / B = (N / B) * D + carry := by
    have h1 : N * D + addend = B * ((N / B) * D) + ((N % B) * D + addend) := by
      conv_lhs => rw [hNsplit]
      ring
    rw [h1, Nat.mul_add_div hB]
  have hlimb_decomp : N / B = (N / B / 2 ^ 32) * 2 ^ 32 + limb := by
    dsimp only [limb]; rw [mul_comm _ (2 ^ 32), Nat.div_add_mod]
  constructor
  · rw [hdivB]
    have h2 : (N / B) * D + carry = ((N / B / 2 ^ 32) * D) * 2 ^ 32 + t := by
      dsimp only [t]; conv_lhs => rw [hlimb_decomp]
      ring
    rw [h2, Nat.mul_add_mod_self_right]
  · have hmod_eq : N % (B * 2 ^ 32) = limb * B + N % B := by
      have h1 : N = (N / B / 2 ^ 32) * (B * 2 ^ 32) + (limb * B + N % B) := by
        conv_lhs => rw [hNsplit, hlimb_decomp]
        ring
      have hlt : limb * B + N % B < B * 2 ^ 32 := by
        have hli : limb + 1 ≤ 2 ^ 32 := Nat.mod_lt _ (by decide)
        have hmb : N % B < B := Nat.mod_lt _ hB
        have h2 : (limb + 1) * B ≤ 2 ^ 32 * B := Nat.mul_le_mul_right _ hli
        have h3 : limb * B + B = (limb + 1) * B := by ring
        rw [mul_comm (2 ^ 32) B] at h2; omega
      conv_lhs => rw [h1]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hpow, hmod_eq, ← Nat.div_div_eq_div_mul]
    have hnum : (limb * B + N % B) * D + addend = B * (limb * D) + ((N % B) * D + addend) := by ring
    rw [hnum, Nat.mul_add_div hB]

private theorem muladd_loop {image : Image} {base : Word}
    (hcode : CodeAt image base SG_CODE_muladd_u32) (N D addend : Nat)
    (hD0 : 0 < D) (hD : D < 2 ^ 32) (hadd : addend < D) :
    ∀ (rem i : Nat) (hi : i + rem = 36) (hpos : 0 < rem) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 5) →
      s.getReg .x10 = BitVec.ofNat 64 D →
      s.getReg .x5 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_TAIL + 288#64 →
      s.getReg .x7 = BitVec.ofNat 64 (((N % 2 ^ (32 * i)) * D + addend) / 2 ^ (32 * i)) →
      (∀ k : Fin 36, i ≤ k.val →
        s.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k.val)) =
          BitVec.ofNat 64 ((N / 2 ^ (32 * k.val)) % 2 ^ 32)) →
      ∃ t,
        Steps image s (9 * rem) (12 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 14) ∧
        (∀ k : Fin 36, i ≤ k.val →
          t.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k.val)) =
            BitVec.ofNat 64 (((N * D + addend) / 2 ^ (32 * k.val)) % 2 ^ 32)) ∧
        RegsPreserved [.x5, .x7, .x28, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 288)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h10 h5 h6 h7 hmem
    have hi_lt : i < 36 := by omega
    have hsubL : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) maBlkLoop := by
      simpa [maBlkLoop] using CodeAt.sub hcode 5 9 (by decide)
    have hoblL : maSymLoop.res.obligs s := by
      simp only [Result.obligs, maSymLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5,
        BitVec.add_zero, and_true, true_and]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstL := symRun_reloc maSymLoop maIndepLoop hsubL s hpc hoblL
    set s1 := maSymLoop.res.st.toState s (maSymLoop.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs1
    have hregL : RegsPreserved [.x5, .x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved (by decide) s _
    have hmemL : MemEqOutside [(ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 8 * (i + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 8 * (i + 1)) (by simp)
      simp only [maSymLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; simp only [Addr.eval, E.eval, h5, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq
      simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    set B := 2 ^ (32 * i)
    set limb := (N / B) % 2 ^ 32
    set carry := ((N % B) * D + addend) / B
    set tval := limb * D + carry
    have hcarry_lt : carry < D := by
      apply Nat.div_lt_of_lt_mul
      have hmB : N % B + 1 ≤ B := Nat.mod_lt _ (by positivity)
      have h1 : (N % B + 1) * D ≤ B * D := Nat.mul_le_mul_right _ hmB
      have h2 : (N % B) * D + D = (N % B + 1) * D := by ring
      omega
    have hlimb_lt : limb < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have htval_lt : tval < 2 ^ 64 := by
      have h1 : limb + 1 ≤ 2 ^ 32 := hlimb_lt
      have h2 : (limb + 1) * D ≤ 2 ^ 32 * D := Nat.mul_le_mul_right _ h1
      have h3 : limb * D + D = (limb + 1) * D := by ring
      have h4 : 2 ^ 32 * D < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hD (by decide)
      dsimp only [tval]; omega
    have hm_limb : s.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 limb :=
      hmem ⟨i, hi_lt⟩ le_rfl
    have hld_lt : limb * D < 2 ^ 64 := lt_of_le_of_lt (Nat.le_add_right _ _) htval_lt
    have ht4_eq : BitVec.ofNat 64 limb * BitVec.ofNat 64 D + BitVec.ofNat 64 carry =
        BitVec.ofNat 64 tval := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt htval_lt, Nat.mod_eq_of_lt hld_lt, Nat.mod_eq_of_lt htval_lt]
    obtain ⟨hlo_eq, hhi_eq⟩ := muladd_step_math N D addend i
    have hs1_7 : s1.getReg .x7 =
        BitVec.ofNat 64 (((N % 2 ^ (32 * (i + 1))) * D + addend) / 2 ^ (32 * (i + 1))) := by
      rw [hs1, SymState.toState_getReg]; simp only [maSymLoop.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        h5, h7, h10, BitVec.add_zero, hm_limb, ht4_eq, show (32#64 : Word).toNat % 64 = 32 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [bv_shr_ofNat_toNat tval 32 htval_lt, hhi_eq,
        bv_ofNat_toNat_of_lt (by rw [← hhi_eq]; exact lt_of_le_of_lt (Nat.div_le_self _ _) htval_lt)]
    have hs1_i : s1.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (((N * D + addend) / 2 ^ (32 * i)) % 2 ^ 32) := by
      rw [hs1, SymState.toState_getMem]; simp only [maSymLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h5, h7, h10, BitVec.add_zero, ↓reduceIte, hm_limb, ht4_eq, show (32#64 : Word).toNat % 64 = 32 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [bv_shl_shr_toNat _ 32 (by decide), bv_ofNat_toNat_of_lt htval_lt,
        show 64 - 32 = 32 from rfl, hlo_eq,
        bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    have hptr_next : ADDR_TAIL + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_TAIL + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (ADDR_TAIL + BitVec.ofNat 64 ·) (by omega)
    have hcmp : (ADDR_TAIL + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_TAIL + 288#64) = decide (i + 1 < 36) := by
      rw [hptr_next, bv_ult_eq]
      simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 36 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 14) := by
        rw [hs1, SymState.toState_pc]; simp only [maSymLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (i + 1 < 36) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨s1, Steps.of_eq hstL (by simp [maSymLoop.res]) (by simp [maSymLoop.res]), hs1_pc, ?_, hregL, ?_⟩
      · intro k hk; have hkeq : k.val = i := by omega
        simpa [hkeq] using hs1_i
      · exact hmemL.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 288) (by simp); omega)
    | succ m' =>
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
        rw [hs1, SymState.toState_pc]; simp only [maSymLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show i + 1 < 36 by omega, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hs1_5 : s1.getReg .x5 = ADDR_TAIL + BitVec.ofNat 64 (8 * (i + 1)) := by
        rw [hs1, SymState.toState_getReg]; simp only [maSymLoop.res, RegFile.get, E.eval, BinOp.eval, h5, hptr_next]
      obtain ⟨t, hstT, htpc, htmem, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s1 hs1_pc (by rw [hregL .x10 (by decide), h10]) hs1_5
          (by rw [hregL .x6 (by decide), h6]) hs1_7
          (fun k hk => by
            rw [hmemL _ (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; right
              simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
            exact hmem k (by omega))
      refine ⟨t, Steps.of_eq (hstL.trans hstT) (by simp [maSymLoop.res]; omega) (by simp [maSymLoop.res]; omega),
        htpc, ?_, hregL.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        by_cases hgt : i + 1 ≤ k.val
        · exact htmem k hgt
        · have hkeq : k.val = i := by omega
          rw [hmemT _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
          simpa [hkeq] using hs1_i
      · refine (hmemL.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 288) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 288) (by simp); omega

def muladdClob : List Reg := [.x5, .x6, .x7, .x28, .x29, .x30]

/-- Full specification of `muladd_u32` (`SG_CODE_muladd_u32`, 15 insns, 330 steps, 438 cycles). -/
theorem muladdU32_spec {image : Image} {base : Word}
    (hcode : CodeAt image base SG_CODE_muladd_u32) (s : MachineState) (hpc : s.pc = base)
    (N D addend : Nat) (hD0 : 0 < D) (hD : D < 2 ^ 32) (hadd : addend < D)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 D)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 addend)
    (htail : TailLimbsHold s N) :
    ∃ t,
      Steps image s 330 438 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      TailLimbsHold t (N * D + addend) ∧
      RegsPreserved muladdClob s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)] s t := by
  have hsubS : CodeAt image base maBlkSetup := by simpa [maBlkSetup] using CodeAt.sub hcode 0 5 (by decide)
  have hstS := symRun_reloc maSymSetup maIndepSetup hsubS s hpc (by simp [Result.obligs, maSymSetup.res, Oblig.all])
  set s1 := maSymSetup.res.st.toState s (maSymSetup.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
    rw [hs1, SymState.toState_pc]; simp only [maSymSetup.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregS : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved (by decide) s _
  have hmemS : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil maMemNilSetup s _
  obtain ⟨s2, hstL, hs2_pc, hs2_tail, hregL, hmemL⟩ :=
    muladd_loop hcode N D addend hD0 hD hadd 36 0 (by decide) (by decide) s1 hs1_pc
      (by rw [hregS .x10 (by decide), h10])
      (by rw [hs1, SymState.toState_getReg]; simp [maSymSetup.res, RegFile.get, E.eval, ADDR_TAIL])
      (by rw [hs1, SymState.toState_getReg]; simp [maSymSetup.res, RegFile.get, E.eval, ADDR_TAIL])
      (by rw [hs1, SymState.toState_getReg]; simp [maSymSetup.res, RegFile.get, E.eval, BinOp.eval, h11, Nat.mod_one])
      (fun k _ => by rw [hmemS]; exact htail k)
  have hret := Steps.of_ret hcode 14 rfl s2 hs2_pc
  refine ⟨s2.setPC (s2.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((hstS.trans hstL).trans hret)
      (by simp [maSymSetup.res]) (by simp [maSymSetup.res]),
    ?_, ?_, ?_, ?_⟩
  · change s2.getReg .x1 &&& ~~~1#64 = _
    rw [hregL .x1 (by decide), hregS .x1 (by decide)]
  · intro k; rw [MachineState.getMem_setPC]; exact hs2_tail k (Nat.zero_le _)
  · intro r hr
    rw [MachineState.getReg_setPC,
      hregL r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregS r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha; rw [MachineState.getMem_setPC, hmemL a (by simpa using ha), hmemS]

/-! ============================================================================
    SECTION 4: `bit_get` (`VF_CODE_bit_get`, 21 insns)
    ============================================================================ -/

private def bgBlk0 : List (BitVec 32) := VF_CODE_bit_get.take 5
private def bgBlkOr1 : List (BitVec 32) := (VF_CODE_bit_get.drop 7).take 2
private def bgBlkOr2 : List (BitVec 32) := (VF_CODE_bit_get.drop 10).take 2
private def bgBlkFin : List (BitVec 32) := (VF_CODE_bit_get.drop 13).take 7

shrincs_block bgSym0 := symRun {} bgBlk0 0x1000#64 8
shrincs_block bgSymOr1 := symRun {} bgBlkOr1 0x1000#64 4
shrincs_block bgSymOr2 := symRun {} bgBlkOr2 0x1000#64 4
shrincs_block bgSymFin := symRun {} bgBlkFin 0x1000#64 10

private theorem bgIndep0 : allPcIndep bgBlk0 = true := by decide
private theorem bgIndepOr1 : allPcIndep bgBlkOr1 = true := by decide
private theorem bgIndepOr2 : allPcIndep bgBlkOr2 = true := by decide
private theorem bgIndepFin : allPcIndep bgBlkFin = true := by decide
private theorem bgMemNil0 : bgSym0.res.st.mem = [] := rfl
private theorem bgMemNilOr1 : bgSymOr1.res.st.mem = [] := rfl
private theorem bgMemNilOr2 : bgSymOr2.res.st.mem = [] := rfl
private theorem bgMemNilFin : bgSymFin.res.st.mem = [] := rfl

def bitGetClob : List Reg := [.x5, .x6, .x7, .x10, .x28, .x29]

/-- Full specification of `bit_get` (`VF_CODE_bit_get`, 21 insns, 21 steps/cycles). -/
theorem bitGet_spec {image : Image} {base : Word}
    (hcode : CodeAt image base VF_CODE_bit_get) (s : MachineState) (hpc : s.pc = base)
    (M : BitVec 1024) (hmid : MidBufHolds s M)
    (pos n : Nat) (hpos : pos / 8 + 4 ≤ 128) (hn1 : 1 ≤ n) (hn2 : n ≤ 24)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 pos)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t,
      Steps image s 21 21 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (M.extractLsb' pos n).zeroExtend 64 ∧
      RegsPreserved bitGetClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hpos_lt : pos < 2 ^ 64 := by omega
  have hsub0 : CodeAt image base bgBlk0 := by simpa [bgBlk0] using CodeAt.sub hcode 0 5 (by decide)
  have hst0 := symRun_reloc bgSym0 bgIndep0 hsub0 s hpc (by simp [Result.obligs, bgSym0.res, Oblig.all])
  set s1 := bgSym0.res.st.toState s (bgSym0.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
    rw [hs1, SymState.toState_pc]; simp only [bgSym0.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hreg0 : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved (by decide) s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bgMemNil0 s _
  have hbyte0 : ∀ a, s1.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmem0]
  have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 (pos % 8) := by
    rw [hs1, SymState.toState_getReg]; simp only [bgSym0.res, RegFile.get, E.eval, BinOp.eval, h10]
    apply BitVec.eq_of_toNat_eq
    rw [show (7#64 : Word) = BitVec.ofNat 64 (2 ^ 3 - 1) from rfl, bv_and_mask_toNat _ 3 (by decide),
      bv_ofNat_toNat_of_lt hpos_lt, bv_ofNat_toNat_of_lt (by omega)]; rfl
  have hs1_7 : s1.getReg .x7 = ADDR_MIDBUF + BitVec.ofNat 64 (pos / 8) := by
    rw [hs1, SymState.toState_getReg]; simp only [bgSym0.res, RegFile.get, E.eval, BinOp.eval, h10,
      show (3#64 : Word).toNat % 64 = 3 from rfl, show (0x1800#64 : Word) = ADDR_MIDBUF from rfl]
    rw [BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [bv_shr_ofNat_toNat pos 3 hpos_lt, bv_ofNat_toNat_of_lt (by omega)]; rfl
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 n := by rw [hreg0 .x11 (by decide), h11]
  have hvalid : ∀ off : Nat, off < 4 → accessValid (ADDR_MIDBUF + BitVec.ofNat 64 (pos / 8) + BitVec.ofNat 64 off) 1 = true :=
    fun off hoff => accessValid_of_nat _ 1 (by simp [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add]; omega) (by omega)
  have hgetb : ∀ off : Nat, off < 4 →
      s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 (pos / 8) + BitVec.ofNat 64 off) = M.extractLsb' (8 * (pos / 8 + off)) 8 :=
    fun off hoff => by
      rw [BitVec.add_assoc, bv_ofNat_add]; exact hmid (pos / 8 + off) (by omega)
  -- [5]: `lbu t3, 0(t2)`
  have hf5 : fetch image s1 = some (.base (.LBU .x28 .x7 0#12)) := by rw [CodeAt.fetch_at hcode 5 0x0003ce03#32 rfl s1 hs1_pc]; rfl
  have hst5 := Steps.of_lbu hf5 (by rw [hs1_7, show signExtend12 0#12 = BitVec.ofNat 64 0 from rfl]; exact hvalid 0 (by decide))
  set s2 := (s1.setReg .x28 ((s1.getByte (s1.getReg .x7 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 6) := by change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_28 : s2.getReg .x28 = (M.extractLsb' (8 * (pos / 8)) 8).zeroExtend 64 := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hbyte0, hs1_7,
      show signExtend12 0#12 = BitVec.ofNat 64 0 from rfl, hgetb 0 (by decide)]; simp
  have hs2_7 : s2.getReg .x7 = ADDR_MIDBUF + BitVec.ofNat 64 (pos / 8) := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_7]
  -- [6]: `lbu t4, 1(t2)`
  have hf6 : fetch image s2 = some (.base (.LBU .x29 .x7 1#12)) := by rw [CodeAt.fetch_at hcode 6 0x0013ce83#32 rfl s2 hs2_pc]; rfl
  have hst6 := Steps.of_lbu hf6 (by rw [hs2_7, show signExtend12 1#12 = BitVec.ofNat 64 1 from rfl]; exact hvalid 1 (by decide))
  set s3 := (s2.setReg .x29 ((s2.getByte (s2.getReg .x7 + signExtend12 1#12)).zeroExtend 64)).setPC (s2.pc + 4#64) with hs3
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 7) := by change s2.pc + 4#64 = _; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_28 : s3.getReg .x28 = (M.extractLsb' (8 * (pos / 8)) 8).zeroExtend 64 := by
    rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_28]
  have hs3_29 : s3.getReg .x29 = (M.extractLsb' (8 * (pos / 8 + 1)) 8).zeroExtend 64 := by
    rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    change (s1.getByte _).zeroExtend 64 = _
    rw [hbyte0, hs2_7, show signExtend12 1#12 = BitVec.ofNat 64 1 from rfl, hgetb 1 (by decide)]
  -- [7..8]: shift 8 + or
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) bgBlkOr1 := by simpa [bgBlkOr1] using CodeAt.sub hcode 7 2 (by decide)
  have hst1 := symRun_reloc bgSymOr1 bgIndepOr1 hsub1 s3 hs3_pc (by simp [Result.obligs, bgSymOr1.res, Oblig.all])
  set s4 := bgSymOr1.res.st.toState s3 (bgSymOr1.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hs4
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 9) := by
    rw [hs4, SymState.toState_pc]; simp only [bgSymOr1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg1 : RegsPreserved [.x28, .x29] s3 s4 := SymState.regsPreserved (by decide) s3 _
  have hmem1 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil bgMemNilOr1 s3 _
  have hs4_7 : s4.getReg .x7 = ADDR_MIDBUF + BitVec.ofNat 64 (pos / 8) := by
    rw [hreg1 .x7 (by decide), hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_7]
  -- [9]: `lbu t4, 2(t2)`
  have hf9 : fetch image s4 = some (.base (.LBU .x29 .x7 2#12)) := by rw [CodeAt.fetch_at hcode 9 0x0023ce83#32 rfl s4 hs4_pc]; rfl
  have hst9 := Steps.of_lbu hf9 (by rw [hs4_7, show signExtend12 2#12 = BitVec.ofNat 64 2 from rfl]; exact hvalid 2 (by decide))
  set s5 := (s4.setReg .x29 ((s4.getByte (s4.getReg .x7 + signExtend12 2#12)).zeroExtend 64)).setPC (s4.pc + 4#64) with hs5
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 10) := by change s4.pc + 4#64 = _; rw [hs4_pc, BitVec.add_assoc]; rfl
  -- [10..11]: shift 16 + or
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) bgBlkOr2 := by simpa [bgBlkOr2] using CodeAt.sub hcode 10 2 (by decide)
  have hst2 := symRun_reloc bgSymOr2 bgIndepOr2 hsub2 s5 hs5_pc (by simp [Result.obligs, bgSymOr2.res, Oblig.all])
  set s6 := bgSymOr2.res.st.toState s5 (bgSymOr2.res.pc.eval s5 + ((base + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hs6
  have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 12) := by
    rw [hs6, SymState.toState_pc]; simp only [bgSymOr2.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg2 : RegsPreserved [.x28, .x29] s5 s6 := SymState.regsPreserved (by decide) s5 _
  have hmem2 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil bgMemNilOr2 s5 _
  have hs6_7 : s6.getReg .x7 = ADDR_MIDBUF + BitVec.ofNat 64 (pos / 8) := by
    rw [hreg2 .x7 (by decide), hs5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs4_7]
  -- [12]: `lbu t4, 3(t2)`
  have hf12 : fetch image s6 = some (.base (.LBU .x29 .x7 3#12)) := by rw [CodeAt.fetch_at hcode 12 0x0033ce83#32 rfl s6 hs6_pc]; rfl
  have hst12 := Steps.of_lbu hf12 (by rw [hs6_7, show signExtend12 3#12 = BitVec.ofNat 64 3 from rfl]; exact hvalid 3 (by decide))
  set s7 := (s6.setReg .x29 ((s6.getByte (s6.getReg .x7 + signExtend12 3#12)).zeroExtend 64)).setPC (s6.pc + 4#64) with hs7
  have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 13) := by change s6.pc + 4#64 = _; rw [hs6_pc, BitVec.add_assoc]; rfl
  -- [13..19]: shift 24 + or + srl + mask
  have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) bgBlkFin := by simpa [bgBlkFin] using CodeAt.sub hcode 13 7 (by decide)
  have hstF := symRun_reloc bgSymFin bgIndepFin hsubF s7 hs7_pc (by simp [Result.obligs, bgSymFin.res, Oblig.all])
  set s8 := bgSymFin.res.st.toState s7 (bgSymFin.res.pc.eval s7 + ((base + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hs8
  have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 20) := by
    rw [hs8, SymState.toState_pc]; simp only [bgSymFin.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregF : RegsPreserved [.x10, .x28, .x29] s7 s8 := SymState.regsPreserved (by decide) s7 _
  have hmemF : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil bgMemNilFin s7 _
  have hret := Steps.of_ret hcode 20 rfl s8 hs8_pc
  have hmemAll : ∀ a, s7.getMem a = s.getMem a := fun a => by
    change s6.getMem a = _; rw [hmem2]; change s4.getMem a = _; rw [hmem1]; exact hmem0 a
  have hbyte4 : ∀ a, s4.getByte a = s.getByte a := fun a => by
    unfold MachineState.getByte; rw [hmem1]; change extractByte (s1.getMem _) _ = _; rw [hmem0]
  have hbyte6 : ∀ a, s6.getByte a = s.getByte a := fun a => by
    unfold MachineState.getByte; rw [hmem2]; change extractByte (s4.getMem _) _ = _; rw [hmem1]
    change extractByte (s1.getMem _) _ = _; rw [hmem0]
  have hs4_28 : s4.getReg .x28 = (M.extractLsb' (8 * (pos / 8)) 8).zeroExtend 64 |||
      ((M.extractLsb' (8 * (pos / 8 + 1)) 8).zeroExtend 64 <<< 8) := by
    rw [hs4, SymState.toState_getReg]; simp only [bgSymOr1.res, RegFile.get, E.eval, BinOp.eval, hs3_28, hs3_29,
      show (8#64 : Word).toNat % 64 = 8 from rfl]
  have hs5_29 : s5.getReg .x29 = (M.extractLsb' (8 * (pos / 8 + 2)) 8).zeroExtend 64 := by
    rw [hs5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hbyte4, hs4_7,
      show signExtend12 2#12 = BitVec.ofNat 64 2 from rfl, hgetb 2 (by decide)]
  have hs6_28 : s6.getReg .x28 = s4.getReg .x28 ||| ((M.extractLsb' (8 * (pos / 8 + 2)) 8).zeroExtend 64 <<< 16) := by
    rw [hs6, SymState.toState_getReg]; simp only [bgSymOr2.res, RegFile.get, E.eval, BinOp.eval, hs5_29,
      show (16#64 : Word).toNat % 64 = 16 from rfl]
    rw [hs5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
  have hs7_28 : s7.getReg .x28 = s6.getReg .x28 := by
    rw [hs7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
  have hs7_29 : s7.getReg .x29 = (M.extractLsb' (8 * (pos / 8 + 3)) 8).zeroExtend 64 := by
    rw [hs7, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hbyte6, hs6_7,
      show signExtend12 3#12 = BitVec.ofNat 64 3 from rfl, hgetb 3 (by decide)]
  have hs7_6 : s7.getReg .x6 = BitVec.ofNat 64 (pos % 8) := by
    rw [hs7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hreg2 .x6 (by decide), hs5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hreg1 .x6 (by decide), hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_6]
  have hs7_11 : s7.getReg .x11 = BitVec.ofNat 64 n := by
    rw [hs7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hreg2 .x11 (by decide), hs5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hreg1 .x11 (by decide), hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_11]
  have hw32 : s7.getReg .x28 ||| (s7.getReg .x29 <<< 24) = (M.extractLsb' (8 * (pos / 8)) 32).zeroExtend 64 := by
    rw [hs7_28, hs6_28, hs4_28, hs7_29]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and]
    by_cases h8 : bit < 8
    · simp [h8, show bit < 16 by omega, show bit < 24 by omega, show bit < 32 by omega]
    · by_cases h16 : bit < 16
      · simp [h8, h16, show bit < 24 by omega, show bit - 8 < 64 by omega, show bit - 8 < 8 by omega,
          show bit < 32 by omega, show 8 * (pos / 8 + 1) + (bit - 8) = 8 * (pos / 8) + bit by omega]
      · by_cases h24 : bit < 24
        · simp [h8, h16, h24, show ¬ (bit - 8 < 8) by omega, show bit - 16 < 64 by omega, show bit - 16 < 8 by omega,
            show bit < 32 by omega, show 8 * (pos / 8 + 2) + (bit - 16) = 8 * (pos / 8) + bit by omega]
        · by_cases h32 : bit < 32
          · simp [h8, h16, h24, h32, show ¬ (bit - 8 < 8) by omega, show ¬ (bit - 16 < 8) by omega,
              show bit - 24 < 64 by omega, show bit - 24 < 8 by omega, show 8 * (pos / 8 + 3) + (bit - 24) = 8 * (pos / 8) + bit by omega]
          · simp [h8, h16, h24, h32, show ¬ (bit - 8 < 8) by omega, show ¬ (bit - 16 < 8) by omega, show ¬ (bit - 24 < 8) by omega]
  have hmask : (1#64 <<< ((BitVec.ofNat 64 n).toNat % 64)) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ n - 1) := by
    have hsh : (BitVec.ofNat 64 n).toNat % 64 = n := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [hsh]
    apply BitVec.eq_of_toNat_eq
    have h1 : (1#64 : Word) <<< n = BitVec.ofNat 64 (2 ^ n) := by
      apply BitVec.eq_of_toNat_eq
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_shl_ofNat_toNat 1 n (by omega)
        (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn2; omega), one_mul,
        bv_ofNat_toNat_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn2; omega)]
    rw [h1, show (0xffffffffffffffff#64 : Word) = -1#64 from rfl, ← BitVec.sub_eq_add_neg,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
      bv_ofNat_sub (Nat.one_le_pow n 2 (by decide)) (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn2; omega)]
  have hregAll : RegsPreserved bitGetClob s s8 := fun r hr => by
    have hr28 : r ≠ .x28 := fun h => hr (by subst h; decide)
    have hr29 : r ≠ .x29 := fun h => hr (by subst h; decide)
    rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr29.symm,
      hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr29.symm,
      hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr29.symm,
      hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr28.symm,
      hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  refine ⟨s8.setPC (s8.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((((((((hst0.trans hst5).trans hst6).trans hst1).trans hst9).trans hst2).trans hst12).trans hstF).trans hret)
      (by simp [bgSym0.res, bgSymOr1.res, bgSymOr2.res, bgSymFin.res])
      (by simp [bgSym0.res, bgSymOr1.res, bgSymOr2.res, bgSymFin.res]),
    ?_, ?_, ?_, ?_⟩
  · change s8.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hs8, SymState.toState_getReg]
    simp only [bgSymFin.res, RegFile.get, E.eval, BinOp.eval, hs7_6, hs7_11,
      show (24#64 : Word).toNat % 64 = 24 from rfl, hw32, hmask]
    have hsh : (BitVec.ofNat 64 (pos % 8)).toNat % 64 = pos % 8 := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [hsh]
    apply BitVec.eq_of_toNat_eq
    rw [bv_and_mask_toNat _ n (by omega), BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans (M.extractLsb' (8 * (pos / 8)) 32).isLt (by decide)),
      Nat.shiftRight_eq_div_pow, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hlt64 : (M.toNat / 2 ^ pos) % 2 ^ n < 2 ^ 64 :=
      lt_trans (Nat.mod_lt _ (by positivity)) (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [Nat.mod_eq_of_lt hlt64]
    have hsplit : 2 ^ 32 = 2 ^ (pos % 8) * (2 ^ n * 2 ^ (32 - pos % 8 - n)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hdivmod : (M.toNat / 2 ^ (8 * (pos / 8)) % 2 ^ 32) / 2 ^ (pos % 8) % 2 ^ n =
        ((M.toNat / 2 ^ (8 * (pos / 8))) / 2 ^ (pos % 8)) % 2 ^ n := by
      set X := M.toNat / 2 ^ (8 * (pos / 8))
      have h1 : X % 2 ^ 32 / 2 ^ (pos % 8) = (X / 2 ^ (pos % 8)) % (2 ^ n * 2 ^ (32 - pos % 8 - n)) := by
        have hd := Nat.div_add_mod X (2 ^ 32)
        have hlt : X % 2 ^ 32 / 2 ^ (pos % 8) < 2 ^ n * 2 ^ (32 - pos % 8 - n) := by
          apply Nat.div_lt_of_lt_mul; rw [← hsplit]; exact Nat.mod_lt _ (by decide)
        have hX : X = 2 ^ (pos % 8) * ((2 ^ n * 2 ^ (32 - pos % 8 - n)) * (X / 2 ^ 32)) + X % 2 ^ 32 := by
          conv_lhs => rw [← hd]
          congr 1; rw [hsplit]; ring
        conv_rhs => rw [hX]
        rw [Nat.mul_add_div (by positivity : 0 < 2 ^ (pos % 8)),
          Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [h1, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
    rw [hdivmod, Nat.div_div_eq_div_mul, ← pow_add, show 8 * (pos / 8) + pos % 8 = pos by omega]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro a; rw [MachineState.getMem_setPC, hmemF, hmemAll]

/-! ============================================================================
    SECTION 5: `bit_put` (`SG_CODE_bit_put`, 22 insns)
    ============================================================================ -/

private def bpBlk0 : List (BitVec 32) := SG_CODE_bit_put.take 6
private def bpBlkOr : List (BitVec 32) := (SG_CODE_bit_put.drop 7).take 1
private def bpBlkShr : List (BitVec 32) := (SG_CODE_bit_put.drop 9).take 1

shrincs_block bpSym0 := symRun {} bpBlk0 0x1000#64 8
shrincs_block bpSymOr := symRun {} bpBlkOr 0x1000#64 3
shrincs_block bpSymShr := symRun {} bpBlkShr 0x1000#64 3

private theorem bpIndep0 : allPcIndep bpBlk0 = true := by decide
private theorem bpIndepOr : allPcIndep bpBlkOr = true := by decide
private theorem bpIndepShr : allPcIndep bpBlkShr = true := by decide
private theorem bpMemNil0 : bpSym0.res.st.mem = [] := rfl
private theorem bpMemNilOr : bpSymOr.res.st.mem = [] := rfl
private theorem bpMemNilShr : bpSymShr.res.st.mem = [] := rfl

private theorem bpOrCodeEq (k : Nat) (hk : k < 4) :
    (SG_CODE_bit_put.drop (7 + 4 * k)).take 1 = bpBlkOr := by interval_cases k <;> decide
private theorem bpShrCodeEq (k : Nat) (hk : k < 3) :
    (SG_CODE_bit_put.drop (9 + 4 * k)).take 1 = bpBlkShr := by interval_cases k <;> decide

private theorem bitPut_byte_step {image : Image} {base : Word}
    (hcode : CodeAt image base SG_CODE_bit_put)
    (k : Nat) (hk : k < 4) (lbuW sbW : BitVec 32)
    (hlbu : SG_CODE_bit_put[6 + 4 * k]? = some lbuW)
    (hdecL : decodeInstruction lbuW = some (.base (.LBU .x29 .x7 (BitVec.ofNat 12 k))))
    (hsb : SG_CODE_bit_put[8 + 4 * k]? = some sbW)
    (hdecS : decodeInstruction sbW = some (.base (.SB .x7 .x29 (BitVec.ofNat 12 k))))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * (6 + 4 * k)))
    (ptr val : Word) (h7 : s.getReg .x7 = ptr) (h28 : s.getReg .x28 = val)
    (hval : (ptr + BitVec.ofNat 64 k).toNat + 1 ≤ MEMORY_BYTES) :
    ∃ t,
      Steps image s 3 3 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (9 + 4 * k)) ∧
      t.getByte (ptr + BitVec.ofNat 64 k) = s.getByte (ptr + BitVec.ofNat 64 k) ||| val.extractLsb' 0 8 ∧
      (∀ a, a ≠ ptr + BitVec.ofNat 64 k → t.getByte a = s.getByte a) ∧
      (∀ a, a ≠ alignToDword (ptr + BitVec.ofNat 64 k) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x29] s t := by
  have hse : signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 k := by interval_cases k <;> decide
  have hv : accessValid (ptr + BitVec.ofNat 64 k) 1 = true := accessValid_of_nat _ 1 hval (by omega)
  have hfL : fetch image s = some (.base (.LBU .x29 .x7 (BitVec.ofNat 12 k))) := by
    rw [CodeAt.fetch_at hcode (6 + 4 * k) lbuW hlbu s hpc, hdecL]
  have hstL := Steps.of_lbu hfL (by rw [h7, hse]; exact hv)
  set s1 := (s.setReg .x29 ((s.getByte (s.getReg .x7 + signExtend12 (BitVec.ofNat 12 k))).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * (7 + 4 * k)) := by
    change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    exact congrArg (base + BitVec.ofNat 64 ·) (by omega)
  have hsubO : CodeAt image (base + BitVec.ofNat 64 (4 * (7 + 4 * k))) bpBlkOr := by
    rw [← bpOrCodeEq k hk]; exact CodeAt.sub hcode (7 + 4 * k) 1 (by have : SG_CODE_bit_put.length = 22 := rfl; omega)
  have hstO := symRun_reloc bpSymOr bpIndepOr hsubO s1 hs1_pc (by simp [Result.obligs, bpSymOr.res, Oblig.all])
  set s2 := bpSymOr.res.st.toState s1 (bpSymOr.res.pc.eval s1 + ((base + BitVec.ofNat 64 (4 * (7 + 4 * k))) - 0x1000#64)) with hs2
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * (8 + 4 * k)) := by
    rw [hs2, SymState.toState_pc]; simp only [bpSymOr.res, E.eval]
    exact bv_reloc_off base _ _ _ (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
  have hregO : RegsPreserved [.x29] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmemO : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil bpMemNilOr s1 _
  have hs2_7 : s2.getReg .x7 = ptr := by
    rw [hregO .x7 (by decide), hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h7]
  have hs2_29 : s2.getReg .x29 = (s.getByte (ptr + BitVec.ofNat 64 k)).zeroExtend 64 ||| val := by
    rw [hs2, SymState.toState_getReg]; simp only [bpSymOr.res, RegFile.get, E.eval, BinOp.eval,
      hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x29) (by decide),
      MachineState.getReg_setReg_ne s .x29 .x28 _ (by decide), h7, hse, h28]
  have hfS : fetch image s2 = some (.base (.SB .x7 .x29 (BitVec.ofNat 12 k))) := by
    rw [CodeAt.fetch_at hcode (8 + 4 * k) sbW hsb s2 hs2_pc, hdecS]
  have hstS := Steps.of_sb hfS (by rw [hs2_7, hse]; exact hv)
  set s3 := (s2.setByte (s2.getReg .x7 + signExtend12 (BitVec.ofNat 12 k)) (BitVec.truncate 8 (s2.getReg .x29))).setPC (s2.pc + 4#64) with hs3
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * (9 + 4 * k)) := by
    change s2.pc + 4#64 = _; rw [hs2_pc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    exact congrArg (base + BitVec.ofNat 64 ·) (by omega)
  have hbyte2 : ∀ a, s2.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmemO]; rfl
  refine ⟨s3, Steps.of_eq ((hstL.trans hstO).trans hstS) (by simp [bpSymOr.res]) (by simp [bpSymOr.res]),
    hs3_pc, ?_, ?_, ?_, ?_⟩
  · change (s2.setByte _ _).getByte _ = _
    rw [hs2_7, hse, getByte_setByte_eq, hs2_29]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', hb,
      show b < 64 by omega]
  · intro a hne; change (s2.setByte _ _).getByte a = _
    rw [hs2_7, hse, getByte_setByte_ne _ _ _ _ hne, hbyte2]
  · intro a hne; change (s2.setByte _ _).getMem a = _
    rw [hs2_7, hse, getMem_setByte_ne _ _ _ _ hne, hmemO]; rfl
  · intro r hr
    have hr29 : r ≠ .x29 := fun h => hr (by subst h; simp)
    change s2.getReg r = _
    rw [hregO r hr, hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr29.symm]

def bitPutClob : List Reg := [.x5, .x6, .x7, .x28, .x29]

/-- Full specification of `bit_put` (`SG_CODE_bit_put`, 22 insns, 22 steps/cycles). -/
theorem bitPut_spec {image : Image} {base : Word}
    (hcode : CodeAt image base SG_CODE_bit_put) (s : MachineState) (hpc : s.pc = base)
    (M : BitVec 1024) (hmid : MidBufHolds s M)
    (pos : Nat) (hpos : pos / 8 + 4 ≤ 128)
    (val : Word) (hval : val.toNat < 2 ^ 24)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 pos) (h11 : s.getReg .x11 = val) :
    ∃ t,
      Steps image s 22 22 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      MidBufHolds t (M ||| (BitVec.ofNat 1024 val.toNat <<< pos)) ∧
      RegsPreserved bitPutClob s t ∧
      (∀ a : Word, (a.toNat < ADDR_MIDBUF.toNat ∨ ADDR_MIDBUF.toNat + 128 ≤ a.toNat) → t.getByte a = s.getByte a) ∧
      MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128)] s t := by
  have hpos_lt : pos < 2 ^ 64 := by omega
  have hsub0 : CodeAt image base bpBlk0 := by simpa [bpBlk0] using CodeAt.sub hcode 0 6 (by decide)
  have hst0 := symRun_reloc bpSym0 bpIndep0 hsub0 s hpc (by simp [Result.obligs, bpSym0.res, Oblig.all])
  set s1 := bpSym0.res.st.toState s (bpSym0.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 6) := by
    rw [hs1, SymState.toState_pc]; simp only [bpSym0.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hreg0 : RegsPreserved [.x5, .x6, .x7, .x28] s s1 := SymState.regsPreserved (by decide) s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bpMemNil0 s _
  have hbyte0 : ∀ a, s1.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmem0]
  set ptr := ADDR_MIDBUF + BitVec.ofNat 64 (pos / 8)
  set sh := pos % 8
  set w := val <<< sh
  have hs1_7 : s1.getReg .x7 = ptr := by
    rw [hs1, SymState.toState_getReg]; simp only [bpSym0.res, RegFile.get, E.eval, BinOp.eval, h10,
      show (3#64 : Word).toNat % 64 = 3 from rfl, show (0x1800#64 : Word) = ADDR_MIDBUF from rfl]
    rw [BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq; rw [bv_shr_ofNat_toNat pos 3 hpos_lt, bv_ofNat_toNat_of_lt (by omega)]; rfl
  have hs1_28 : s1.getReg .x28 = w := by
    rw [hs1, SymState.toState_getReg]; simp only [bpSym0.res, RegFile.get, E.eval, BinOp.eval, h10, h11]
    have hm : (BitVec.ofNat 64 pos &&& 7#64).toNat % 64 = sh := by
      rw [show (7#64 : Word) = BitVec.ofNat 64 (2 ^ 3 - 1) from rfl, bv_and_mask_toNat _ 3 (by decide),
        bv_ofNat_toNat_of_lt hpos_lt]; omega
    rw [hm]
  have hptr_ok : ∀ k < 4, (ptr + BitVec.ofNat 64 k).toNat + 1 ≤ MEMORY_BYTES := fun k hk => by
    simp [ptr, ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add]; omega
  -- Byte 0 (`[6..8]`) + shift (`[9]`)
  obtain ⟨s2, hstB0, hs2_pc, hs2_b0, hs2_ne, hs2_mne, hregB0⟩ :=
    bitPut_byte_step hcode 0 (by decide) 0x0003ce83#32 0x01d38023#32 rfl rfl rfl rfl s1 hs1_pc ptr w hs1_7 hs1_28 (hptr_ok 0 (by decide))
  have hsubSh0 : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) bpBlkShr := by
    rw [← bpShrCodeEq 0 (by decide)]; exact CodeAt.sub hcode 9 1 (by decide)
  have hstSh0 := symRun_reloc bpSymShr bpIndepShr hsubSh0 s2 hs2_pc (by simp [Result.obligs, bpSymShr.res, Oblig.all])
  set s2a := bpSymShr.res.st.toState s2 (bpSymShr.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 9)) - 0x1000#64)) with hs2a
  have hs2a_pc : s2a.pc = base + BitVec.ofNat 64 (4 * 10) := by
    rw [hs2a, SymState.toState_pc]; simp only [bpSymShr.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregSh0 : RegsPreserved [.x28] s2 s2a := SymState.regsPreserved (by decide) s2 _
  have hmemSh0 : ∀ a, s2a.getMem a = s2.getMem a := SymState.memEq_of_nil bpMemNilShr s2 _
  have hs2a_28 : s2a.getReg .x28 = w >>> 8 := by
    rw [hs2a, SymState.toState_getReg]; simp only [bpSymShr.res, RegFile.get, E.eval, BinOp.eval,
      hregB0 .x28 (by decide), hs1_28, show (8#64 : Word).toNat % 64 = 8 from rfl]
  -- Byte 1 (`[10..12]`) + shift (`[13]`)
  obtain ⟨s3, hstB1, hs3_pc, hs3_b1, hs3_ne, hs3_mne, hregB1⟩ :=
    bitPut_byte_step hcode 1 (by decide) 0x0013ce83#32 0x01d380a3#32 rfl rfl rfl rfl s2a hs2a_pc ptr (w >>> 8)
      (by rw [hregSh0 .x7 (by decide), hregB0 .x7 (by decide), hs1_7]) hs2a_28 (hptr_ok 1 (by decide))
  have hsubSh1 : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) bpBlkShr := by
    rw [← bpShrCodeEq 1 (by decide)]; exact CodeAt.sub hcode 13 1 (by decide)
  have hstSh1 := symRun_reloc bpSymShr bpIndepShr hsubSh1 s3 hs3_pc (by simp [Result.obligs, bpSymShr.res, Oblig.all])
  set s3a := bpSymShr.res.st.toState s3 (bpSymShr.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hs3a
  have hs3a_pc : s3a.pc = base + BitVec.ofNat 64 (4 * 14) := by
    rw [hs3a, SymState.toState_pc]; simp only [bpSymShr.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregSh1 : RegsPreserved [.x28] s3 s3a := SymState.regsPreserved (by decide) s3 _
  have hmemSh1 : ∀ a, s3a.getMem a = s3.getMem a := SymState.memEq_of_nil bpMemNilShr s3 _
  have hs3a_28 : s3a.getReg .x28 = w >>> 16 := by
    rw [hs3a, SymState.toState_getReg]; simp only [bpSymShr.res, RegFile.get, E.eval, BinOp.eval,
      hregB1 .x28 (by decide), hs2a_28, show (8#64 : Word).toNat % 64 = 8 from rfl]
    apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.getLsbD_ushiftRight, Nat.add_assoc]
  -- Byte 2 (`[14..16]`) + shift (`[17]`)
  obtain ⟨s4, hstB2, hs4_pc, hs4_b2, hs4_ne, hs4_mne, hregB2⟩ :=
    bitPut_byte_step hcode 2 (by decide) 0x0023ce83#32 0x01d38123#32 rfl rfl rfl rfl s3a hs3a_pc ptr (w >>> 16)
      (by rw [hregSh1 .x7 (by decide), hregB1 .x7 (by decide), hregSh0 .x7 (by decide), hregB0 .x7 (by decide), hs1_7])
      hs3a_28 (hptr_ok 2 (by decide))
  have hsubSh2 : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) bpBlkShr := by
    rw [← bpShrCodeEq 2 (by decide)]; exact CodeAt.sub hcode 17 1 (by decide)
  have hstSh2 := symRun_reloc bpSymShr bpIndepShr hsubSh2 s4 hs4_pc (by simp [Result.obligs, bpSymShr.res, Oblig.all])
  set s4a := bpSymShr.res.st.toState s4 (bpSymShr.res.pc.eval s4 + ((base + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hs4a
  have hs4a_pc : s4a.pc = base + BitVec.ofNat 64 (4 * 18) := by
    rw [hs4a, SymState.toState_pc]; simp only [bpSymShr.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregSh2 : RegsPreserved [.x28] s4 s4a := SymState.regsPreserved (by decide) s4 _
  have hmemSh2 : ∀ a, s4a.getMem a = s4.getMem a := SymState.memEq_of_nil bpMemNilShr s4 _
  have hs4a_28 : s4a.getReg .x28 = w >>> 24 := by
    rw [hs4a, SymState.toState_getReg]; simp only [bpSymShr.res, RegFile.get, E.eval, BinOp.eval,
      hregB2 .x28 (by decide), hs3a_28, show (8#64 : Word).toNat % 64 = 8 from rfl]
    apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.getLsbD_ushiftRight, Nat.add_assoc]
  -- Byte 3 (`[18..20]`) + `ret` (`[21]`)
  obtain ⟨s5, hstB3, hs5_pc, hs5_b3, hs5_ne, hs5_mne, hregB3⟩ :=
    bitPut_byte_step hcode 3 (by decide) 0x0033ce83#32 0x01d381a3#32 rfl rfl rfl rfl s4a hs4a_pc ptr (w >>> 24)
      (by rw [hregSh2 .x7 (by decide), hregB2 .x7 (by decide), hregSh1 .x7 (by decide), hregB1 .x7 (by decide),
            hregSh0 .x7 (by decide), hregB0 .x7 (by decide), hs1_7])
      hs4a_28 (hptr_ok 3 (by decide))
  have hret := Steps.of_ret hcode 21 rfl s5 hs5_pc
  have hbyteSh0 : ∀ a, s2a.getByte a = s2.getByte a := fun a => by unfold MachineState.getByte; rw [hmemSh0]
  have hbyteSh1 : ∀ a, s3a.getByte a = s3.getByte a := fun a => by unfold MachineState.getByte; rw [hmemSh1]
  have hbyteSh2 : ∀ a, s4a.getByte a = s4.getByte a := fun a => by unfold MachineState.getByte; rw [hmemSh2]
  have hptr_ne : ∀ j k : Nat, j < 4 → k < 4 → j ≠ k → ptr + BitVec.ofNat 64 j ≠ ptr + BitVec.ofNat 64 k :=
    fun j k hj hk hne heq => hne (by
      have := congrArg BitVec.toNat heq; simp only [ptr, ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)
  have hbyte_out : ∀ a : Word, (a.toNat < ADDR_MIDBUF.toNat ∨ ADDR_MIDBUF.toNat + 128 ≤ a.toNat) →
      s5.getByte a = s.getByte a := fun a ha => by
    have hne : ∀ k < 4, a ≠ ptr + BitVec.ofNat 64 k := fun k hk heq => by
      have := congrArg BitVec.toNat heq; simp only [ptr, ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this ha; omega
    rw [hs5_ne a (hne 3 (by decide)), hbyteSh2, hs4_ne a (hne 2 (by decide)), hbyteSh1,
      hs3_ne a (hne 1 (by decide)), hbyteSh0, hs2_ne a (hne 0 (by decide)), hbyte0]
  have hregAll : RegsPreserved bitPutClob s s5 := fun r hr => by
    rw [hregB3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregSh2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregB2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregSh1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregB1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregSh0 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregB0 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  refine ⟨s5.setPC (s5.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((((((((hst0.trans hstB0).trans hstSh0).trans hstB1).trans hstSh1).trans hstB2).trans hstSh2).trans hstB3).trans hret)
      (by simp [bpSym0.res, bpSymShr.res]) (by simp [bpSym0.res, bpSymShr.res]),
    ?_, ?_, ?_, ?_, ?_⟩
  · change s5.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
  · intro i hi
    change s5.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) = _
    have hvalBit : ∀ b : Nat, b ≥ 24 → val.getLsbD b = false := fun b hb => by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
        (lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) hb))]; rfl
    have hbit_shift : ∀ (bit : Nat) (hbit : bit < 8),
        (BitVec.ofNat 1024 val.toNat <<< pos).getLsbD (8 * i + bit) =
          if pos ≤ 8 * i + bit ∧ 8 * i + bit < pos + 24 then val.getLsbD (8 * i + bit - pos) else false := fun bit hbit => by
      rw [BitVec.getLsbD_shiftLeft]
      have hval1024 : val.toNat < 2 ^ 1024 :=
        lt_trans hval (Nat.pow_lt_pow_right (by decide) (by decide : 24 < 1024))
      by_cases h1 : pos ≤ 8 * i + bit
      · by_cases h2 : 8 * i + bit < pos + 24
        · simp only [h1, h2, and_self, ↓reduceIte, show ¬ (8 * i + bit < pos) by omega, decide_false,
            Bool.not_false, Bool.true_and, show 8 * i + bit < 1024 by omega, decide_true,
            BitVec.getLsbD_ofNat, show 8 * i + bit - pos < 1024 by omega,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval1024, BitVec.getLsbD]
        · simp only [h1, h2, and_false, ↓reduceIte, show ¬ (8 * i + bit < pos) by omega, decide_false,
            Bool.not_false, Bool.true_and, show 8 * i + bit < 1024 by omega, decide_true,
            BitVec.getLsbD_ofNat, show 8 * i + bit - pos < 1024 by omega,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval1024]
          have := hvalBit (8 * i + bit - pos) (by omega); simpa [BitVec.getLsbD] using this
      · simp [h1]
    by_cases hwin : pos / 8 ≤ i ∧ i < pos / 8 + 4
    · set k := i - pos / 8
      have hk : k < 4 := by omega
      have haddr : ADDR_MIDBUF + BitVec.ofNat 64 i = ptr + BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq; simp only [ptr, ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hbyte_k : s5.getByte (ptr + BitVec.ofNat 64 k) = s.getByte (ptr + BitVec.ofNat 64 k) ||| (w >>> (8 * k)).extractLsb' 0 8 := by
        interval_cases k
        · rw [hs5_ne _ (hptr_ne 0 3 (by decide) (by decide) (by decide)), hbyteSh2,
            hs4_ne _ (hptr_ne 0 2 (by decide) (by decide) (by decide)), hbyteSh1,
            hs3_ne _ (hptr_ne 0 1 (by decide) (by decide) (by decide)), hbyteSh0, hs2_b0, hbyte0]; simp
        · rw [hs5_ne _ (hptr_ne 1 3 (by decide) (by decide) (by decide)), hbyteSh2,
            hs4_ne _ (hptr_ne 1 2 (by decide) (by decide) (by decide)), hbyteSh1,
            hs3_b1, hbyteSh0, hs2_ne _ (hptr_ne 1 0 (by decide) (by decide) (by decide)), hbyte0]
        · rw [hs5_ne _ (hptr_ne 2 3 (by decide) (by decide) (by decide)), hbyteSh2,
            hs4_b2, hbyteSh1, hs3_ne _ (hptr_ne 2 1 (by decide) (by decide) (by decide)), hbyteSh0,
            hs2_ne _ (hptr_ne 2 0 (by decide) (by decide) (by decide)), hbyte0]
        · rw [hs5_b3, hbyteSh2, hs4_ne _ (hptr_ne 3 2 (by decide) (by decide) (by decide)), hbyteSh1,
            hs3_ne _ (hptr_ne 3 1 (by decide) (by decide) (by decide)), hbyteSh0,
            hs2_ne _ (hptr_ne 3 0 (by decide) (by decide) (by decide)), hbyte0]
      rw [haddr, hbyte_k, ← haddr, hmid i hi]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, Nat.zero_add,
        BitVec.getLsbD_ushiftRight, w, BitVec.getLsbD_shiftLeft, hbit_shift b hb]
      congr 1
      have hposEq : 8 * k + b = 8 * i + b - 8 * (pos / 8) := by omega
      by_cases h1 : pos ≤ 8 * i + b
      · by_cases h2 : 8 * i + b < pos + 24
        · have hshLe : ¬ (8 * k + b < sh) := by omega
          have hsub : 8 * k + b - sh = 8 * i + b - pos := by omega
          simp [h1, h2, hshLe, hsub, show 8 * k + b < 64 by omega]
        · have hshLe : ¬ (8 * k + b < sh) := by omega
          have hge24 : 8 * k + b - sh ≥ 24 := by omega
          simp [h1, h2, hshLe, show 8 * k + b < 64 by omega, hvalBit _ hge24]
      · have hshGt : 8 * k + b < sh := by omega
        simp [h1, hshGt]
    · have hne : ∀ k < 4, ADDR_MIDBUF + BitVec.ofNat 64 i ≠ ptr + BitVec.ofNat 64 k := fun k hk heq => by
        have := congrArg BitVec.toNat heq; simp only [ptr, ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
      rw [hs5_ne _ (hne 3 (by decide)), hbyteSh2, hs4_ne _ (hne 2 (by decide)), hbyteSh1,
        hs3_ne _ (hne 1 (by decide)), hbyteSh0, hs2_ne _ (hne 0 (by decide)), hbyte0, hmid i hi]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, BitVec.getLsbD_or, hbit_shift b hb]
      have hfalse : ¬ (pos ≤ 8 * i + b ∧ 8 * i + b < pos + 24) := by omega
      simp [hfalse]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro a ha; exact hbyte_out a ha
  · intro a ha
    have h0 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128) (by simp)
    have hneAlign : ∀ k < 4, a ≠ alignToDword (ptr + BitVec.ofNat 64 k) := fun k hk heq => by
      have h1 := congrArg BitVec.toNat heq
      rw [alignToDword_toNat] at h1
      simp only [ptr, ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h0; omega
    rw [MachineState.getMem_setPC, hs5_mne a (hneAlign 3 (by decide)), hmemSh2,
      hs4_mne a (hneAlign 2 (by decide)), hmemSh1,
      hs3_mne a (hneAlign 1 (by decide)), hmemSh0,
      hs2_mne a (hneAlign 0 (by decide)), hmem0]

/-! ============================================================================
    SECTION 6: `load_le_bytes` (`VF_CODE_load_le_bytes`, 12 insns)
    ============================================================================ -/

private def llbBlkSetup : List (BitVec 32) := VF_CODE_load_le_bytes.take 4
private def llbBlkAddr : List (BitVec 32) := (VF_CODE_load_le_bytes.drop 4).take 1
private def llbBlkPost : List (BitVec 32) := (VF_CODE_load_le_bytes.drop 6).take 5

shrincs_block llbSymSetup := symRun {} llbBlkSetup 0x1000#64 6
shrincs_block llbSymAddr := symRun {} llbBlkAddr 0x1000#64 3
shrincs_block llbSymPost := symRun {} llbBlkPost 0x1000#64 8

private theorem llbIndepSetup : allPcIndep llbBlkSetup = true := by decide
private theorem llbIndepAddr : allPcIndep llbBlkAddr = true := by decide
private theorem llbIndepPost : allPcIndep llbBlkPost = true := by decide
private theorem llbMemNilSetup : llbSymSetup.res.st.mem = [] := rfl
private theorem llbMemNilAddr : llbSymAddr.res.st.mem = [] := rfl
private theorem llbMemNilPost : llbSymPost.res.st.mem = [] := rfl

private theorem loadLeBytes_loop {image : Image} {base : Word}
    (hcode : CodeAt image base VF_CODE_load_le_bytes)
    (src : Word) (n : Nat) (hn1 : 1 ≤ n) (hn2 : n ≤ 8) (hsrc : src.toNat + n ≤ MEMORY_BYTES) :
    ∀ (rem i : Nat) (_hi : i + rem = n) (_hpos : 0 < rem) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 4) →
      s.getReg .x5 = src →
      s.getReg .x11 = BitVec.ofNat 64 n →
      s.getReg .x10 = BitVec.ofNat 64 (readBuffer s src.toNat i).toNat →
      s.getReg .x6 = BitVec.ofNat 64 (8 * i) →
      s.getReg .x7 = BitVec.ofNat 64 i →
      ∃ t,
        Steps image s (7 * rem) (7 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 11) ∧
        t.getReg .x10 = BitVec.ofNat 64 (readBuffer s src.toNat n).toNat ∧
        RegsPreserved [.x6, .x7, .x10, .x28, .x29] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h5 h11 h10 h6 h7
    have hi_lt : i < n := by omega
    have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) llbBlkAddr := by
      simpa [llbBlkAddr] using CodeAt.sub hcode 4 1 (by decide)
    have hstA := symRun_reloc llbSymAddr llbIndepAddr hsubA s hpc (by simp [Result.obligs, llbSymAddr.res, Oblig.all])
    set s1 := llbSymAddr.res.st.toState s (llbSymAddr.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs1, SymState.toState_pc]; simp only [llbSymAddr.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregA : RegsPreserved [.x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmemA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil llbMemNilAddr s _
    have hs1_28 : s1.getReg .x28 = src + BitVec.ofNat 64 i := by
      rw [hs1, SymState.toState_getReg]; simp only [llbSymAddr.res, RegFile.get, E.eval, BinOp.eval, h5, h7]
    have hsrc_lt : src.toNat + n < 2 ^ 64 := lt_of_le_of_lt hsrc (by decide)
    have haddr_eq : src + BitVec.ofNat 64 i = BitVec.ofNat 64 (src.toNat + i) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hfL : fetch image s1 = some (.base (.LBU .x29 .x28 0#12)) := by
      rw [CodeAt.fetch_at hcode 5 0x000e4e83#32 rfl s1 hs1_pc]; rfl
    have hvL : accessValid (s1.getReg .x28 + signExtend12 0#12) 1 = true := by
      rw [hs1_28, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, haddr_eq]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by omega)
    have hstL := Steps.of_lbu hfL hvL
    set s2 := (s1.setReg .x29 ((s1.getByte (s1.getReg .x28 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 6) := by change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) llbBlkPost := by
      simpa [llbBlkPost] using CodeAt.sub hcode 6 5 (by decide)
    have hstP := symRun_reloc llbSymPost llbIndepPost hsubP s2 hs2_pc (by simp [Result.obligs, llbSymPost.res, Oblig.all])
    set s3 := llbSymPost.res.st.toState s2 (llbSymPost.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with hs3
    have hregP : RegsPreserved [.x6, .x7, .x10, .x29] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemP : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil llbMemNilPost s2 _
    have hmem03 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hmemP]; exact hmemA a
    have hreg03 : RegsPreserved [.x6, .x7, .x10, .x28, .x29] s s3 := fun r hr => by
      have hr29 : r ≠ .x29 := fun h => hr (by subst h; decide)
      rw [hregP r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr29.symm,
        hregA r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (8 * i) := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregA .x6 (by decide), h6]
    have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 i := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregA .x7 (by decide), h7]
    have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 (readBuffer s src.toNat i).toNat := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregA .x10 (by decide), h10]
    have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 n := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregA .x11 (by decide), h11]
    have hs2_29 : s2.getReg .x29 = (s.getByte (BitVec.ofNat 64 (src.toNat + i))).zeroExtend 64 := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      have hb : s1.getByte (s1.getReg .x28 + signExtend12 0#12) = s.getByte (BitVec.ofNat 64 (src.toNat + i)) := by
        unfold MachineState.getByte; rw [hmemA, hs1_28, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, haddr_eq]
      rw [hb]
    have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 (readBuffer s src.toNat (i + 1)).toNat := by
      rw [hs3, SymState.toState_getReg]; simp only [llbSymPost.res, RegFile.get, E.eval, BinOp.eval,
        hs2_10, hs2_29, hs2_6]
      have hsh : (BitVec.ofNat 64 (8 * i)).toNat % 64 = 8 * i := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hsh]
      have hrb_lt : (readBuffer s src.toNat i).toNat < 2 ^ (8 * i) := (readBuffer s src.toNat i).isLt
      have hb_lt : (s.getByte (BitVec.ofNat 64 (src.toNat + i))).toNat < 2 ^ 8 := (s.getByte _).isLt
      have hzb : (s.getByte (BitVec.ofNat 64 (src.toNat + i))).zeroExtend 64 =
          BitVec.ofNat 64 (s.getByte (BitVec.ofNat 64 (src.toNat + i))).toNat := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hzb, bv_or_shift_eq_add hrb_lt (by omega)
        (by have h1 : (s.getByte (BitVec.ofNat 64 (src.toNat + i))).toNat * 2 ^ (8 * i) < 2 ^ 8 * 2 ^ (8 * i) :=
              Nat.mul_lt_mul_of_pos_right hb_lt (by positivity)
            have h2 : 2 ^ 8 * 2 ^ (8 * i) = 2 ^ (8 * (i + 1)) := by rw [← pow_add]; congr 1; omega
            have h3 : 2 ^ (8 * (i + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
            omega)]
      congr 1; rw [readBuffer_toNat, readBuffer_toNat, Finset.sum_range_succ]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 n) = decide (i + 1 < n) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hst03 : Steps image s 7 7 s3 :=
      Steps.of_eq ((hstA.trans hstL).trans hstP) (by simp [llbSymAddr.res, llbSymPost.res]) (by simp [llbSymAddr.res, llbSymPost.res])
    cases m with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 11) := by
        rw [hs3, SymState.toState_pc]; simp only [llbSymPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs2_7, hs2_11, hcmp, show ¬ (i + 1 < n) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hin : i + 1 = n := by omega
      refine ⟨s3, by simpa using hst03, hs3_pc, by rw [← hin]; exact hs3_10, hreg03, hmem03⟩
    | succ m' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 4) := by
        rw [hs3, SymState.toState_pc]; simp only [llbSymPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs2_7, hs2_11, hcmp, show i + 1 < n by omega, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hrb_eq : readBuffer s3 src.toNat (i + 1) = readBuffer s src.toNat (i + 1) := by
        apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hb : s3.getByte (BitVec.ofNat 64 (src.toNat + k)) = s.getByte (BitVec.ofNat 64 (src.toNat + k)) := by
          unfold MachineState.getByte; rw [hmem03]
        rw [hb]
      obtain ⟨t, hstT, htpc, ht10, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s3 hs3_pc (by rw [hreg03 .x5 (by decide), h5])
          (by rw [hreg03 .x11 (by decide), h11]) (by rw [hrb_eq]; exact hs3_10)
          (by rw [hs3, SymState.toState_getReg]; simp only [llbSymPost.res, RegFile.get, E.eval, BinOp.eval, hs2_6,
                show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega))
          (by rw [hs3, SymState.toState_getReg]; simp only [llbSymPost.res, RegFile.get, E.eval, BinOp.eval, hs2_7, bv_ofNat_add])
      have hrb_n : readBuffer s3 src.toNat n = readBuffer s src.toNat n := by
        apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hb : s3.getByte (BitVec.ofNat 64 (src.toNat + k)) = s.getByte (BitVec.ofNat 64 (src.toNat + k)) := by
          unfold MachineState.getByte; rw [hmem03]
        rw [hb]
      refine ⟨t, Steps.of_eq (hst03.trans hstT) (by omega) (by omega), htpc, by rw [← hrb_n]; exact ht10,
        hreg03.trans hregT (fun _ h => h) (fun _ h => h), fun a => (hmemT a).trans (hmem03 a)⟩

def loadLeBytesClob : List Reg := [.x5, .x6, .x7, .x10, .x28, .x29]

/-- Full specification of `load_le_bytes` (`VF_CODE_load_le_bytes`, 12 insns, `5 + 7*n` steps/cycles). -/
theorem loadLeBytes_spec {image : Image} {base : Word}
    (hcode : CodeAt image base VF_CODE_load_le_bytes) (s : MachineState) (hpc : s.pc = base)
    (src : Word) (n : Nat) (hn1 : 1 ≤ n) (hn2 : n ≤ 8) (hsrc : src.toNat + n ≤ MEMORY_BYTES)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t,
      Steps image s (5 + 7 * n) (5 + 7 * n) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (readBuffer s src.toNat n).toNat ∧
      RegsPreserved loadLeBytesClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubS : CodeAt image base llbBlkSetup := by simpa [llbBlkSetup] using CodeAt.sub hcode 0 4 (by decide)
  have hstS := symRun_reloc llbSymSetup llbIndepSetup hsubS s hpc (by simp [Result.obligs, llbSymSetup.res, Oblig.all])
  set s1 := llbSymSetup.res.st.toState s (llbSymSetup.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 4) := by
    rw [hs1, SymState.toState_pc]; simp only [llbSymSetup.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregS : RegsPreserved [.x5, .x6, .x7, .x10] s s1 := SymState.regsPreserved (by decide) s _
  have hmemS : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil llbMemNilSetup s _
  obtain ⟨s2, hstL, hs2_pc, hs2_10, hregL, hmemL⟩ :=
    loadLeBytes_loop hcode src n hn1 hn2 hsrc n 0 (by omega) (by omega) s1 hs1_pc
      (by rw [hs1, SymState.toState_getReg]; simp [llbSymSetup.res, RegFile.get, E.eval, BinOp.eval, h10])
      (by rw [hregS .x11 (by decide), h11])
      (by rw [readBuffer_toNat]; rw [hs1, SymState.toState_getReg]; simp [llbSymSetup.res, RegFile.get, E.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [llbSymSetup.res, RegFile.get, E.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [llbSymSetup.res, RegFile.get, E.eval])
  have hret := Steps.of_ret hcode 11 rfl s2 hs2_pc
  have hrb_eq : readBuffer s1 src.toNat n = readBuffer s src.toNat n := by
    apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hb : s1.getByte (BitVec.ofNat 64 (src.toNat + k)) = s.getByte (BitVec.ofNat 64 (src.toNat + k)) := by
      unfold MachineState.getByte; rw [hmemS]
    rw [hb]
  refine ⟨s2.setPC (s2.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((hstS.trans hstL).trans hret) (by simp [llbSymSetup.res]; omega) (by simp [llbSymSetup.res]; omega),
    ?_, ?_, ?_, ?_⟩
  · change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregL .x1 (by decide), hregS .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hs2_10, hrb_eq]
  · intro r hr
    rw [MachineState.getReg_setPC,
      hregL r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregS r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a; rw [MachineState.getMem_setPC, hmemL, hmemS]

/-! ============================================================================
    SECTION 7: `store_le_bytes` (`SG_CODE_store_le_bytes`, 7 insns)
    ============================================================================ -/

private def slbBlkSetup : List (BitVec 32) := SG_CODE_store_le_bytes.take 1
private def slbBlkAddr : List (BitVec 32) := (SG_CODE_store_le_bytes.drop 1).take 1
private def slbBlkPost : List (BitVec 32) := (SG_CODE_store_le_bytes.drop 3).take 3

shrincs_block slbSymSetup := symRun {} slbBlkSetup 0x1000#64 3
shrincs_block slbSymAddr := symRun {} slbBlkAddr 0x1000#64 3
shrincs_block slbSymPost := symRun {} slbBlkPost 0x1000#64 6

private theorem slbIndepSetup : allPcIndep slbBlkSetup = true := by decide
private theorem slbIndepAddr : allPcIndep slbBlkAddr = true := by decide
private theorem slbIndepPost : allPcIndep slbBlkPost = true := by decide
private theorem slbMemNilSetup : slbSymSetup.res.st.mem = [] := rfl
private theorem slbMemNilAddr : slbSymAddr.res.st.mem = [] := rfl
private theorem slbMemNilPost : slbSymPost.res.st.mem = [] := rfl

private theorem storeLeBytes_loop {image : Image} {base : Word}
    (hcode : CodeAt image base SG_CODE_store_le_bytes)
    (dst val : Word) (n : Nat) (hn1 : 1 ≤ n) (hn2 : n ≤ 8) (hdst : dst.toNat + n ≤ MEMORY_BYTES) :
    ∀ (rem i : Nat) (_hi : i + rem = n) (_hpos : 0 < rem) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 1) →
      s.getReg .x10 = dst →
      s.getReg .x11 = val >>> (8 * i) →
      s.getReg .x12 = BitVec.ofNat 64 n →
      s.getReg .x5 = BitVec.ofNat 64 i →
      ∃ t,
        Steps image s (5 * rem) (5 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 6) ∧
        (∀ j, i ≤ j → j < n → t.getByte (dst + BitVec.ofNat 64 j) = val.extractLsb' (8 * j) 8) ∧
        (∀ a : Word, (a.toNat < dst.toNat + i ∨ dst.toNat + n ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        (∀ a : Word, (a.toNat < (dst.toNat + i) / 8 * 8 ∨ (dst.toNat + n + 7) / 8 * 8 ≤ a.toNat) →
          t.getMem a = s.getMem a) ∧
        RegsPreserved [.x5, .x6, .x11] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h10 h11 h12 h5
    have hi_lt : i < n := by omega
    have hdst_lt : dst.toNat + n < 2 ^ 64 := lt_of_le_of_lt hdst (by decide)
    have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) slbBlkAddr := by
      simpa [slbBlkAddr] using CodeAt.sub hcode 1 1 (by decide)
    have hstA := symRun_reloc slbSymAddr slbIndepAddr hsubA s hpc (by simp [Result.obligs, slbSymAddr.res, Oblig.all])
    set s1 := slbSymAddr.res.st.toState s (slbSymAddr.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 2) := by
      rw [hs1, SymState.toState_pc]; simp only [slbSymAddr.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregA : RegsPreserved [.x6] s s1 := SymState.regsPreserved (by decide) s _
    have hmemA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil slbMemNilAddr s _
    have hs1_6 : s1.getReg .x6 = dst + BitVec.ofNat 64 i := by
      rw [hs1, SymState.toState_getReg]; simp only [slbSymAddr.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    have hs1_11 : s1.getReg .x11 = val >>> (8 * i) := by rw [hregA .x11 (by decide), h11]
    have haddr_toNat : (dst + BitVec.ofNat 64 i).toNat = dst.toNat + i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hfS : fetch image s1 = some (.base (.SB .x6 .x11 0#12)) := by
      rw [CodeAt.fetch_at hcode 2 0x00b30023#32 rfl s1 hs1_pc]; rfl
    have hvS : accessValid (s1.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [hs1_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [haddr_toNat]; omega) (by omega)
    have hstS := Steps.of_sb hfS hvS
    set s2 := (s1.setByte (s1.getReg .x6 + signExtend12 0#12) (BitVec.truncate 8 (s1.getReg .x11))).setPC (s1.pc + 4#64) with hs2
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 3) := by change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) slbBlkPost := by
      simpa [slbBlkPost] using CodeAt.sub hcode 3 3 (by decide)
    have hstP := symRun_reloc slbSymPost slbIndepPost hsubP s2 hs2_pc (by simp [Result.obligs, slbSymPost.res, Oblig.all])
    set s3 := slbSymPost.res.st.toState s2 (slbSymPost.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) with hs3
    have hregP : RegsPreserved [.x5, .x11] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemP : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil slbMemNilPost s2 _
    have hreg03 : RegsPreserved [.x5, .x6, .x11] s s3 := fun r hr => by
      rw [hregP r (fun hm => hr (reg_mem_of_subset rfl hm))]
      change s1.getReg r = _; rw [hregA r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs2_5 : s2.getReg .x5 = BitVec.ofNat 64 i := by change s1.getReg .x5 = _; rw [hregA .x5 (by decide), h5]
    have hs2_11 : s2.getReg .x11 = val >>> (8 * i) := by change s1.getReg .x11 = _; exact hs1_11
    have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 n := by change s1.getReg .x12 = _; rw [hregA .x12 (by decide), h12]
    have hs3_b : s3.getByte (dst + BitVec.ofNat 64 i) = val.extractLsb' (8 * i) 8 := by
      unfold MachineState.getByte; rw [hmemP]
      change (s1.setByte _ _).getByte _ = _
      rw [hs1_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_eq, hs1_11]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hb,
        show 8 * i + b < 64 by omega]
    have hs3_bne : ∀ a : Word, a ≠ dst + BitVec.ofNat 64 i → s3.getByte a = s.getByte a := fun a hne => by
      unfold MachineState.getByte; rw [hmemP]
      change (s1.setByte _ _).getByte a = s.getByte a
      rw [hs1_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_ne _ _ _ _ hne]
      unfold MachineState.getByte; rw [hmemA]
    have hs3_mne : ∀ a : Word, a ≠ alignToDword (dst + BitVec.ofNat 64 i) → s3.getMem a = s.getMem a := fun a hne => by
      rw [hmemP]; change (s1.setByte _ _).getMem a = _
      rw [hs1_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getMem_setByte_ne _ _ _ _ hne, hmemA]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 n) = decide (i + 1 < n) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hst03 : Steps image s 5 5 s3 :=
      Steps.of_eq ((hstA.trans hstS).trans hstP) (by simp [slbSymAddr.res, slbSymPost.res]) (by simp [slbSymAddr.res, slbSymPost.res])
    cases m with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 6) := by
        rw [hs3, SymState.toState_pc]; simp only [slbSymPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs2_5, hs2_12, hcmp, show ¬ (i + 1 < n) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨s3, by simpa using hst03, hs3_pc, ?_, ?_, ?_, hreg03⟩
      · intro j hj1 hj2; have hjEq : j = i := by omega
        rw [hjEq]; exact hs3_b
      · intro a ha; apply hs3_bne; intro heq
        have := congrArg BitVec.toNat heq; rw [haddr_toNat] at this; omega
      · intro a ha; apply hs3_mne; intro heq
        have := congrArg BitVec.toNat heq; rw [alignToDword_toNat, haddr_toNat] at this; omega
    | succ m' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 1) := by
        rw [hs3, SymState.toState_pc]; simp only [slbSymPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs2_5, hs2_12, hcmp, show i + 1 < n by omega, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, hstT, htpc, htb, htbout, htmout, hregT⟩ :=
        ih (i + 1) (by omega) (by omega) s3 hs3_pc (by rw [hreg03 .x10 (by decide), h10])
          (by rw [hs3, SymState.toState_getReg]; simp only [slbSymPost.res, RegFile.get, E.eval, BinOp.eval, hs2_11,
                show (8#64 : Word).toNat % 64 = 8 from rfl]
              apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.getLsbD_ushiftRight, show 8 * (i + 1) + b = 8 * i + (8 + b) by omega])
          (by rw [hreg03 .x12 (by decide), h12])
          (by rw [hs3, SymState.toState_getReg]; simp only [slbSymPost.res, RegFile.get, E.eval, BinOp.eval, hs2_5, bv_ofNat_add])
      refine ⟨t, Steps.of_eq (hst03.trans hstT) (by omega) (by omega), htpc, ?_, ?_, ?_,
        hreg03.trans hregT (fun _ h => h) (fun _ h => h)⟩
      · intro j hj1 hj2
        by_cases hgt : i + 1 ≤ j
        · exact htb j hgt hj2
        · have hjeq : j = i := by omega
          rw [hjeq, htbout _ (by left; rw [haddr_toNat]; omega)]; exact hs3_b
      · intro a ha
        rw [htbout a (by omega)]
        exact hs3_bne a (fun heq => by have := congrArg BitVec.toNat heq; rw [haddr_toNat] at this; omega)
      · intro a ha
        rw [htmout a (by omega)]
        exact hs3_mne a (fun heq => by have := congrArg BitVec.toNat heq; rw [alignToDword_toNat, haddr_toNat] at this; omega)

def storeLeBytesClob : List Reg := [.x5, .x6, .x11]

/-- Full specification of `store_le_bytes` (`SG_CODE_store_le_bytes`, 7 insns, `2 + 5*n` steps/cycles). -/
theorem storeLeBytes_spec {image : Image} {base : Word}
    (hcode : CodeAt image base SG_CODE_store_le_bytes) (s : MachineState) (hpc : s.pc = base)
    (dst val : Word) (n : Nat) (hn1 : 1 ≤ n) (hn2 : n ≤ 8) (hdst : dst.toNat + n ≤ MEMORY_BYTES)
    (h10 : s.getReg .x10 = dst) (h11 : s.getReg .x11 = val) (h12 : s.getReg .x12 = BitVec.ofNat 64 n) :
    ∃ t,
      Steps image s (2 + 5 * n) (2 + 5 * n) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ j < n, t.getByte (dst + BitVec.ofNat 64 j) = val.extractLsb' (8 * j) 8) ∧
      (∀ a : Word, (a.toNat < dst.toNat ∨ dst.toNat + n ≤ a.toNat) → t.getByte a = s.getByte a) ∧
      MemEqOutside [(dst.toNat / 8 * 8, (dst.toNat + n + 7) / 8 * 8)] s t ∧
      RegsPreserved storeLeBytesClob s t := by
  have hsubS : CodeAt image base slbBlkSetup := by simpa [slbBlkSetup] using CodeAt.sub hcode 0 1 (by decide)
  have hstS := symRun_reloc slbSymSetup slbIndepSetup hsubS s hpc (by simp [Result.obligs, slbSymSetup.res, Oblig.all])
  set s1 := slbSymSetup.res.st.toState s (slbSymSetup.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1, SymState.toState_pc]; simp only [slbSymSetup.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregS : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
  have hmemS : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil slbMemNilSetup s _
  obtain ⟨s2, hstL, hs2_pc, hs2_b, hs2_bout, hs2_mout, hregL⟩ :=
    storeLeBytes_loop hcode dst val n hn1 hn2 hdst n 0 (by omega) (by omega) s1 hs1_pc
      (by rw [hregS .x10 (by decide), h10]) (by rw [hregS .x11 (by decide), h11]; simp)
      (by rw [hregS .x12 (by decide), h12])
      (by rw [hs1, SymState.toState_getReg]; simp [slbSymSetup.res, RegFile.get, E.eval])
  have hret := Steps.of_ret hcode 6 rfl s2 hs2_pc
  refine ⟨s2.setPC (s2.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((hstS.trans hstL).trans hret) (by simp [slbSymSetup.res]; omega) (by simp [slbSymSetup.res]; omega),
    ?_, fun j hj => hs2_b j (Nat.zero_le _) hj, ?_, ?_, ?_⟩
  · change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregL .x1 (by decide), hregS .x1 (by decide)]
  · intro a ha; change s2.getByte a = _; rw [hs2_bout a (by simpa using ha)]; unfold MachineState.getByte; rw [hmemS]
  · intro a ha; rw [MachineState.getMem_setPC]
    have h0 := ha (dst.toNat / 8 * 8, (dst.toNat + n + 7) / 8 * 8) (by simp)
    rw [hs2_mout a (by simpa using h0), hmemS]
  · intro r hr
    rw [MachineState.getReg_setPC, hregL r hr, hregS r (fun hm => hr (reg_mem_of_subset rfl hm))]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
