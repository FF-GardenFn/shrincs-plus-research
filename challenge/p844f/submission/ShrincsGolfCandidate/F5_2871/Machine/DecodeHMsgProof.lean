import ShrincsGolfCandidate.F5_2871.Machine.UnrankProof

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
    SECTION 4: `decode_hmsg` (`CODE_decode_hmsg`, 119 insns)
    ============================================================================ -/

/-- Decoded `HMsgDecoded` state in RAM (`0x1100..0x1500`). -/
def DecodedInMem (s : MachineState) (d : HMsgDecoded) : Prop :=
  s.getMem ADDR_POS = BitVec.ofNat 64 d.pos.val ∧
  s.getMem ADDR_UINIT = BitVec.ofNat 64 d.uInit.val ∧
  (∀ r : Fin 11, s.getMem (ADDR_EDGES + BitVec.ofNat 64 (8 * r.val)) = BitVec.ofNat 64 (d.edges11 r).val) ∧
  s.getMem (ADDR_EDGES + 88#64) = BitVec.ofNat 64 d.edge11.val ∧
  (∀ ri : Fin 12, s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * ri.val)) = BitVec.ofNat 64 (bgsOwner d ri).addr) ∧
  (∀ j : Fin 4, s.getMem (ADDR_DIGS + BitVec.ofNat 64 (8 * j.val)) = BitVec.ofNat 64 (r0Digit d.rk0 j)) ∧
  (∀ (ri : Fin 12) (_h0 : ri.val ≠ 0) (_h5 : ri.val ≠ 5) (_h11 : ri.val ≠ 11) (j : Fin 4),
    s.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * ri.val + 8 * j.val)) =
      BitVec.ofNat 64 (rglDigit (d.rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; have := ri.isLt; split <;> omega⟩) j)) ∧
  (∀ j : Fin 5, s.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * 5 + 8 * j.val)) = BitVec.ofNat 64 (rgDigit d.rkG5 j)) ∧
  (∀ j : Fin 4, s.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * 11 + 8 * j.val)) = BitVec.ofNat 64 (rlDigit d.rkL j))

theorem DecodedInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {d : HMsgDecoded} (hd : DecodedInMem s d) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ 0x1100 ∨ 0x1500 ≤ rng.1) : DecodedInMem t d := by
  have hget : ∀ a : Word, 0x1100 ≤ a.toNat → a.toNat < 0x1500 → t.getMem a = s.getMem a := fun a h1 h2 =>
    hm a (fun rng hrng => by rcases hdisj rng hrng with h | h <;> omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hget _ (by decide) (by decide)]; exact hd.1
  · rw [hget _ (by decide) (by decide)]; exact hd.2.1
  · intro r; rw [hget _ (by simp [ADDR_EDGES, BitVec.toNat_add]; omega)
      (by have := r.isLt; simp [ADDR_EDGES, BitVec.toNat_add]; omega)]; exact hd.2.2.1 r
  · rw [hget _ (by decide) (by decide)]; exact hd.2.2.2.1
  · intro ri; rw [hget _ (by simp [ADDR_OWNERS, BitVec.toNat_add]; omega)
      (by have := ri.isLt; simp [ADDR_OWNERS, BitVec.toNat_add]; omega)]; exact hd.2.2.2.2.1 ri
  · intro j; rw [hget _ (by simp [ADDR_DIGS, BitVec.toNat_add]; omega)
      (by have := j.isLt; simp [ADDR_DIGS, BitVec.toNat_add]; omega)]; exact hd.2.2.2.2.2.1 j
  · intro ri h0 h5 h11 j; rw [hget _ (by simp [ADDR_DIGS, BitVec.toNat_add]; omega)
      (by have := ri.isLt; have := j.isLt; simp [ADDR_DIGS, BitVec.toNat_add]; omega)]
    exact hd.2.2.2.2.2.2.1 ri h0 h5 h11 j
  · intro j; rw [hget _ (by simp [ADDR_DIGS, BitVec.toNat_add]; omega)
      (by have := j.isLt; simp [ADDR_DIGS, BitVec.toNat_add]; omega)]; exact hd.2.2.2.2.2.2.2.1 j
  · intro j; rw [hget _ (by simp [ADDR_DIGS, BitVec.toNat_add]; omega)
      (by have := j.isLt; simp [ADDR_DIGS, BitVec.toNat_add]; omega)]; exact hd.2.2.2.2.2.2.2.2 j

private def decBlkPro0 : List (BitVec 32) := CODE_decode_hmsg.take 7
private def decBlkPro1 : List (BitVec 32) := (CODE_decode_hmsg.drop 7).take 19
private def decBlkEdge : List (BitVec 32) := (CODE_decode_hmsg.drop 26).take 12
private def decBlkW2Store : List (BitVec 32) := (CODE_decode_hmsg.drop 38).take 2
private def decBlkW2Calc : List (BitVec 32) := (CODE_decode_hmsg.drop 40).take 11
private def decBlkHiInit : List (BitVec 32) := (CODE_decode_hmsg.drop 52).take 2
private def decBlkGlPre : List (BitVec 32) := (CODE_decode_hmsg.drop 54).take 8
private def decBlkGlPost : List (BitVec 32) := (CODE_decode_hmsg.drop 63).take 2
private def decBlkMidInit : List (BitVec 32) := (CODE_decode_hmsg.drop 65).take 2
private def decBlkW3Init : List (BitVec 32) := (CODE_decode_hmsg.drop 78).take 9
private def decBlkG5Pre : List (BitVec 32) := (CODE_decode_hmsg.drop 98).take 6
private def decBlkLPre : List (BitVec 32) := (CODE_decode_hmsg.drop 105).take 5
private def decBlkEp : List (BitVec 32) := (CODE_decode_hmsg.drop 111).take 7

shrincs_block decSymPro0 := symRun {} decBlkPro0 0x1000#64 10
shrincs_block decSymPro1 := symRun {} decBlkPro1 0x1000#64 24
shrincs_block decSymEdge := symRun {} decBlkEdge 0x1000#64 16
shrincs_block decSymW2Store := symRun {} decBlkW2Store 0x1000#64 4
shrincs_block decSymW2Calc := symRun {} decBlkW2Calc 0x1000#64 16
shrincs_block decSymHiInit := symRun {} decBlkHiInit 0x1000#64 4
shrincs_block decSymGlPre := symRun {} decBlkGlPre 0x1000#64 12
shrincs_block decSymGlPost := symRun {} decBlkGlPost 0x1000#64 4
shrincs_block decSymMidInit := symRun {} decBlkMidInit 0x1000#64 4
shrincs_block decSymW3Init := symRun {} decBlkW3Init 0x1000#64 12
shrincs_block decSymG5Pre := symRun {} decBlkG5Pre 0x1000#64 10
shrincs_block decSymLPre := symRun {} decBlkLPre 0x1000#64 8
shrincs_block decSymEp := symRun {} decBlkEp 0x1000#64 10

private theorem decIndepPro0 : allPcIndep decBlkPro0 = true := by decide
private theorem decIndepPro1 : allPcIndep decBlkPro1 = true := by decide
private theorem decIndepEdge : allPcIndep decBlkEdge = true := by decide
private theorem decIndepW2Store : allPcIndep decBlkW2Store = true := by decide
private theorem decIndepW2Calc : allPcIndep decBlkW2Calc = true := by decide
private theorem decIndepHiInit : allPcIndep decBlkHiInit = true := by decide
private theorem decIndepGlPre : allPcIndep decBlkGlPre = true := by decide
private theorem decIndepGlPost : allPcIndep decBlkGlPost = true := by decide
private theorem decIndepMidInit : allPcIndep decBlkMidInit = true := by decide
private theorem decIndepW3Init : allPcIndep decBlkW3Init = true := by decide
private theorem decIndepG5Pre : allPcIndep decBlkG5Pre = true := by decide
private theorem decIndepLPre : allPcIndep decBlkLPre = true := by decide
private theorem decIndepEp : allPcIndep decBlkEp = true := by decide

private theorem decMemNilW2Calc : decSymW2Calc.res.st.mem = [] := rfl

private theorem decMemNilHiInit : decSymHiInit.res.st.mem = [] := rfl
private theorem decMemNilGlPre : decSymGlPre.res.st.mem = [] := rfl
private theorem decMemNilGlPost : decSymGlPost.res.st.mem = [] := rfl
private theorem decMemNilMidInit : decSymMidInit.res.st.mem = [] := rfl
private theorem decMemNilW3Init : decSymW3Init.res.st.mem = [] := rfl
private theorem decMemNilG5Pre : decSymG5Pre.res.st.mem = [] := rfl
private theorem decMemNilLPre : decSymLPre.res.st.mem = [] := rfl
private theorem decMemNilEp : decSymEp.res.st.mem = [] := rfl

private theorem decGlMidCodeEq : (CODE_decode_hmsg.drop 67).take 8 = decBlkGlPre := by decide
private theorem decGlMidPostEq : (CODE_decode_hmsg.drop 76).take 2 = decBlkGlPost := by decide
private theorem decGlLoCodeEq : (CODE_decode_hmsg.drop 87).take 8 = decBlkGlPre := by decide
private theorem decGlLoPostEq : (CODE_decode_hmsg.drop 96).take 2 = decBlkGlPost := by decide

def decodeHMsgClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]

private theorem dec_edges_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_decode_hmsg) (d : HMsgDecoded) (w1 : Word)
    (he : ∀ r : Fin 11, (d.edges11 r).val = (w1.toNat / 2 ^ (4 * r.val)) % 16) :
    ∀ (rem r : Nat) (_hr : r + rem = 11) (_hpos : 0 < rem) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 26) →
      s.getReg .x6 = w1 >>> (4 * r) →
      s.getReg .x28 = BitVec.ofNat 64 (bgsOwner d ⟨r, by unfold BGS_ROUNDS; omega⟩).addr →
      s.getReg .x29 = ADDR_EDGES →
      s.getReg .x30 = ADDR_OWNERS →
      s.getReg .x31 = BitVec.ofNat 64 r →
      s.getReg .x10 = 11#64 →
      ∃ t,
        Steps image s (12 * rem) (12 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 38) ∧
        t.getReg .x6 = w1 >>> 44 ∧
        t.getReg .x29 = ADDR_EDGES ∧
        (∀ (k : Nat) (_hk1 : r ≤ k) (hk2 : k < 11),
          t.getMem (ADDR_EDGES + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (d.edges11 ⟨k, hk2⟩).val ∧
          t.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * (k + 1))) =
            BitVec.ofNat 64 (bgsOwner d ⟨k + 1, by unfold BGS_ROUNDS; omega⟩).addr) ∧
        RegsPreserved [.x6, .x11, .x12, .x13, .x28, .x31] s t ∧
        MemEqOutside [(ADDR_EDGES.toNat + 8 * r, ADDR_EDGES.toNat + 88),
                      (ADDR_OWNERS.toNat + 8 * (r + 1), ADDR_OWNERS.toNat + 96)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ m ih =>
    intro r hr _ s hpc h6 h28 h29 h30 h31 h10
    have hsubE : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) decBlkEdge := by
      simpa [decBlkEdge] using CodeAt.sub hcode 26 12 (by decide)
    have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
    have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
    have heAddr : ADDR_EDGES + (BitVec.ofNat 64 r <<< 3) = ADDR_EDGES + BitVec.ofNat 64 (8 * r) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [bv_shl_ofNat_toNat r 3 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega)]; ring
    have heAddr' : (BitVec.ofNat 64 r <<< 3) + ADDR_EDGES = ADDR_EDGES + BitVec.ofNat 64 (8 * r) := by
      rw [BitVec.add_comm]; exact heAddr
    have hoAddr : ADDR_OWNERS + (BitVec.ofNat 64 r <<< 3) + 8#64 = ADDR_OWNERS + BitVec.ofNat 64 (8 * (r + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
        bv_shl_ofNat_toNat r 3 (by decide) (by omega)]
      simp only [ADDR_OWNERS, BitVec.toNat_ofNat]; omega
    have hoAddr' : (BitVec.ofNat 64 r <<< 3) + (ADDR_OWNERS + 8#64) = ADDR_OWNERS + BitVec.ofNat 64 (8 * (r + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat r 3 (by decide) (by omega)]
      simp only [ADDR_OWNERS, BitVec.toNat_ofNat]; omega
    have hoblE : decSymEdge.res.obligs s := by
      simp only [Result.obligs, decSymEdge.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        h29, h30, h31, hsh3, BitVec.add_zero, heAddr, heAddr', hoAddr, hoAddr', and_true, true_and]
      refine ⟨?_, ?_⟩ <;> apply accessValid_of_nat <;>
        (simp only [ADDR_EDGES, ADDR_OWNERS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstE := symRun_reloc decSymEdge decIndepEdge hsubE s hpc hoblE
    set s1 := decSymEdge.res.st.toState s (decSymEdge.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 26)) - 0x1000#64)) with hs1
    have hregE : RegsPreserved [.x6, .x11, .x12, .x13, .x28, .x31] s s1 := SymState.regsPreserved (by decide) s _
    have hmemE_out : MemEqOutside [(ADDR_EDGES.toNat + 8 * r, ADDR_EDGES.toNat + 8 * (r + 1)),
                                   (ADDR_OWNERS.toNat + 8 * (r + 1), ADDR_OWNERS.toNat + 8 * (r + 2))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_EDGES.toNat + 8 * r, ADDR_EDGES.toNat + 8 * (r + 1)) (by simp)
      have h1 := ha (ADDR_OWNERS.toNat + 8 * (r + 1), ADDR_OWNERS.toNat + 8 * (r + 2)) (by simp)
      simp only [decSymEdge.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, h29, h30, h31, hsh3, BitVec.add_zero,
          heAddr, heAddr', hoAddr, hoAddr'] at heq
         have := congrArg BitVec.toNat heq
         simp only [ADDR_EDGES, ADDR_OWNERS, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 h1 this; omega)
    have hneEO : ADDR_EDGES + BitVec.ofNat 64 (8 * r) ≠ ADDR_OWNERS + BitVec.ofNat 64 (8 * (r + 1)) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [ADDR_EDGES, ADDR_OWNERS, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    have hedgeVal : (w1 >>> (4 * r)) &&& 15#64 = BitVec.ofNat 64 (d.edges11 ⟨r, by omega⟩).val := by
      apply BitVec.eq_of_toNat_eq
      rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, bv_and_mask_toNat _ 4 (by decide),
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 4 = 16 from rfl, ← he ⟨r, by omega⟩,
        bv_ofNat_toNat_of_lt (by have := (d.edges11 ⟨r, by omega⟩).isLt; omega)]
    have hnextOw : (((BitVec.ofNat 64 (bgsOwner d ⟨r, by unfold BGS_ROUNDS; omega⟩).addr &&& 15#64) <<< 4) |||
        ((w1 >>> (4 * r)) &&& 15#64)) =
        BitVec.ofNat 64 (bgsOwner d ⟨r + 1, by unfold BGS_ROUNDS; omega⟩).addr := by
      rw [hedgeVal, bgsOwner_succ d ⟨r, by omega⟩, Owner.shift_addr]
      have how_lt : (bgsOwner d ⟨r, by unfold BGS_ROUNDS; omega⟩).addr < 256 := Owner.addr_lt _
      have hmask : BitVec.ofNat 64 (bgsOwner d ⟨r, by unfold BGS_ROUNDS; omega⟩).addr &&& 15#64 =
          BitVec.ofNat 64 ((bgsOwner d ⟨r, by unfold BGS_ROUNDS; omega⟩).addr % 16) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, bv_and_mask_toNat _ 4 (by decide),
          bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; rfl
      rw [hmask, BitVec.or_comm, bv_or_shift_eq_add (d.edges11 ⟨r, by omega⟩).isLt (by decide) (by omega)]
      congr 1; ring
    have hs1_edge : s1.getMem (ADDR_EDGES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (d.edges11 ⟨r, by omega⟩).val := by
      rw [hs1, SymState.toState_getMem]; simp only [decSymEdge.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h6, h29, h30, h31, hsh3, BitVec.add_zero, heAddr, heAddr', hoAddr, hoAddr',
        if_neg hneEO, ↓reduceIte, hedgeVal]
    have hs1_ow : s1.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * (r + 1))) =
        BitVec.ofNat 64 (bgsOwner d ⟨r + 1, by unfold BGS_ROUNDS; omega⟩).addr := by
      rw [hs1, SymState.toState_getMem]; simp only [decSymEdge.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h6, h28, h29, h30, h31, hsh3, hsh4, BitVec.add_zero, heAddr, heAddr', hoAddr, hoAddr',
        ↓reduceIte, hnextOw]
    have hs1_6 : s1.getReg .x6 = w1 >>> (4 * (r + 1)) := by
      rw [hs1, SymState.toState_getReg]; simp only [decSymEdge.res, RegFile.get, E.eval, BinOp.eval, h6, hsh4]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (bgsOwner d ⟨r + 1, by unfold BGS_ROUNDS; omega⟩).addr := by
      rw [hs1, SymState.toState_getReg]; simp only [decSymEdge.res, RegFile.get, E.eval, BinOp.eval,
        h6, h28, hsh4, hnextOw]
    have hs1_31 : s1.getReg .x31 = BitVec.ofNat 64 (r + 1) := by
      rw [hs1, SymState.toState_getReg]; simp only [decSymEdge.res, RegFile.get, E.eval, BinOp.eval, h31]
      exact bv_ofNat_add r 1
    have hcmp : (BitVec.ofNat 64 r + 1#64).ult 11#64 = decide (r + 1 < 11) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    cases m with
    | zero =>
      have hr10 : r = 10 := by omega
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 38) := by
        simp only [hs1, SymState.toState_pc, decSymEdge.res, E.eval, BinOp.eval, CmpOp.eval,
          h31, h10, hcmp, show ¬ (r + 1 < 11) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨s1, Steps.of_eq hstE (by decide) (by decide), hs1_pc,
        by simpa [hr10] using hs1_6, by rw [hregE .x29 (by decide), h29], ?_, hregE, ?_⟩
      · intro k hk1 hk2
        have hkr : k = r := by omega
        subst hkr; exact ⟨hs1_edge, hs1_ow⟩
      · exact hmemE_out.mono (fun a ha rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · have h0 := ha (ADDR_EDGES.toNat + 8 * r, ADDR_EDGES.toNat + 88) (by simp); omega
          · have h1 := ha (ADDR_OWNERS.toNat + 8 * (r + 1), ADDR_OWNERS.toNat + 96) (by simp); omega)
    | succ m' =>
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 26) := by
        simp only [hs1, SymState.toState_pc, decSymEdge.res, E.eval, BinOp.eval, CmpOp.eval,
          h31, h10, hcmp, show r + 1 < 11 by omega, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, hstT, htpc, ht6, ht29, htmem, hreg1T, hmem1T⟩ :=
        ih (r + 1) (by omega) (by omega) s1 hs1_pc hs1_6 hs1_28
          (by rw [hregE .x29 (by decide), h29]) (by rw [hregE .x30 (by decide), h30])
          hs1_31 (by rw [hregE .x10 (by decide), h10])
      refine ⟨t, Steps.of_eq (hstE.trans hstT) (by simp [decSymEdge.res]; omega)
          (by simp [decSymEdge.res]; omega), htpc, ht6, ht29, ?_,
        hregE.trans hreg1T (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hkr : k = r
        · subst hkr
          refine ⟨?_, ?_⟩
          · rw [hmem1T _ (fun rng hrng => by
              simp at hrng; rcases hrng with rfl | rfl <;>
                (simp only [ADDR_EDGES, ADDR_OWNERS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
            exact hs1_edge
          · rw [hmem1T _ (fun rng hrng => by
              simp at hrng; rcases hrng with rfl | rfl <;>
                (simp only [ADDR_EDGES, ADDR_OWNERS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
            exact hs1_ow
        · exact htmem k (by omega) hk2
      · refine (hmemE_out.mono ?_).trans (hmem1T.mono ?_)
        · intro a ha rng hrng
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl
          · have h0 := ha (ADDR_EDGES.toNat + 8 * r, ADDR_EDGES.toNat + 88) (by simp); omega
          · have h1 := ha (ADDR_OWNERS.toNat + 8 * (r + 1), ADDR_OWNERS.toNat + 96) (by simp); omega
        · intro a ha rng hrng
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl
          · have h0 := ha (ADDR_EDGES.toNat + 8 * r, ADDR_EDGES.toNat + 88) (by simp); omega
          · have h1 := ha (ADDR_OWNERS.toNat + 8 * (r + 1), ADDR_OWNERS.toNat + 96) (by simp); omega

/-- Generic guardless unrank loop helper for the three identical loops in `CODE_decode_hmsg`
    (starting at indices 54, 67, and 87, with `jal` target `base - 0xd0#64`). -/
private theorem dec_gl_loop {image : Image} {base : Word}
    (hcodeU : CodeAt image (base - 0xd0#64) CODE_unrank_shape)
    (hcodeD : CodeAt image base CODE_decode_hmsg)
    (loopIdx : Nat) (hpreEq : (CODE_decode_hmsg.drop loopIdx).take 8 = decBlkGlPre)
    (hpostEq : (CODE_decode_hmsg.drop (loopIdx + 9)).take 2 = decBlkGlPost)
    (jalImm : BitVec 21) (jalWord : BitVec 32)
    (hjalAt : CODE_decode_hmsg[loopIdx + 8]? = some jalWord)
    (hjalDec : decodeInstruction jalWord = some (.base (.JAL .x1 jalImm)))
    (hjalTgt : (base + BitVec.ofNat 64 (4 * (loopIdx + 8))) + signExtend21 jalImm = base - 0xd0#64)
    (hiEnd : Nat) (hhiEnd : hiEnd ≤ 11) :
    ∀ (rem ri val : Nat) (_hri : ri + rem = hiEnd) (_hpos : 0 < rem) (_hval : val < 2 ^ 64)
      (s : MachineState),
      RodataAt s →
      s.pc = base + BitVec.ofNat 64 (4 * loopIdx) →
      s.getReg .x8 = BitVec.ofNat 64 val →
      s.getReg .x9 = BitVec.ofNat 64 ri →
      s.getReg .x18 = BitVec.ofNat 64 hiEnd →
      ∃ st cyc t,
        st ≤ rem * 440 ∧ cyc ≤ rem * 460 ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (loopIdx + 11)) ∧
        t.getReg .x8 = BitVec.ofNat 64 (val / BGS_NGL ^ rem) ∧
        (∀ i : Nat, i < rem → ∀ j : Fin 4,
          t.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * (ri + i) + 8 * j.val)) =
            BitVec.ofNat 64 (rglDigit ⟨(val / BGS_NGL ^ i) % BGS_NGL, Nat.mod_lt _ (by decide)⟩ j)) ∧
        RegsPreserved (.x1 :: .x8 :: .x9 :: decodeHMsgClob) s t ∧
        MemEqOutside [(ADDR_DIGS.toNat + 64 * ri, ADDR_DIGS.toNat + 64 * hiEnd)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ m ih =>
    intro ri val hri _ hval s hro hpc h8 h9 h18
    have hlenD : CODE_decode_hmsg.length = 119 := rfl
    have hlenPre : loopIdx + 8 ≤ CODE_decode_hmsg.length := by
      have := congrArg List.length hpreEq; simp only [List.length_take, List.length_drop] at this
      have hd8 : decBlkGlPre.length = 8 := rfl; rw [hd8] at this; omega
    have hlenPost : (loopIdx + 9) + 2 ≤ CODE_decode_hmsg.length := by
      have := congrArg List.length hpostEq; simp only [List.length_take, List.length_drop] at this
      have hd2 : decBlkGlPost.length = 2 := rfl; rw [hd2] at this; omega
    have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * loopIdx)) decBlkGlPre := by
      simpa [hpreEq] using CodeAt.sub hcodeD loopIdx 8 hlenPre
    have hstPre := symRun_reloc decSymGlPre decIndepGlPre hsubPre s hpc
      (by simp [Result.obligs, decSymGlPre.res, Oblig.all])
    set s1 := decSymGlPre.res.st.toState s (decSymGlPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * loopIdx)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * (loopIdx + 8)) := by
      simp only [hs1, SymState.toState_pc, decSymGlPre.res, E.eval]
      exact bv_reloc_off base _ _ _ (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
    have hregPre : RegsPreserved [.x7, .x8, .x10, .x11, .x12, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil decMemNilGlPre s _
    have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
    have hdigsAddr : (BitVec.ofNat 64 ri <<< 6) + 0x1200#64 = ADDR_DIGS + BitVec.ofNat 64 (64 * ri) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat ri 6 (by decide) (by omega)]
      simp only [ADDR_DIGS, BitVec.toNat_ofNat]; omega
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 (val / BGS_NGL) := by
      rw [hs1, SymState.toState_getReg]; simp only [decSymGlPre.res, RegFile.get, E.eval, BinOp.eval, h8]
      exact rv64_divu_ofNat val BGS_NGL hval (by decide) (by decide)
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (⟨1, by decide⟩ : Fin 4).val := by
      simp [hs1, decSymGlPre.res, RegFile.get, E.eval]
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (val % BGS_NGL) := by
      rw [hs1, SymState.toState_getReg]; simp only [decSymGlPre.res, RegFile.get, E.eval, BinOp.eval, h8]
      exact rv64_remu_ofNat val BGS_NGL hval (by decide) (by decide)
    have hs1_12 : s1.getReg .x12 = ADDR_DIGS + BitVec.ofNat 64 (64 * ri) := by
      rw [hs1, SymState.toState_getReg]; simp only [decSymGlPre.res, RegFile.get, E.eval, BinOp.eval,
        h9, hsh6, hdigsAddr]
    -- [loopIdx+8]: `jal ra, unrank_shape`
    have hfJal : fetch image s1 = some (.base (.JAL .x1 jalImm)) := by
      rw [CodeAt.fetch_at hcodeD (loopIdx + 8) jalWord hjalAt s1 hs1_pc, hjalDec]
    have hstJal := Steps.of_jal_ra hfJal
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 jalImm) with hs2
    have hs2_pc : s2.pc = base - 0xd0#64 := by
      change s1.pc + signExtend21 jalImm = _; rw [hs1_pc, hjalTgt]
    have hs2_ra : s2.getReg .x1 = base + BitVec.ofNat 64 (4 * (loopIdx + 9)) := by
      rw [hs2, jal_getReg_x1, hs1_pc, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hret_ra : s2.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * (loopIdx + 9)) := by
      rw [hs2_ra]
      apply BitVec.eq_of_toNat_eq
      have hbase_al := hcodeD.2.1; have hbase_hi := hcodeD.2.2.1
      have hlo : (base + BitVec.ofNat 64 (4 * (loopIdx + 9))).toNat % 2 = 0 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have h1 : 4 * (loopIdx + 9) < 2 ^ 64 := by omega
        have hsum : base.toNat + 4 * (loopIdx + 9) < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hsum]; omega
      have hmask : (~~~1#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 2) := rfl
      have hbit0 : ((base + BitVec.ofNat 64 (4 * (loopIdx + 9))) &&& ~~~1#64) =
          base + BitVec.ofNat 64 (4 * (loopIdx + 9)) := by
        apply BitVec.eq_of_getLsbD_eq; intro idx hidx
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hidx, decide_true, Bool.true_and]
        cases idx with
        | zero =>
          simp only [Nat.testBit_zero, Nat.one_mod, decide_true, Bool.not_true, Bool.and_false]
          rw [BitVec.getLsbD, Nat.testBit_zero, hlo]; rfl
        | succ k' =>
          have h0 : Nat.testBit 1 (k' + 1) = false := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by
              have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos k'); simp at this; omega)]; rfl
          simp [h0]
      rw [hbit0]
    obtain ⟨stU, s3, hstU_le, hstU, hs3_pc, hs3_mem, hregU, hmemU⟩ :=
      unrankShape_spec hcodeU s2 (rodataAt_of_memEq hro (fun a => by rw [hs2, jal_getMem, hmemPre a])) hs2_pc
        ⟨1, by decide⟩ (val % BGS_NGL) (lt_trans (Nat.mod_lt val (by decide : 0 < BGS_NGL)) (by decide))
        (ADDR_DIGS + BitVec.ofNat 64 (64 * ri))
        (by simp only [ADDR_DIGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by simp only [ADDR_DIGS, DATA_BASE, shapeLen, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1_10])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1_11])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1_12])
    rw [hret_ra] at hs3_pc
    -- [loopIdx+9..loopIdx+10]: `s1 += 1; bltu s1, s2, -40`
    have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * (loopIdx + 9))) decBlkGlPost := by
      simpa [hpostEq] using CodeAt.sub hcodeD (loopIdx + 9) 2 hlenPost
    have hstPost := symRun_reloc decSymGlPost decIndepGlPost hsubPost s3 hs3_pc
      (by simp [Result.obligs, decSymGlPost.res, Oblig.all])
    set s4 := decSymGlPost.res.st.toState s3 (decSymGlPost.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * (loopIdx + 9))) - 0x1000#64)) with hs4
    have hregPost : RegsPreserved [.x9] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemPost : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil decMemNilGlPost s3 _
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (val / BGS_NGL) := by
      rw [hregU .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hs1_8]
    have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 ri := by
      rw [hregU .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x9 (by decide), h9]
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 hiEnd := by
      rw [hregU .x18 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x18 (by decide), h18]
    have hreg04 : RegsPreserved (.x1 :: .x8 :: .x9 :: decodeHMsgClob) s s4 := fun r hr => by
      have hne1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregPost r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregU r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs2, jal_getReg_ne _ _ _ hne1,
        hregPre r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hmem04 : MemEqOutside [(ADDR_DIGS.toNat + 64 * ri, ADDR_DIGS.toNat + 64 * (ri + 1))] s s4 := fun a ha => by
      have h0 := ha (ADDR_DIGS.toNat + 64 * ri, ADDR_DIGS.toNat + 64 * (ri + 1)) (by simp)
      rw [hmemPost a, hmemU a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng
        simp only [ADDR_DIGS, shapeLen, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 ⊢; omega),
        hs2, jal_getMem, hmemPre a]
    have hs4_slot : ∀ j : Fin 4,
        s4.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * ri + 8 * j.val)) =
          BitVec.ofNat 64 (rglDigit ⟨val % BGS_NGL, Nat.mod_lt _ (by decide)⟩ j) := fun j => by
      rw [hmemPost, ← bv_ofNat_add, ← BitVec.add_assoc, hs3_mem j, shapeDigits_eq]
      rfl
    have hst04 : Steps image s (8 + 1 + stU + 2) (14 + 1 + stU + 2) s4 :=
      Steps.of_eq (((hstPre.trans hstJal).trans hstU).trans hstPost)
        (by simp [decSymGlPre.res, decSymGlPost.res])
        (by simp [decSymGlPre.res, decSymGlPost.res])
    have hstU_bound : stU ≤ 417 := by simp [shapeLen, shapeSum] at hstU_le; omega
    have hcmp : (BitVec.ofNat 64 ri + 1#64).ult (BitVec.ofNat 64 hiEnd) = decide (ri + 1 < hiEnd) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    cases m with
    | zero =>
      have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * (loopIdx + 11)) := by
        simp only [hs4, SymState.toState_pc, decSymGlPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs3_9, hs3_18, hcmp, show ¬ (ri + 1 < hiEnd) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
      refine ⟨8 + 1 + stU + 2, 14 + 1 + stU + 2, s4, by omega, by omega, hst04, hs4_pc,
        by rw [hregPost .x8 (by decide), hs3_8]; simp, ?_, hreg04, ?_⟩
      · intro i hi0 j
        have hiZ : i = 0 := by omega
        subst hiZ
        simp only [Nat.add_zero, pow_zero, Nat.div_one]; exact hs4_slot j
      · exact hmem04.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_DIGS.toNat + 64 * ri, ADDR_DIGS.toNat + 64 * hiEnd) (by simp); omega)
    | succ m' =>
      have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * loopIdx) := by
        simp only [hs4, SymState.toState_pc, decSymGlPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs3_9, hs3_18, hcmp, show ri + 1 < hiEnd by omega, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ (by
          rw [show (0xfdc#64 - 0x1000#64 : Word) = -36#64 from rfl, ← BitVec.sub_eq_add_neg,
            show (36#64 : Word) = BitVec.ofNat 64 36 from rfl,
            bv_ofNat_sub (by omega) (by omega)]
          exact congrArg (BitVec.ofNat 64) (by omega))
      have hro4 : RodataAt s4 := hro.of_memEqOutside hmem04 (fun rng hrng => by
        simp at hrng; subst hrng; simp only [ADDR_DIGS, RODATA_LO, BitVec.toNat_ofNat]; omega)
      obtain ⟨stT, cycT, t, hstT_le, hcycT_le, hstT, htpc, ht8, htmem, hreg4T, hmem4T⟩ :=
        ih (ri + 1) (val / BGS_NGL) (by omega) (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hval)
          s4 hro4 hs4_pc (by rw [hregPost .x8 (by decide), hs3_8])
          (by rw [hs4, SymState.toState_getReg]; simp only [decSymGlPost.res, RegFile.get, E.eval, BinOp.eval, hs3_9]
              exact bv_ofNat_add ri 1)
          (by rw [hregPost .x18 (by decide), hs3_18])
      refine ⟨(8 + 1 + stU + 2) + stT, (14 + 1 + stU + 2) + cycT, t, by omega, by omega,
        hst04.trans hstT, htpc, ?_, ?_, hreg04.trans hreg4T (fun _ h => h) (fun _ h => h), ?_⟩
      · rw [ht8, Nat.div_div_eq_div_mul, ← pow_succ']
      · intro i hi j
        cases i with
        | zero =>
          simp only [Nat.add_zero, pow_zero, Nat.div_one]
          rw [hmem4T _ (fun rng hrng => by
            simp at hrng; subst hrng; left
            simp only [ADDR_DIGS, BitVec.toNat_add, BitVec.toNat_ofNat]; have := j.isLt; omega)]
          exact hs4_slot j
        | succ i' =>
          have h1 := htmem i' (by omega) j
          have hpow : BGS_NGL * BGS_NGL ^ i' = BGS_NGL ^ (i' + 1) := by rw [pow_succ']
          rw [Nat.div_div_eq_div_mul, hpow] at h1
          simpa only [show ri + (i' + 1) = ri + 1 + i' by omega] using h1
      · refine (hmem04.mono ?_).trans (hmem4T.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_DIGS.toNat + 64 * ri, ADDR_DIGS.toNat + 64 * hiEnd) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_DIGS.toNat + 64 * ri, ADDR_DIGS.toNat + 64 * hiEnd) (by simp); omega

private theorem decodeHMsg_rkGL_lt5 (ans : BitVec 256) (ri : Fin 12)
    (_h0 : ri.val ≠ 0) (hlt5 : ri.val < 5) :
    ((decodeHMsg ans).rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; split <;> omega⟩).val =
      (((ans.extractLsb' 128 64).toNat % BGS_M2) / BGS_N0 / BGS_NGL ^ (ri.val - 1)) % BGS_NGL := by
  simp only [decodeHMsg, decodeHMsgWords, unpackW2, glRankIdx, hlt5, ↓reduceIte,
    show ri.val - 1 < 5 by omega, ↓reduceDIte]

private theorem decodeHMsg_rkGL_lt7 (ans : BitVec 256) (ri : Fin 12)
    (_h5 : ri.val ≠ 5) (hge5 : ¬ (ri.val < 5)) (hlt7 : ri.val < 7) :
    ((decodeHMsg ans).rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; split <;> omega⟩).val =
      (((ans.extractLsb' 128 64).toNat % BGS_M2) / BGS_N0 / BGS_NGL ^ (ri.val - 2)) % BGS_NGL := by
  simp only [decodeHMsg, decodeHMsgWords, unpackW2, glRankIdx, hge5, ↓reduceIte,
    show ri.val - 2 < 5 by omega, ↓reduceDIte]

private theorem decodeHMsg_rkGL_ge7 (ans : BitVec 256) (ri : Fin 12)
    (h11 : ri.val ≠ 11) (hge7 : ¬ (ri.val < 7)) :
    ((decodeHMsg ans).rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; have := ri.isLt; split <;> omega⟩).val =
      (((ans.extractLsb' 192 64).toNat % BGS_M3) / BGS_NGL ^ (ri.val - 7)) % BGS_NGL := by
  have hge5 : ¬ (ri.val < 5) := by omega
  simp only [decodeHMsg, decodeHMsgWords, unpackW3, glRankIdx, hge5, ↓reduceIte,
    show ¬ (ri.val - 2 < 5) by omega, ↓reduceDIte, show ri.val - 2 - 5 = ri.val - 7 by omega]


private theorem decodeHMsg_pos (ans : BitVec 256) :
    (decodeHMsg ans).pos.val = (ans.extractLsb' 0 64).toNat % BGS_POS := rfl

private theorem decodeHMsg_uInit (ans : BitVec 256) :
    (decodeHMsg ans).uInit.val = ((ans.extractLsb' 64 64).toNat / 2 ^ 47) % BGS_U := rfl

private theorem decodeHMsg_edges11 (ans : BitVec 256) (r : Fin 11) :
    ((decodeHMsg ans).edges11 r).val = ((ans.extractLsb' 64 64).toNat / 2 ^ (4 * r.val)) % 16 := rfl

private theorem decodeHMsg_edge11 (ans : BitVec 256) :
    (decodeHMsg ans).edge11.val = ((ans.extractLsb' 64 64).toNat / 2 ^ 44) % 8 := rfl

private theorem decodeHMsg_rk0 (ans : BitVec 256) :
    (decodeHMsg ans).rk0.val = ((ans.extractLsb' 128 64).toNat % BGS_M2) % BGS_N0 := rfl

private theorem decodeHMsg_rkG5 (ans : BitVec 256) :
    (decodeHMsg ans).rkG5.val = ((ans.extractLsb' 192 64).toNat % BGS_M3) / BGS_NGL ^ 4 % BGS_NG := rfl

private theorem decodeHMsg_rkL (ans : BitVec 256) :
    (decodeHMsg ans).rkL.val = ((ans.extractLsb' 192 64).toNat % BGS_M3) / (BGS_NGL ^ 4 * BGS_NG) % BGS_NL := rfl

private theorem decRetAlign {image : Image} {base : Word}
    (hcodeD : CodeAt image base CODE_decode_hmsg) (idx : Nat) (hidx : idx < CODE_decode_hmsg.length) :
    (base + BitVec.ofNat 64 (4 * idx)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * idx) := by
  have hbase_al := hcodeD.2.1; have hbase_hi := hcodeD.2.2.1
  have hlo : (base + BitVec.ofNat 64 (4 * idx)).toNat % 2 = 0 := by
    have h1 : 4 * idx < 2 ^ 64 := by have : CODE_decode_hmsg.length = 119 := rfl; omega
    have hsum : base.toNat + 4 * idx < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hsum]; omega
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hbit, decide_true, Bool.true_and]
  cases bit with
  | zero =>
    simp only [Nat.testBit_zero, Nat.one_mod, decide_true, Bool.not_true, Bool.and_false]
    rw [BitVec.getLsbD, Nat.testBit_zero, hlo]; rfl
  | succ k' =>
    have h0 : Nat.testBit 1 (k' + 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos k'); simp at this; omega)]; rfl
    simp [h0]

private theorem add_sp_neg_toNat (sp c : Word) (k : Nat)
    (hc : c + BitVec.ofNat 64 k = 0#64) (hk : k ≤ sp.toNat) (hk64 : k < 2 ^ 64) :
    (sp + c).toNat = sp.toNat - k := by
  have hsub : sp + c = sp - BitVec.ofNat 64 k := by
    have h1 : (sp + c) + BitVec.ofNat 64 k = sp := by
      rw [BitVec.add_assoc, hc, BitVec.add_zero]
    have h2 := congrArg (· - BitVec.ofNat 64 k) h1
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using h2
  have hspBv : sp = BitVec.ofNat 64 sp.toNat := BitVec.eq_of_toNat_eq (by simp)
  rw [hsub]; conv_lhs => rw [hspBv]
  rw [bv_ofNat_sub hk (by omega), bv_ofNat_toNat_of_lt (by omega)]

private theorem sp64_add_toNat (sp : Word) (hspLo : 0x8000 ≤ sp.toNat) (hspHi : sp.toNat ≤ DATA_BASE.toNat)
    (off : Nat) (hoff : off ≤ 40) :
    (sp + 0xffffffffffffffc0#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off := by
  have hsp_lt : sp.toNat < MEMORY_BYTES := lt_of_le_of_lt hspHi (by decide)
  have h64 : (sp + 0xffffffffffffffc0#64).toNat = sp.toNat - 64 :=
    add_sp_neg_toNat sp 0xffffffffffffffc0#64 64 (by decide) (by omega) (by decide)
  rw [BitVec.toNat_add, h64, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Phase 1 of `decode_hmsg` (`[0..51]`): prologue, `pos`/`uInit`, edges/owners loop, `edge11`,
    `w2 % BGS_M2`, and `unrank_shape(0, rk0, ADDR_DIGS)`. -/
private theorem decodeHMsg_phase1 {image : Image} {base : Word}
    (hcodeU : CodeAt image (base - 0xd0#64) CODE_unrank_shape)
    (hcodeD : CodeAt image base CODE_decode_hmsg)
    (s : MachineState) (hro : RodataAt s) (hpc : s.pc = base)
    (sp : Word) (hsp : s.getReg .x2 = sp) (hspAl : sp.toNat % 8 = 0)
    (hspLo : 0x8000 ≤ sp.toNat) (hspHi : sp.toNat ≤ DATA_BASE.toNat)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_DIG = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = ans.extractLsb' 128 64) :
    ∃ st cyc s4,
      st ≤ 700 ∧ cyc ≤ 750 ∧
      Steps image s st cyc s4 ∧
      s4.pc = base + BitVec.ofNat 64 (4 * 52) ∧
      s4.getReg .x2 = sp + 0xffffffffffffffc0#64 ∧
      s4.getReg .x8 = BitVec.ofNat 64 (((ans.extractLsb' 128 64).toNat % BGS_M2) / BGS_N0) ∧
      s4.getMem (sp + 0xffffffffffffffc0#64) = s.getReg .x1 ∧
      s4.getMem (sp + 0xffffffffffffffc0#64 + 8#64) = s.getReg .x8 ∧
      s4.getMem (sp + 0xffffffffffffffc0#64 + 16#64) = s.getReg .x9 ∧
      s4.getMem (sp + 0xffffffffffffffc0#64 + 24#64) = s.getReg .x18 ∧
      s4.getMem (sp + 0xffffffffffffffc0#64 + 32#64) = s.getReg .x19 ∧
      s4.getMem (sp + 0xffffffffffffffc0#64 + 40#64) = s.getReg .x20 ∧
      s4.getMem ADDR_POS = BitVec.ofNat 64 (decodeHMsg ans).pos.val ∧
      s4.getMem ADDR_UINIT = BitVec.ofNat 64 (decodeHMsg ans).uInit.val ∧
      (∀ r : Fin 11, s4.getMem (ADDR_EDGES + BitVec.ofNat 64 (8 * r.val)) = BitVec.ofNat 64 ((decodeHMsg ans).edges11 r).val) ∧
      s4.getMem (ADDR_EDGES + 88#64) = BitVec.ofNat 64 (decodeHMsg ans).edge11.val ∧
      (∀ ri : Fin 12, s4.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * ri.val)) = BitVec.ofNat 64 (bgsOwner (decodeHMsg ans) ri).addr) ∧
      (∀ j : Fin 4, s4.getMem (ADDR_DIGS + BitVec.ofNat 64 (8 * j.val)) = BitVec.ofNat 64 (r0Digit (decodeHMsg ans).rk0 j)) ∧
      RegsPreserved (.x1 :: .x2 :: .x8 :: decodeHMsgClob) s s4 ∧
      MemEqOutside [(0x1100, 0x1500), (sp.toNat - 64, sp.toNat)] s s4 := by
  set w0 := ans.extractLsb' 0 64
  set w1 := ans.extractLsb' 64 64
  set w2 := ans.extractLsb' 128 64
  have hbc := rodataAt_bgsConsts hro
  have hsp_lt : sp.toNat < MEMORY_BYTES := lt_of_le_of_lt hspHi (by decide)
  -- 1a. Prologue stack save (`[0..6]`)
  have hsubPro0 : CodeAt image base decBlkPro0 := by simpa [decBlkPro0] using CodeAt.sub hcodeD 0 7 (by decide)
  have hoblPro0 : decSymPro0.res.obligs s := by
    simp only [Result.obligs, decSymPro0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hsp, BitVec.add_zero, and_true, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply accessValid_of_nat <;> (rw [add_sp_neg_toNat sp _ 24 (by decide) (by omega) (by decide)]; omega)
    · apply accessValid_of_nat <;> (rw [add_sp_neg_toNat sp _ 32 (by decide) (by omega) (by decide)]; omega)
    · apply accessValid_of_nat <;> (rw [add_sp_neg_toNat sp _ 40 (by decide) (by omega) (by decide)]; omega)
    · apply accessValid_of_nat <;> (rw [add_sp_neg_toNat sp _ 48 (by decide) (by omega) (by decide)]; omega)
    · apply accessValid_of_nat <;> (rw [add_sp_neg_toNat sp _ 56 (by decide) (by omega) (by decide)]; omega)
    · apply accessValid_of_nat <;> (rw [add_sp_neg_toNat sp _ 64 (by decide) (by omega) (by decide)]; omega)
  have hstPro0 := symRun_reloc decSymPro0 decIndepPro0 hsubPro0 s hpc hoblPro0
  set s0a := decSymPro0.res.st.toState s (decSymPro0.res.pc.eval s + (base - 0x1000#64)) with hs0a
  have hs0a_pc : s0a.pc = base + BitVec.ofNat 64 (4 * 7) := by
    simp only [hs0a, SymState.toState_pc, decSymPro0.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregPro0 : RegsPreserved [.x2] s s0a := SymState.regsPreserved (by decide) s _
  have hmemPro0 : MemEqOutside [(sp.toNat - 64, sp.toNat)] s s0a := by
    rw [hs0a]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h1 := ha (sp.toNat - 64, sp.toNat) (by simp)
    simp only [decSymPro0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero] at heq
       have := congrArg BitVec.toNat heq
       first
       | (rw [add_sp_neg_toNat sp _ 24 (by decide) (by omega) (by decide)] at this; omega)
       | (rw [add_sp_neg_toNat sp _ 32 (by decide) (by omega) (by decide)] at this; omega)
       | (rw [add_sp_neg_toNat sp _ 40 (by decide) (by omega) (by decide)] at this; omega)
       | (rw [add_sp_neg_toNat sp _ 48 (by decide) (by omega) (by decide)] at this; omega)
       | (rw [add_sp_neg_toNat sp _ 56 (by decide) (by omega) (by decide)] at this; omega)
       | (rw [add_sp_neg_toNat sp _ 64 (by decide) (by omega) (by decide)] at this; omega))
  -- 1b. pos + uInit + owners[0] + edge loop setup (`[7..25]`)
  have hsubPro1 : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) decBlkPro1 := by
    simpa [decBlkPro1] using CodeAt.sub hcodeD 7 19 (by decide)
  have hstPro1 := symRun_reloc decSymPro1 decIndepPro1 hsubPro1 s0a hs0a_pc
    (by simp [Result.obligs, decSymPro1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s1 := decSymPro1.res.st.toState s0a (decSymPro1.res.pc.eval s0a + ((base + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 26) := by
    simp only [hs1, SymState.toState_pc, decSymPro1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregPro1 : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31] s0a s1 :=
    SymState.regsPreserved (by decide) s0a _
  have hregPro : RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31] s s1 :=
    hregPro0.trans hregPro1 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
  have hmemPro1 : MemEqOutside [(0x1100, 0x1500)] s0a s1 := by
    rw [hs1]; apply SymState.memEqOutside s0a _
    intro kv hkv a ha
    have h0 := ha (0x1100, 0x1500) (by simp)
    simp only [decSymPro1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] at heq
       have := congrArg BitVec.toNat heq; simp at this; omega)
  have hmemPro : MemEqOutside [(0x1100, 0x1500), (sp.toNat - 64, sp.toNat)] s s1 :=
    (hmemPro0.mono (fun a ha rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact ha _ (by simp))).trans
      (hmemPro1.mono (fun a ha rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact ha _ (by simp)))
  have hs0a_hm0 : s0a.getMem ADDR_DIG = w0 := by
    rw [hmemPro0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp [ADDR_DIG]; omega), hm0]
  have hs0a_hm1 : s0a.getMem (ADDR_DIG + 8#64) = w1 := by
    rw [hmemPro0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp [ADDR_DIG]; omega), hm1]
  have hs1_2 : s1.getReg .x2 = sp + 0xffffffffffffffc0#64 := by
    rw [hregPro1 .x2 (by decide)]; simp [hs0a, decSymPro0.res, RegFile.get, E.eval, BinOp.eval, hsp]
  have hposEq : (w0 <<< 27) >>> 27 = BitVec.ofNat 64 (decodeHMsg ans).pos.val := by
    rw [decodeHMsg_pos]; apply BitVec.eq_of_toNat_eq
    exact (bv_shl_shr_toNat w0 27 (by decide)).trans (bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))).symm
  have huInitEq : (w1 >>> 47) &&& 31#64 = BitVec.ofNat 64 (decodeHMsg ans).uInit.val := by
    rw [decodeHMsg_uInit]; apply BitVec.eq_of_toNat_eq
    rw [show (31#64 : Word) = BitVec.ofNat 64 (2 ^ 5 - 1) from rfl, bv_and_mask_toNat _ 5 (by decide),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    rfl
  have hsp_eq_iff : ∀ (c1 c2 : Word), (sp + c1 = sp + c2) ↔ (c1 = c2) := fun c1 c2 =>
    ⟨fun heq => by have := congrArg (· - sp) heq; simpa [BitVec.add_comm] using this, fun h => by rw [h]⟩
  have hmemPro1_sp : ∀ off : Nat, off ≤ 40 →
      s1.getMem (sp + 0xffffffffffffffc0#64 + BitVec.ofNat 64 off) =
        s0a.getMem (sp + 0xffffffffffffffc0#64 + BitVec.ofNat 64 off) := fun off hoff =>
    hmemPro1 _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; right; rw [sp64_add_toNat sp hspLo hspHi off hoff]; omega)
  have hs0a_sp : ∀ (c : Word),
      s0a.getMem (sp + c) =
        if c = 0xffffffffffffffe8#64 then s.getReg .x20
        else if c = 0xffffffffffffffe0#64 then s.getReg .x19
        else if c = 0xffffffffffffffd8#64 then s.getReg .x18
        else if c = 0xffffffffffffffd0#64 then s.getReg .x9
        else if c = 0xffffffffffffffc8#64 then s.getReg .x8
        else if c = 0xffffffffffffffc0#64 then s.getReg .x1
        else s.getMem (sp + c) := fun c => by
    rw [hs0a, SymState.toState_getMem]; simp only [decSymPro0.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hsp, BitVec.add_zero, hsp_eq_iff]
  have hs1_st0 : s1.getMem (sp + 0xffffffffffffffc0#64) = s.getReg .x1 := by
    have := hmemPro1_sp 0 (by decide); simp only [BitVec.add_zero] at this; rw [this, hs0a_sp]
    simp only [show (0xffffffffffffffc0#64 : Word) ≠ 0xffffffffffffffe8#64 by decide,
      show (0xffffffffffffffc0#64 : Word) ≠ 0xffffffffffffffe0#64 by decide,
      show (0xffffffffffffffc0#64 : Word) ≠ 0xffffffffffffffd8#64 by decide,
      show (0xffffffffffffffc0#64 : Word) ≠ 0xffffffffffffffd0#64 by decide,
      show (0xffffffffffffffc0#64 : Word) ≠ 0xffffffffffffffc8#64 by decide, ↓reduceIte]
  have hs1_st8 : s1.getMem (sp + 0xffffffffffffffc0#64 + 8#64) = s.getReg .x8 := by
    rw [hmemPro1_sp 8 (by decide), show sp + 0xffffffffffffffc0#64 + 8#64 = sp + 0xffffffffffffffc8#64 by rw [BitVec.add_assoc]; rfl, hs0a_sp]
    simp only [show (0xffffffffffffffc8#64 : Word) ≠ 0xffffffffffffffe8#64 by decide,
      show (0xffffffffffffffc8#64 : Word) ≠ 0xffffffffffffffe0#64 by decide,
      show (0xffffffffffffffc8#64 : Word) ≠ 0xffffffffffffffd8#64 by decide,
      show (0xffffffffffffffc8#64 : Word) ≠ 0xffffffffffffffd0#64 by decide, ↓reduceIte]
  have hs1_st16 : s1.getMem (sp + 0xffffffffffffffc0#64 + 16#64) = s.getReg .x9 := by
    rw [hmemPro1_sp 16 (by decide), show sp + 0xffffffffffffffc0#64 + 16#64 = sp + 0xffffffffffffffd0#64 by rw [BitVec.add_assoc]; rfl, hs0a_sp]
    simp only [show (0xffffffffffffffd0#64 : Word) ≠ 0xffffffffffffffe8#64 by decide,
      show (0xffffffffffffffd0#64 : Word) ≠ 0xffffffffffffffe0#64 by decide,
      show (0xffffffffffffffd0#64 : Word) ≠ 0xffffffffffffffd8#64 by decide, ↓reduceIte]
  have hs1_st24 : s1.getMem (sp + 0xffffffffffffffc0#64 + 24#64) = s.getReg .x18 := by
    rw [hmemPro1_sp 24 (by decide), show sp + 0xffffffffffffffc0#64 + 24#64 = sp + 0xffffffffffffffd8#64 by rw [BitVec.add_assoc]; rfl, hs0a_sp]
    simp only [show (0xffffffffffffffd8#64 : Word) ≠ 0xffffffffffffffe8#64 by decide,
      show (0xffffffffffffffd8#64 : Word) ≠ 0xffffffffffffffe0#64 by decide, ↓reduceIte]
  have hs1_st32 : s1.getMem (sp + 0xffffffffffffffc0#64 + 32#64) = s.getReg .x19 := by
    rw [hmemPro1_sp 32 (by decide), show sp + 0xffffffffffffffc0#64 + 32#64 = sp + 0xffffffffffffffe0#64 by rw [BitVec.add_assoc]; rfl, hs0a_sp]
    simp only [show (0xffffffffffffffe0#64 : Word) ≠ 0xffffffffffffffe8#64 by decide, ↓reduceIte]
  have hs1_st40 : s1.getMem (sp + 0xffffffffffffffc0#64 + 40#64) = s.getReg .x20 := by
    rw [hmemPro1_sp 40 (by decide), show sp + 0xffffffffffffffc0#64 + 40#64 = sp + 0xffffffffffffffe8#64 by rw [BitVec.add_assoc]; rfl, hs0a_sp]
    simp only [↓reduceIte]
  have hs1_pos : s1.getMem ADDR_POS = BitVec.ofNat 64 (decodeHMsg ans).pos.val := by
    rw [hs1, SymState.toState_getMem]; simp only [decSymPro1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_POS, show (0x1060#64 : Word) = ADDR_DIG from rfl, hs0a_hm0,
      show (27#64 : Word).toNat % 64 = 27 from rfl, hposEq,
      show (0x1100#64 : Word) ≠ 0x1170#64 by decide, show (0x1100#64 : Word) ≠ 0x1108#64 by decide, ↓reduceIte]
  have hs1_uinit : s1.getMem ADDR_UINIT = BitVec.ofNat 64 (decodeHMsg ans).uInit.val := by
    rw [hs1, SymState.toState_getMem]; simp only [decSymPro1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_UINIT, show (0x1068#64 : Word) = ADDR_DIG + 8#64 from rfl, hs0a_hm1,
      show (47#64 : Word).toNat % 64 = 47 from rfl, huInitEq,
      show (0x1108#64 : Word) ≠ 0x1170#64 by decide, ↓reduceIte]
  have hs1_ow0 : s1.getMem (ADDR_OWNERS + 0#64) = BitVec.ofNat 64 (bgsOwner (decodeHMsg ans) ⟨0, by decide⟩).addr := by
    rw [BitVec.add_zero, bgsOwner_zero, initOwner_addr]
    rw [hs1, SymState.toState_getMem]; simp only [decSymPro1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_OWNERS, show (0x1068#64 : Word) = ADDR_DIG + 8#64 from rfl, hs0a_hm1,
      show (47#64 : Word).toNat % 64 = 47 from rfl, huInitEq, ↓reduceIte]
  -- 2. Edges + owners loop (`[26..37]`, 11 iterations)
  obtain ⟨s2, hstEdge, hs2_pc, hs2_6, hs2_29, hs2_eo, hreg12, hmem12⟩ :=
    dec_edges_loop hcodeD (decodeHMsg ans) w1 (decodeHMsg_edges11 ans) 11 0 (by decide) (by decide) s1 hs1_pc
      (by rw [hs1, SymState.toState_getReg]; simp only [decSymPro1.res, RegFile.get, E.eval, Addr.eval,
            show (0x1068#64 : Word) = ADDR_DIG + 8#64 from rfl, hs0a_hm1]; rfl)
      (by rw [bgsOwner_zero, initOwner_addr]
          rw [hs1, SymState.toState_getReg]; simp only [decSymPro1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
            show (0x1068#64 : Word) = ADDR_DIG + 8#64 from rfl, hs0a_hm1,
            show (47#64 : Word).toNat % 64 = 47 from rfl, huInitEq])
      (by simp [hs1, decSymPro1.res, RegFile.get, E.eval, ADDR_EDGES])
      (by simp [hs1, decSymPro1.res, RegFile.get, E.eval, ADDR_OWNERS])
      (by simp [hs1, decSymPro1.res, RegFile.get, E.eval])
      (by simp [hs1, decSymPro1.res, RegFile.get, E.eval])
  -- 3a. `edge11` store (`[38..39]`)
  have hsubW2S : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) decBlkW2Store := by
    simpa [decBlkW2Store] using CodeAt.sub hcodeD 38 2 (by decide)
  have hs2_5 : s2.getReg .x5 = ADDR_DIG := by
    rw [hreg12 .x5 (by decide)]; simp [hs1, decSymPro1.res, RegFile.get, E.eval, ADDR_DIG]
  have hstW2S := symRun_reloc decSymW2Store decIndepW2Store hsubW2S s2 hs2_pc
    (by simp only [Result.obligs, decSymW2Store.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_29]; decide)
  set s2a := decSymW2Store.res.st.toState s2 (decSymW2Store.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 38)) - 0x1000#64)) with hs2a
  have hs2a_pc : s2a.pc = base + BitVec.ofNat 64 (4 * 40) := by
    simp only [hs2a, SymState.toState_pc, decSymW2Store.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregW2S : RegsPreserved [.x11] s2 s2a := SymState.regsPreserved (by decide) s2 _
  have hmemW2S : MemEqOutside [(ADDR_EDGES.toNat + 88, ADDR_EDGES.toNat + 96)] s2 s2a := by
    rw [hs2a]; apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h0 := ha (ADDR_EDGES.toNat + 88, ADDR_EDGES.toNat + 96) (by simp)
    simp only [decSymW2Store.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; simp only [Addr.eval, E.eval, hs2_29] at heq
    have := congrArg BitVec.toNat heq; simp only [ADDR_EDGES, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
  -- 3b. `w2 % BGS_M2` + `rk0` setup (`[40..50]`)
  have hsubW2C : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) decBlkW2Calc := by
    simpa [decBlkW2Calc] using CodeAt.sub hcodeD 40 11 (by decide)
  have hs2a_5 : s2a.getReg .x5 = ADDR_DIG := by rw [hregW2S .x5 (by decide), hs2_5]
  have hstW2C := symRun_reloc decSymW2Calc decIndepW2Calc hsubW2C s2a hs2a_pc
    (by simp only [Result.obligs, decSymW2Calc.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2a_5]; decide)
  set s3 := decSymW2Calc.res.st.toState s2a (decSymW2Calc.res.pc.eval s2a + ((base + BitVec.ofNat 64 (4 * 40)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 51) := by
    simp only [hs3, SymState.toState_pc, decSymW2Calc.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregW2C : RegsPreserved [.x6, .x7, .x8, .x10, .x11, .x12] s2a s3 := SymState.regsPreserved (by decide) s2a _
  have hmemW2C : ∀ a, s3.getMem a = s2a.getMem a := SymState.memEq_of_nil decMemNilW2Calc s2a _
  have hmem23 : MemEqOutside [(ADDR_EDGES.toNat + 88, ADDR_EDGES.toNat + 96)] s2 s3 :=
    fun a ha => (hmemW2C a).trans (hmemW2S a ha)
  have hmem02 : MemEqOutside [(0x1100, 0x1500), (sp.toNat - 64, sp.toNat)] s s2 :=
    hmemPro.trans (hmem12.mono (fun a ha rng hrng => by
      have h0 := ha (0x1100, 0x1500) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> (simp only [ADDR_EDGES, ADDR_OWNERS, BitVec.toNat_ofNat]; omega)))
  have hmem03 : MemEqOutside [(0x1100, 0x1500), (sp.toNat - 64, sp.toNat)] s s3 :=
    hmem02.trans (hmem23.mono (fun a ha rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng
      have h0 := ha (0x1100, 0x1500) (by simp)
      simp only [ADDR_EDGES, BitVec.toNat_ofNat]; omega))
  have hs2a_dig2 : s2a.getMem (ADDR_DIG + 16#64) = w2 := by
    rw [hmemW2S _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_DIG, ADDR_EDGES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      hmem02 _ (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> (simp only [ADDR_DIG, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)), hm2]
  have hs2a_m2 : s2a.getMem (DATA_BASE + 520#64) = BitVec.ofNat 64 BGS_M2 := by
    rw [hmemW2S _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [DATA_BASE, ADDR_EDGES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      hmem02 _ (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> (simp only [DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at hspHi ⊢; omega)), hbc.2.1]
  have hbm2_lt : BGS_M2 < 2 ^ 64 := by decide
  have hr2_lt : w2.toNat % BGS_M2 < 2 ^ 64 := lt_trans (Nat.mod_lt _ bgs_m2_pos) hbm2_lt
  have hw2_rem : rv64_remu w2 (BitVec.ofNat 64 BGS_M2) = BitVec.ofNat 64 (w2.toNat % BGS_M2) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt hbm2_lt]; decide),
      bv_ofNat_toNat_of_lt hbm2_lt, bv_ofNat_toNat_of_lt hr2_lt]
  have hs3_edge11 : s3.getMem (ADDR_EDGES + 88#64) = BitVec.ofNat 64 (decodeHMsg ans).edge11.val := by
    rw [hmemW2C, decodeHMsg_edge11]
    rw [hs2a, SymState.toState_getMem]; simp only [decSymW2Store.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs2_29, hs2_6, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [show (7#64 : Word) = BitVec.ofNat 64 (2 ^ 3 - 1) from rfl, bv_and_mask_toNat _ 3 (by decide),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]; rfl
  have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 ((w2.toNat % BGS_M2) / BGS_N0) := by
    rw [hs3, SymState.toState_getReg]; simp only [decSymW2Calc.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hs2a_5, hs2a_dig2, show (0xfffd58#64 : Word) = DATA_BASE + 520#64 from rfl, hs2a_m2, hw2_rem]
    exact rv64_divu_ofNat _ BGS_N0 hr2_lt (by decide) (by decide)
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (decodeHMsg ans).rk0.val := by
    rw [decodeHMsg_rk0]
    rw [hs3, SymState.toState_getReg]; simp only [decSymW2Calc.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hs2a_5, hs2a_dig2, show (0xfffd58#64 : Word) = DATA_BASE + 520#64 from rfl, hs2a_m2, hw2_rem]
    exact rv64_remu_ofNat _ BGS_N0 hr2_lt (by decide) (by decide)
  -- Call 1: `unrank_shape(0, rk0, ADDR_DIGS)` at `[51]`
  have hfJal0 : fetch image s3 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 0x19c)))) := by
    rw [CodeAt.fetch_at hcodeD 51 0xe65ff0ef#32 rfl s3 hs3_pc]; rfl
  have hstJal0 := Steps.of_jal_ra hfJal0
  set s3a := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 0x19c))) with hs3a
  have hs3a_pc : s3a.pc = base - 0xd0#64 := by
    change s3.pc + signExtend21 _ = _; rw [hs3_pc, BitVec.add_assoc]
    rw [show BitVec.ofNat 64 (4 * 51) + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 0x19c)) = -0xd0#64 by decide, BitVec.sub_eq_add_neg]
  have hs3a_ra : s3a.getReg .x1 = base + BitVec.ofNat 64 (4 * 52) := by
    rw [hs3a, jal_getReg_x1, hs3_pc, BitVec.add_assoc]; rfl
  have hro3a : RodataAt s3a := hro.of_memEqOutside (fun a ha => by rw [hs3a, jal_getMem]; exact hmem03 a ha)
    (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;>
      (simp only [RODATA_LO, DATA_BASE, BitVec.toNat_ofNat] at hspHi ⊢; omega))
  obtain ⟨stU0, s4, hstU0_le, hstU0, hs4_pc, hs4_r0, hregU0, hmemU0⟩ :=
    unrankShape_spec hcodeU s3a hro3a hs3a_pc ⟨0, by decide⟩ (decodeHMsg ans).rk0.val (lt_trans (decodeHMsg ans).rk0.isLt (by decide))
      ADDR_DIGS (by decide) (by decide)
      (by rw [hs3a, jal_getReg_ne _ _ _ (by decide)]; simp [hs3, decSymW2Calc.res, RegFile.get, E.eval])
      (by rw [hs3a, jal_getReg_ne _ _ _ (by decide), hs3_11])
      (by rw [hs3a, jal_getReg_ne _ _ _ (by decide)]; simp [hs3, decSymW2Calc.res, RegFile.get, E.eval, ADDR_DIGS])
  rw [hs3a_ra, decRetAlign hcodeD 52 (by decide)] at hs4_pc
  have hstU0_b : stU0 ≤ 450 := by simp [shapeLen, shapeSum] at hstU0_le; omega
  have hmem14_hi : ∀ a : Word, 0x1240 ≤ a.toNat → s4.getMem a = s1.getMem a := fun a ha => by
    rw [hmemU0 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_DIGS, shapeLen]; omega),
      hs3a, jal_getMem,
      hmem23 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_EDGES]; omega),
      hmem12 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> (right; simp [ADDR_EDGES, ADDR_OWNERS]; omega))]
  have hmem34_lo : ∀ a : Word, a.toNat < 0x1200 → s4.getMem a = s3.getMem a := fun a ha => by
    rw [hmemU0 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_DIGS]; omega),
      hs3a, jal_getMem]
  have hmem13_lo : ∀ a : Word, a.toNat < 0x1110 → s3.getMem a = s1.getMem a := fun a ha => by
    rw [hmem23 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_EDGES]; omega),
      hmem12 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> (left; simp [ADDR_EDGES, ADDR_OWNERS]; omega))]
  refine ⟨_, _, s4,
    by simp [decSymPro0.res, decSymPro1.res, decSymW2Store.res, decSymW2Calc.res]; omega,
    by simp [decSymPro0.res, decSymPro1.res, decSymW2Store.res, decSymW2Calc.res]; omega,
    (((((hstPro0.trans hstPro1).trans hstEdge).trans hstW2S).trans hstW2C).trans hstJal0).trans hstU0,
    hs4_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hregU0 .x2 (by decide), hs3a, jal_getReg_ne _ _ _ (by decide), hregW2C .x2 (by decide), hregW2S .x2 (by decide), hreg12 .x2 (by decide), hs1_2]
  · rw [hregU0 .x8 (by decide), hs3a, jal_getReg_ne _ _ _ (by decide), hs3_8]
  · rw [hmem14_hi _ (by have := sp64_add_toNat sp hspLo hspHi 0 (by decide); simp only [BitVec.add_zero, Nat.add_zero] at this; omega), hs1_st0]
  · rw [hmem14_hi _ (by have := sp64_add_toNat sp hspLo hspHi 8 (by decide); omega), hs1_st8]
  · rw [hmem14_hi _ (by have := sp64_add_toNat sp hspLo hspHi 16 (by decide); omega), hs1_st16]
  · rw [hmem14_hi _ (by have := sp64_add_toNat sp hspLo hspHi 24 (by decide); omega), hs1_st24]
  · rw [hmem14_hi _ (by have := sp64_add_toNat sp hspLo hspHi 32 (by decide); omega), hs1_st32]
  · rw [hmem14_hi _ (by have := sp64_add_toNat sp hspLo hspHi 40 (by decide); omega), hs1_st40]
  · rw [hmem34_lo _ (by decide), hmem13_lo _ (by decide), hs1_pos]
  · rw [hmem34_lo _ (by decide), hmem13_lo _ (by decide), hs1_uinit]
  · intro r
    rw [hmem34_lo _ (by have := r.isLt; simp [ADDR_EDGES, BitVec.toNat_add]; omega),
      hmem23 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; have := r.isLt; simp [ADDR_EDGES, BitVec.toNat_add]; omega)]
    exact (hs2_eo r.val (Nat.zero_le _) r.isLt).1
  · rw [hmem34_lo _ (by decide), hs3_edge11]
  · intro ri
    rw [hmem34_lo _ (by have := ri.isLt; simp [ADDR_OWNERS, BitVec.toNat_add]; omega),
      hmem23 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_EDGES, ADDR_OWNERS, BitVec.toNat_add]; omega)]
    cases hri : ri.val with
    | zero =>
      have hri0 : ri = ⟨0, by decide⟩ := Fin.ext hri; subst hri0
      rw [hmem12 _ (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> (simp only [ADDR_EDGES, ADDR_OWNERS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      exact hs1_ow0
    | succ k =>
      have hri' : ri = ⟨k + 1, by omega⟩ := Fin.ext hri
      rw [hri']; exact (hs2_eo k (Nat.zero_le _) (by have := ri.isLt; omega)).2
  · intro j; rw [hs4_r0 j, shapeDigits_eq]; rfl
  · intro r hr
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; simp)
    rw [hregU0 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs3a, jal_getReg_ne _ _ _ hr1,
      hregW2C r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregW2S r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg12 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregPro r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (0x1100, 0x1500) (by simp)
    rw [hmemU0 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_DIGS, shapeLen, BitVec.toNat_ofNat]; omega),
      hs3a, jal_getMem, hmem03 a ha]

/-- Phase 2 of `decode_hmsg` (`[52..97]`): rounds 1..4, round 6, `w3 % BGS_M3`, rounds 7..10. -/
private theorem decodeHMsg_phase2 {image : Image} {base : Word}
    (hcodeU : CodeAt image (base - 0xd0#64) CODE_unrank_shape)
    (hcodeD : CodeAt image base CODE_decode_hmsg)
    (s4 : MachineState) (hro4 : RodataAt s4) (hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 52))
    (ans : BitVec 256)
    (hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (((ans.extractLsb' 128 64).toNat % BGS_M2) / BGS_N0))
    (hs4_dig3 : s4.getMem (ADDR_DIG + 24#64) = ans.extractLsb' 192 64) :
    ∃ st cyc s7,
      st ≤ 4200 ∧ cyc ≤ 4500 ∧
      Steps image s4 st cyc s7 ∧
      s7.pc = base + BitVec.ofNat 64 (4 * 98) ∧
      s7.getReg .x8 = BitVec.ofNat 64 (((ans.extractLsb' 192 64).toNat % BGS_M3) / BGS_NGL ^ 4) ∧
      (∀ (ri : Fin 12) (_h0 : ri.val ≠ 0) (_h5 : ri.val ≠ 5) (_h11 : ri.val ≠ 11) (j : Fin 4),
        s7.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * ri.val + 8 * j.val)) =
          BitVec.ofNat 64 (rglDigit ((decodeHMsg ans).rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; have := ri.isLt; split <;> omega⟩) j)) ∧
      RegsPreserved (.x1 :: .x8 :: .x9 :: .x18 :: decodeHMsgClob) s4 s7 ∧
      MemEqOutside [(ADDR_DIGS.toNat + 64, ADDR_DIGS.toNat + 704)] s4 s7 := by
  set w2 := ans.extractLsb' 128 64
  set w3 := ans.extractLsb' 192 64
  have hbm2_lt : BGS_M2 < 2 ^ 64 := by decide
  have hr2_lt : w2.toNat % BGS_M2 < 2 ^ 64 := lt_trans (Nat.mod_lt _ bgs_m2_pos) hbm2_lt
  have hbm3_lt : BGS_M3 < 2 ^ 64 := by decide
  have hr3_lt : w3.toNat % BGS_M3 < 2 ^ 64 := lt_trans (Nat.mod_lt _ bgs_m3_pos) hbm3_lt
  -- 4. Rounds 1..4 (`dec_gl_hi_loop`)
  have hsubHi : CodeAt image (base + BitVec.ofNat 64 (4 * 52)) decBlkHiInit := by
    simpa [decBlkHiInit] using CodeAt.sub hcodeD 52 2 (by decide)
  have hstHi := symRun_reloc decSymHiInit decIndepHiInit hsubHi s4 hs4_pc
    (by simp [Result.obligs, decSymHiInit.res, Oblig.all])
  set s4a := decSymHiInit.res.st.toState s4 (decSymHiInit.res.pc.eval s4 + ((base + BitVec.ofNat 64 (4 * 52)) - 0x1000#64)) with hs4a
  have hs4a_pc : s4a.pc = base + BitVec.ofNat 64 (4 * 54) := by
    simp only [hs4a, SymState.toState_pc, decSymHiInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregHi : RegsPreserved [.x9, .x18] s4 s4a := SymState.regsPreserved (by decide) s4 _
  have hmemHi : ∀ a, s4a.getMem a = s4.getMem a := SymState.memEq_of_nil decMemNilHiInit s4 _
  have hro4a : RodataAt s4a := rodataAt_of_memEq hro4 hmemHi
  obtain ⟨stGL1, cycGL1, s5, hstGL1_le, hcycGL1_le, hstGL1, hs5_pc, hs5_8, hs5_mem, hregGL1, hmemGL1⟩ :=
    dec_gl_loop hcodeU hcodeD 54 rfl rfl (BitVec.ofNat 21 (2 ^ 21 - 0x1c8)) 0xe39ff0ef#32 rfl rfl
      (by rw [BitVec.add_assoc, show BitVec.ofNat 64 (4 * 62) + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 0x1c8)) = -0xd0#64 by decide, BitVec.sub_eq_add_neg])
      5 (by decide) 4 1 ((w2.toNat % BGS_M2) / BGS_N0) (by decide) (by decide)
      (lt_of_le_of_lt (Nat.div_le_self _ _) hr2_lt) s4a hro4a hs4a_pc
      (by rw [hregHi .x8 (by decide), hs4_8])
      (by simp [hs4a, decSymHiInit.res, RegFile.get, E.eval])
      (by simp [hs4a, decSymHiInit.res, RegFile.get, E.eval])
  -- 5. Round 6 (`dec_gl_mid_loop`)
  have hsubMid : CodeAt image (base + BitVec.ofNat 64 (4 * 65)) decBlkMidInit := by
    simpa [decBlkMidInit] using CodeAt.sub hcodeD 65 2 (by decide)
  have hstMid := symRun_reloc decSymMidInit decIndepMidInit hsubMid s5 hs5_pc
    (by simp [Result.obligs, decSymMidInit.res, Oblig.all])
  set s5a := decSymMidInit.res.st.toState s5 (decSymMidInit.res.pc.eval s5 + ((base + BitVec.ofNat 64 (4 * 65)) - 0x1000#64)) with hs5a
  have hs5a_pc : s5a.pc = base + BitVec.ofNat 64 (4 * 67) := by
    simp only [hs5a, SymState.toState_pc, decSymMidInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregMid : RegsPreserved [.x9, .x18] s5 s5a := SymState.regsPreserved (by decide) s5 _
  have hmemMid : ∀ a, s5a.getMem a = s5.getMem a := SymState.memEq_of_nil decMemNilMidInit s5 _
  have hro5a : RodataAt s5a := rodataAt_of_memEq (hro4a.of_memEqOutside hmemGL1 (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_DIGS, RODATA_LO, BitVec.toNat_ofNat]; omega)) hmemMid
  obtain ⟨stGL2, cycGL2, s6, hstGL2_le, hcycGL2_le, hstGL2, hs6_pc, _, hs6_mem, hregGL2, hmemGL2⟩ :=
    dec_gl_loop hcodeU hcodeD 67 decGlMidCodeEq decGlMidPostEq (BitVec.ofNat 21 (2 ^ 21 - 0x1fc)) 0xe05ff0ef#32 rfl rfl
      (by rw [BitVec.add_assoc, show BitVec.ofNat 64 (4 * 75) + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 0x1fc)) = -0xd0#64 by decide, BitVec.sub_eq_add_neg])
      7 (by decide) 1 6 (((w2.toNat % BGS_M2) / BGS_N0) / BGS_NGL ^ 4) (by decide) (by decide)
      (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) hr2_lt))
      s5a hro5a hs5a_pc (by rw [hregMid .x8 (by decide), hs5_8])
      (by simp [hs5a, decSymMidInit.res, RegFile.get, E.eval])
      (by simp [hs5a, decSymMidInit.res, RegFile.get, E.eval])
  -- 6. `w3 % BGS_M3` + Rounds 7..10 (`dec_gl_lo_loop`)
  have hsubW3 : CodeAt image (base + BitVec.ofNat 64 (4 * 78)) decBlkW3Init := by
    simpa [decBlkW3Init] using CodeAt.sub hcodeD 78 9 (by decide)
  have hstW3 := symRun_reloc decSymW3Init decIndepW3Init hsubW3 s6 hs6_pc
    (by simp [Result.obligs, decSymW3Init.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s6a := decSymW3Init.res.st.toState s6 (decSymW3Init.res.pc.eval s6 + ((base + BitVec.ofNat 64 (4 * 78)) - 0x1000#64)) with hs6a
  have hs6a_pc : s6a.pc = base + BitVec.ofNat 64 (4 * 87) := by
    simp only [hs6a, SymState.toState_pc, decSymW3Init.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregW3 : RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x18] s6 s6a := SymState.regsPreserved (by decide) s6 _
  have hmemW3 : ∀ a, s6a.getMem a = s6.getMem a := SymState.memEq_of_nil decMemNilW3Init s6 _
  have hs6_dig3 : s6.getMem (ADDR_DIG + 24#64) = w3 := by
    rw [hmemGL2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
      hmemMid,
      hmemGL1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
      hmemHi, hs4_dig3]
  have hs6_m3 : s6.getMem (DATA_BASE + 536#64) = BitVec.ofNat 64 BGS_M3 := by
    rw [hmemGL2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
      hmemMid,
      hmemGL1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
      hmemHi, (rodataAt_bgsConsts hro4).2.2.2]
  have hs6a_8 : s6a.getReg .x8 = BitVec.ofNat 64 (w3.toNat % BGS_M3) := by
    rw [hs6a, SymState.toState_getReg]; simp only [decSymW3Init.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (0x1078#64 : Word) = ADDR_DIG + 24#64 from rfl, hs6_dig3,
      show (0xfffd68#64 : Word) = DATA_BASE + 536#64 from rfl, hs6_m3]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt hbm3_lt]; decide),
      bv_ofNat_toNat_of_lt hbm3_lt, bv_ofNat_toNat_of_lt hr3_lt]
  have hro6a : RodataAt s6a := rodataAt_of_memEq (hro5a.of_memEqOutside hmemGL2 (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_DIGS, RODATA_LO, BitVec.toNat_ofNat]; omega)) hmemW3
  obtain ⟨stGL3, cycGL3, s7, hstGL3_le, hcycGL3_le, hstGL3, hs7_pc, hs7_8, hs7_mem, hregGL3, hmemGL3⟩ :=
    dec_gl_loop hcodeU hcodeD 87 decGlLoCodeEq decGlLoPostEq (BitVec.ofNat 21 (2 ^ 21 - 0x24c)) 0xdb5ff0ef#32 rfl rfl
      (by rw [BitVec.add_assoc, show BitVec.ofNat 64 (4 * 95) + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 0x24c)) = -0xd0#64 by decide, BitVec.sub_eq_add_neg])
      11 (by decide) 4 7 (w3.toNat % BGS_M3) (by decide) (by decide) hr3_lt s6a hro6a hs6a_pc hs6a_8
      (by simp [hs6a, decSymW3Init.res, RegFile.get, E.eval])
      (by simp [hs6a, decSymW3Init.res, RegFile.get, E.eval])
  refine ⟨_, _, s7,
    by simp [decSymHiInit.res, decSymMidInit.res, decSymW3Init.res]; omega,
    by simp [decSymHiInit.res, decSymMidInit.res, decSymW3Init.res]; omega,
    ((((hstHi.trans hstGL1).trans hstMid).trans hstGL2).trans hstW3).trans hstGL3,
    hs7_pc, hs7_8, ?_, ?_, ?_⟩
  · intro ri h0 h5 h11 j
    have hri_lt := ri.isLt; have hj_lt := j.isLt
    by_cases hlt5 : ri.val < 5
    · rw [hmemGL3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_DIGS, BitVec.toNat_add]; omega),
        hmemW3,
        hmemGL2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_DIGS, BitVec.toNat_add]; omega),
        hmemMid]
      have h1 := hs5_mem (ri.val - 1) (by omega) j
      rw [show 1 + (ri.val - 1) = ri.val by omega] at h1; rw [h1]
      exact congrArg (fun x => BitVec.ofNat 64 (rglDigit x j)) (Fin.ext (decodeHMsg_rkGL_lt5 ans ri h0 hlt5).symm)
    · by_cases hlt7 : ri.val < 7
      · rw [hmemGL3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_DIGS, BitVec.toNat_add]; omega),
          hmemW3]
        have h1 := hs6_mem (ri.val - 6) (by omega) j
        rw [show 6 + (ri.val - 6) = ri.val by omega, Nat.div_div_eq_div_mul, ← pow_add,
          show 4 + (ri.val - 6) = ri.val - 2 by omega] at h1; rw [h1]
        exact congrArg (fun x => BitVec.ofNat 64 (rglDigit x j)) (Fin.ext (decodeHMsg_rkGL_lt7 ans ri h5 hlt5 hlt7).symm)
      · have h1 := hs7_mem (ri.val - 7) (by omega) j
        rw [show 7 + (ri.val - 7) = ri.val by omega] at h1; rw [h1]
        exact congrArg (fun x => BitVec.ofNat 64 (rglDigit x j)) (Fin.ext (decodeHMsg_rkGL_ge7 ans ri h11 hlt7).symm)
  · intro r hr
    rw [hregGL3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregW3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregGL2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMid r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregGL1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregHi r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_DIGS.toNat + 64, ADDR_DIGS.toNat + 704) (by simp)
    rw [hmemGL3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemW3 a,
      hmemGL2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemMid a,
      hmemGL1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemHi a]

/-- Phase 3 of `decode_hmsg` (`[98..118]`): round 5, round 11, epilogue, and `ret`. -/
private theorem decodeHMsg_phase3 {image : Image} {base : Word}
    (hcodeU : CodeAt image (base - 0xd0#64) CODE_unrank_shape)
    (hcodeD : CodeAt image base CODE_decode_hmsg)
    (s7 : MachineState) (hro7 : RodataAt s7) (hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 98))
    (sp : Word) (hspAl : sp.toNat % 8 = 0) (hspLo : 0x8000 ≤ sp.toNat) (hspHi : sp.toNat ≤ DATA_BASE.toNat)
    (hs7_2 : s7.getReg .x2 = sp + 0xffffffffffffffc0#64)
    (ans : BitVec 256)
    (hs7_8 : s7.getReg .x8 = BitVec.ofNat 64 (((ans.extractLsb' 192 64).toNat % BGS_M3) / BGS_NGL ^ 4)) :
    ∃ st cyc t,
      st ≤ 1300 ∧ cyc ≤ 1350 ∧
      Steps image s7 st cyc t ∧
      t.pc = s7.getMem (sp + 0xffffffffffffffc0#64) &&& ~~~1#64 ∧
      t.getReg .x1 = s7.getMem (sp + 0xffffffffffffffc0#64) ∧
      t.getReg .x2 = sp ∧
      t.getReg .x8 = s7.getMem (sp + 0xffffffffffffffc0#64 + 8#64) ∧
      t.getReg .x9 = s7.getMem (sp + 0xffffffffffffffc0#64 + 16#64) ∧
      t.getReg .x18 = s7.getMem (sp + 0xffffffffffffffc0#64 + 24#64) ∧
      t.getReg .x19 = s7.getMem (sp + 0xffffffffffffffc0#64 + 32#64) ∧
      t.getReg .x20 = s7.getMem (sp + 0xffffffffffffffc0#64 + 40#64) ∧
      (∀ j : Fin 5, t.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * 5 + 8 * j.val)) = BitVec.ofNat 64 (rgDigit (decodeHMsg ans).rkG5 j)) ∧
      (∀ j : Fin 4, t.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * 11 + 8 * j.val)) = BitVec.ofNat 64 (rlDigit (decodeHMsg ans).rkL j)) ∧
      RegsPreserved (.x1 :: .x2 :: .x8 :: .x9 :: .x18 :: .x19 :: .x20 :: decodeHMsgClob) s7 t ∧
      MemEqOutside [(ADDR_DIGS.toNat + 320, ADDR_DIGS.toNat + 360),
                    (ADDR_DIGS.toNat + 704, ADDR_DIGS.toNat + 736)] s7 t := by
  set w3 := ans.extractLsb' 192 64
  have hsp_lt : sp.toNat < MEMORY_BYTES := lt_of_le_of_lt hspHi (by decide)
  have hbm3_lt : BGS_M3 < 2 ^ 64 := by decide
  have hr3_lt : w3.toNat % BGS_M3 < 2 ^ 64 := lt_trans (Nat.mod_lt _ bgs_m3_pos) hbm3_lt
  have hr3_div4_lt : (w3.toNat % BGS_M3) / BGS_NGL ^ 4 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hr3_lt
  -- 7. Round 5 (`rkG5`, `[98..104]`)
  have hsubG5 : CodeAt image (base + BitVec.ofNat 64 (4 * 98)) decBlkG5Pre := by
    simpa [decBlkG5Pre] using CodeAt.sub hcodeD 98 6 (by decide)
  have hstG5 := symRun_reloc decSymG5Pre decIndepG5Pre hsubG5 s7 hs7_pc
    (by simp [Result.obligs, decSymG5Pre.res, Oblig.all])
  set s7a := decSymG5Pre.res.st.toState s7 (decSymG5Pre.res.pc.eval s7 + ((base + BitVec.ofNat 64 (4 * 98)) - 0x1000#64)) with hs7a
  have hs7a_pc : s7a.pc = base + BitVec.ofNat 64 (4 * 104) := by
    simp only [hs7a, SymState.toState_pc, decSymG5Pre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregG5 : RegsPreserved [.x7, .x8, .x10, .x11, .x12] s7 s7a := SymState.regsPreserved (by decide) s7 _
  have hmemG5 : ∀ a, s7a.getMem a = s7.getMem a := SymState.memEq_of_nil decMemNilG5Pre s7 _
  have hs7a_8 : s7a.getReg .x8 = BitVec.ofNat 64 ((w3.toNat % BGS_M3) / (BGS_NGL ^ 4 * BGS_NG)) := by
    rw [hs7a, SymState.toState_getReg]; simp only [decSymG5Pre.res, RegFile.get, E.eval, BinOp.eval, hs7_8]
    rw [rv64_divu_ofNat _ BGS_NG hr3_div4_lt (by decide) (by decide), Nat.div_div_eq_div_mul]
  have hs7a_11 : s7a.getReg .x11 = BitVec.ofNat 64 (decodeHMsg ans).rkG5.val := by
    rw [decodeHMsg_rkG5]
    rw [hs7a, SymState.toState_getReg]; simp only [decSymG5Pre.res, RegFile.get, E.eval, BinOp.eval, hs7_8]
    exact rv64_remu_ofNat _ BGS_NG hr3_div4_lt (by decide) (by decide)
  have hfJalG5 : fetch image s7a = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 0x270)))) := by
    rw [CodeAt.fetch_at hcodeD 104 0xd91ff0ef#32 rfl s7a hs7a_pc]; rfl
  have hstJalG5 := Steps.of_jal_ra hfJalG5
  set s7b := (s7a.setReg .x1 (s7a.pc + 4#64)).setPC (s7a.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 0x270))) with hs7b
  have hs7b_pc : s7b.pc = base - 0xd0#64 := by
    change s7a.pc + signExtend21 _ = _; rw [hs7a_pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 104) + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 0x270)) = -0xd0#64 by decide, BitVec.sub_eq_add_neg]
  have hs7b_ra : s7b.getReg .x1 = base + BitVec.ofNat 64 (4 * 105) := by
    rw [hs7b, jal_getReg_x1, hs7a_pc, BitVec.add_assoc]; rfl
  have hro7b : RodataAt s7b := rodataAt_of_memEq (rodataAt_of_memEq hro7 hmemG5) (fun a => by rw [hs7b, jal_getMem])
  obtain ⟨stUG5, s8, hstUG5_le, hstUG5, hs8_pc, hs8_mem, hregUG5, hmemUG5⟩ :=
    unrankShape_spec hcodeU s7b hro7b hs7b_pc ⟨2, by decide⟩ (decodeHMsg ans).rkG5.val (lt_trans (decodeHMsg ans).rkG5.isLt (by decide))
      (ADDR_DIGS + 320#64) (by decide) (by decide)
      (by rw [hs7b, jal_getReg_ne _ _ _ (by decide)]; simp [hs7a, decSymG5Pre.res, RegFile.get, E.eval])
      (by rw [hs7b, jal_getReg_ne _ _ _ (by decide), hs7a_11])
      (by rw [hs7b, jal_getReg_ne _ _ _ (by decide)]; simp [hs7a, decSymG5Pre.res, RegFile.get, E.eval, ADDR_DIGS])
  rw [hs7b_ra, decRetAlign hcodeD 105 (by decide)] at hs8_pc
  -- 8. Round 11 (`rkL`, `[105..110]`)
  have hsubL : CodeAt image (base + BitVec.ofNat 64 (4 * 105)) decBlkLPre := by
    simpa [decBlkLPre] using CodeAt.sub hcodeD 105 5 (by decide)
  have hstL := symRun_reloc decSymLPre decIndepLPre hsubL s8 hs8_pc
    (by simp [Result.obligs, decSymLPre.res, Oblig.all])
  set s8a := decSymLPre.res.st.toState s8 (decSymLPre.res.pc.eval s8 + ((base + BitVec.ofNat 64 (4 * 105)) - 0x1000#64)) with hs8a
  have hs8a_pc : s8a.pc = base + BitVec.ofNat 64 (4 * 110) := by
    simp only [hs8a, SymState.toState_pc, decSymLPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregL : RegsPreserved [.x7, .x10, .x11, .x12] s8 s8a := SymState.regsPreserved (by decide) s8 _
  have hmemL : ∀ a, s8a.getMem a = s8.getMem a := SymState.memEq_of_nil decMemNilLPre s8 _
  have hs8_8 : s8.getReg .x8 = BitVec.ofNat 64 ((w3.toNat % BGS_M3) / (BGS_NGL ^ 4 * BGS_NG)) := by
    rw [hregUG5 .x8 (by decide), hs7b, jal_getReg_ne _ _ _ (by decide), hs7a_8]
  have hs8a_11 : s8a.getReg .x11 = BitVec.ofNat 64 (decodeHMsg ans).rkL.val := by
    rw [decodeHMsg_rkL]
    rw [hs8a, SymState.toState_getReg]; simp only [decSymLPre.res, RegFile.get, E.eval, BinOp.eval, hs8_8]
    exact rv64_remu_ofNat _ BGS_NL (lt_of_le_of_lt (Nat.div_le_self _ _) hr3_lt) (by decide) (by decide)
  have hfJalL : fetch image s8a = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 0x288)))) := by
    rw [CodeAt.fetch_at hcodeD 110 0xd79ff0ef#32 rfl s8a hs8a_pc]; rfl
  have hstJalL := Steps.of_jal_ra hfJalL
  set s8b := (s8a.setReg .x1 (s8a.pc + 4#64)).setPC (s8a.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 0x288))) with hs8b
  have hs8b_pc : s8b.pc = base - 0xd0#64 := by
    change s8a.pc + signExtend21 _ = _; rw [hs8a_pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 110) + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 0x288)) = -0xd0#64 by decide, BitVec.sub_eq_add_neg]
  have hs8b_ra : s8b.getReg .x1 = base + BitVec.ofNat 64 (4 * 111) := by
    rw [hs8b, jal_getReg_x1, hs8a_pc, BitVec.add_assoc]; rfl
  have hro8b : RodataAt s8b := rodataAt_of_memEq (rodataAt_of_memEq (hro7b.of_memEqOutside hmemUG5 (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_DIGS, RODATA_LO, shapeLen, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) hmemL)
    (fun a => by rw [hs8b, jal_getMem])
  obtain ⟨stUL, s9, hstUL_le, hstUL, hs9_pc, hs9_mem, hregUL, hmemUL⟩ :=
    unrankShape_spec hcodeU s8b hro8b hs8b_pc ⟨3, by decide⟩ (decodeHMsg ans).rkL.val (lt_trans (decodeHMsg ans).rkL.isLt (by decide))
      (ADDR_DIGS + 704#64) (by decide) (by decide)
      (by rw [hs8b, jal_getReg_ne _ _ _ (by decide)]; simp [hs8a, decSymLPre.res, RegFile.get, E.eval])
      (by rw [hs8b, jal_getReg_ne _ _ _ (by decide), hs8a_11])
      (by rw [hs8b, jal_getReg_ne _ _ _ (by decide)]; simp [hs8a, decSymLPre.res, RegFile.get, E.eval, ADDR_DIGS])
  rw [hs8b_ra, decRetAlign hcodeD 111 (by decide)] at hs9_pc
  -- 9. Epilogue (`[111..117]`) + `ret` (`[118]`)
  have hmem79 : MemEqOutside [(ADDR_DIGS.toNat + 320, ADDR_DIGS.toNat + 360),
                              (ADDR_DIGS.toNat + 704, ADDR_DIGS.toNat + 736)] s7 s9 := by
    intro a ha
    have h1 := ha (ADDR_DIGS.toNat + 320, ADDR_DIGS.toNat + 360) (by simp)
    have h2 := ha (ADDR_DIGS.toNat + 704, ADDR_DIGS.toNat + 736) (by simp)
    rw [hmemUL a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_DIGS, shapeLen, BitVec.toNat_add, BitVec.toNat_ofNat] at h2 ⊢; omega),
      hs8b, jal_getMem, hmemL a,
      hmemUG5 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_DIGS, shapeLen, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 ⊢; omega),
      hs7b, jal_getMem, hmemG5 a]
  have hmem79_sp : ∀ off : Nat, off ≤ 40 →
      s9.getMem (sp + 0xffffffffffffffc0#64 + BitVec.ofNat 64 off) =
        s7.getMem (sp + 0xffffffffffffffc0#64 + BitVec.ofNat 64 off) := fun off hoff =>
    hmem79 _ (fun rng hrng => by
      have hspOff := sp64_add_toNat sp hspLo hspHi off hoff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> (right; simp only [ADDR_DIGS, BitVec.toNat_ofNat]; omega))
  have hs9_2 : s9.getReg .x2 = sp + 0xffffffffffffffc0#64 := by
    rw [hregUL .x2 (by decide), hs8b, jal_getReg_ne _ _ _ (by decide), hregL .x2 (by decide),
      hregUG5 .x2 (by decide), hs7b, jal_getReg_ne _ _ _ (by decide), hregG5 .x2 (by decide), hs7_2]
  have hsubEp : CodeAt image (base + BitVec.ofNat 64 (4 * 111)) decBlkEp := by
    simpa [decBlkEp] using CodeAt.sub hcodeD 111 7 (by decide)
  have hoblEp : decSymEp.res.obligs s9 := by
    simp only [Result.obligs, decSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9_2,
      BitVec.add_zero, and_true, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply accessValid_of_nat <;> (have := sp64_add_toNat sp hspLo hspHi 40 (by decide); rw [this]; omega)
    · apply accessValid_of_nat <;> (have := sp64_add_toNat sp hspLo hspHi 32 (by decide); rw [this]; omega)
    · apply accessValid_of_nat <;> (have := sp64_add_toNat sp hspLo hspHi 24 (by decide); rw [this]; omega)
    · apply accessValid_of_nat <;> (have := sp64_add_toNat sp hspLo hspHi 16 (by decide); rw [this]; omega)
    · apply accessValid_of_nat <;> (have := sp64_add_toNat sp hspLo hspHi 8 (by decide); rw [this]; omega)
    · apply accessValid_of_nat <;> (have := sp64_add_toNat sp hspLo hspHi 0 (by decide); simp only [BitVec.add_zero, Nat.add_zero] at this; rw [this]; omega)
  have hstEp := symRun_reloc decSymEp decIndepEp hsubEp s9 hs9_pc hoblEp
  set s10 := decSymEp.res.st.toState s9 (decSymEp.res.pc.eval s9 + ((base + BitVec.ofNat 64 (4 * 111)) - 0x1000#64)) with hs10
  have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 118) := by
    simp only [hs10, SymState.toState_pc, decSymEp.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregEp : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20] s9 s10 := SymState.regsPreserved (by decide) s9 _
  have hmemEp : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil decMemNilEp s9 _
  have hret := Steps.of_ret hcodeD 118 rfl s10 hs10_pc
  have hstUG5_b : stUG5 ≤ 560 := by simp [shapeLen, shapeSum] at hstUG5_le; omega
  have hstUL_b : stUL ≤ 610 := by simp [shapeLen, shapeSum] at hstUL_le; omega
  have hsp0 : s9.getMem (sp + 0xffffffffffffffc0#64) = s7.getMem (sp + 0xffffffffffffffc0#64) := by
    simpa only [BitVec.add_zero] using hmem79_sp 0 (by decide)
  refine ⟨_, _, s10.setPC (s10.getReg .x1 &&& ~~~1#64),
    by simp [decSymG5Pre.res, decSymLPre.res, decSymEp.res]; omega,
    by simp [decSymG5Pre.res, decSymLPre.res, decSymEp.res]; omega,
    ((((((hstG5.trans hstJalG5).trans hstUG5).trans hstL).trans hstJalL).trans hstUL).trans hstEp).trans hret,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s10.getReg .x1 &&& ~~~1#64 = _
    rw [hs10, SymState.toState_getReg]; simp only [decSymEp.res, RegFile.get, E.eval, Addr.eval, hs9_2, BitVec.add_zero, hsp0]
  · rw [MachineState.getReg_setPC]; rw [hs10, SymState.toState_getReg]; simp only [decSymEp.res, RegFile.get, E.eval, Addr.eval, hs9_2, BitVec.add_zero, hsp0]
  · rw [MachineState.getReg_setPC]; rw [hs10, SymState.toState_getReg]; simp only [decSymEp.res, RegFile.get, E.eval, BinOp.eval, hs9_2]
    rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 : Word) + 64#64 = 0#64 by decide, BitVec.add_zero]
  · rw [MachineState.getReg_setPC]; rw [hs10, SymState.toState_getReg]; simp only [decSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs9_2]; exact hmem79_sp 8 (by decide)
  · rw [MachineState.getReg_setPC]; rw [hs10, SymState.toState_getReg]; simp only [decSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs9_2]; exact hmem79_sp 16 (by decide)
  · rw [MachineState.getReg_setPC]; rw [hs10, SymState.toState_getReg]; simp only [decSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs9_2]; exact hmem79_sp 24 (by decide)
  · rw [MachineState.getReg_setPC]; rw [hs10, SymState.toState_getReg]; simp only [decSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs9_2]; exact hmem79_sp 32 (by decide)
  · rw [MachineState.getReg_setPC]; rw [hs10, SymState.toState_getReg]; simp only [decSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs9_2]; exact hmem79_sp 40 (by decide)
  · intro j
    rw [MachineState.getMem_setPC, hmemEp,
      hmemUL _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; have := j.isLt; simp [ADDR_DIGS, BitVec.toNat_add]; omega),
      hs8b, jal_getMem, hmemL]
    have h1 := hs8_mem j
    rw [BitVec.add_assoc, show (320#64 : Word) + BitVec.ofNat 64 (8 * j.val) = BitVec.ofNat 64 (64 * 5 + 8 * j.val) from
      by rw [show (320#64 : Word) = BitVec.ofNat 64 (64 * 5) from rfl, bv_ofNat_add], shapeDigits_eq] at h1
    exact h1
  · intro j
    rw [MachineState.getMem_setPC, hmemEp]
    have h1 := hs9_mem j
    rw [BitVec.add_assoc, show (704#64 : Word) + BitVec.ofNat 64 (8 * j.val) = BitVec.ofNat 64 (64 * 11 + 8 * j.val) from
      by rw [show (704#64 : Word) = BitVec.ofNat 64 (64 * 11) from rfl, bv_ofNat_add], shapeDigits_eq] at h1
    exact h1
  · intro r hr
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; simp)
    rw [MachineState.getReg_setPC,
      hregEp r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregUL r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs8b, jal_getReg_ne _ _ _ hr1,
      hregL r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregUG5 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs7b, jal_getReg_ne _ _ _ hr1,
      hregG5 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha; rw [MachineState.getMem_setPC, hmemEp a, hmem79 a ha]

/-- Full specification of `decode_hmsg` (`CODE_decode_hmsg`, 119 insns). -/
theorem decodeHMsg_spec {image : Image} {base : Word}
    (hcodeU : CodeAt image (base - 0xd0#64) CODE_unrank_shape)
    (hcodeD : CodeAt image base CODE_decode_hmsg)
    (s : MachineState) (hro : RodataAt s) (hpc : s.pc = base)
    (sp : Word) (hsp : s.getReg .x2 = sp) (hspAl : sp.toNat % 8 = 0)
    (hspLo : 0x8000 ≤ sp.toNat) (hspHi : sp.toNat ≤ DATA_BASE.toNat)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_DIG = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = ans.extractLsb' 192 64) :
    ∃ st cyc t,
      st ≤ 6500 ∧ cyc ≤ 7000 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      DecodedInMem t (decodeHMsg ans) ∧
      RegsPreserved decodeHMsgClob s t ∧
      MemEqOutside [(0x1100, 0x1500), (sp.toNat - 64, sp.toNat)] s t := by
  obtain ⟨st1, cyc1, s4, hst1, hcyc1, hrun1, hs4_pc, hs4_2, hs4_8,
    hs4_st0, hs4_st8, hs4_st16, hs4_st24, hs4_st32, hs4_st40,
    hs4_pos, hs4_uinit, hs4_edges, hs4_edge11, hs4_ow, hs4_r0, hreg1, hmem1⟩ :=
    decodeHMsg_phase1 hcodeU hcodeD s hro hpc sp hsp hspAl hspLo hspHi ans hm0 hm1 hm2
  have hro4 : RodataAt s4 := hro.of_memEqOutside hmem1 (fun rng hrng => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl <;> (simp only [RODATA_LO, DATA_BASE, BitVec.toNat_ofNat] at hspHi ⊢; omega))
  have hs4_dig3 : s4.getMem (ADDR_DIG + 24#64) = ans.extractLsb' 192 64 := by
    rw [hmem1 _ (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> (simp only [ADDR_DIG, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)), hm3]
  obtain ⟨st2, cyc2, s7, hst2, hcyc2, hrun2, hs7_pc, hs7_8, hs7_rgl, hreg2, hmem2⟩ :=
    decodeHMsg_phase2 hcodeU hcodeD s4 hro4 hs4_pc ans hs4_8 hs4_dig3
  have hro7 : RodataAt s7 := hro4.of_memEqOutside hmem2 (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_DIGS, RODATA_LO, BitVec.toNat_ofNat]; omega)
  have hs7_2 : s7.getReg .x2 = sp + 0xffffffffffffffc0#64 := by rw [hreg2 .x2 (by decide), hs4_2]
  obtain ⟨st3, cyc3, t, hst3, hcyc3, hrun3, ht_pc, ht_1, ht_2, ht_8, ht_9, ht_18, ht_19, ht_20,
    ht_rg, ht_rl, hreg3, hmem3⟩ :=
    decodeHMsg_phase3 hcodeU hcodeD s7 hro7 hs7_pc sp hspAl hspLo hspHi hs7_2 ans hs7_8
  have hmem47_sp : ∀ off : Nat, off ≤ 40 →
      s7.getMem (sp + 0xffffffffffffffc0#64 + BitVec.ofNat 64 off) =
        s4.getMem (sp + 0xffffffffffffffc0#64 + BitVec.ofNat 64 off) := fun off hoff =>
    hmem2 _ (fun rng hrng => by
      have hspOff := sp64_add_toNat sp hspLo hspHi off hoff
      simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_DIGS, BitVec.toNat_ofNat]; omega)
  have hs7_st0 : s7.getMem (sp + 0xffffffffffffffc0#64) = s.getReg .x1 := by
    have := hmem47_sp 0 (by decide); simp only [BitVec.add_zero] at this; rw [this, hs4_st0]
  have hmem4t_lo : ∀ a : Word, a.toNat < ADDR_DIGS.toNat + 64 → t.getMem a = s4.getMem a := fun a ha => by
    rw [hmem3 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> (left; omega)),
      hmem2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; omega)]
  refine ⟨st1 + st2 + st3, cyc1 + cyc2 + cyc3, t, by omega, by omega,
    (hrun1.trans hrun2).trans hrun3, by rw [ht_pc, hs7_st0], ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ht_rg, ht_rl⟩
    · rw [hmem4t_lo _ (by decide), hs4_pos]
    · rw [hmem4t_lo _ (by decide), hs4_uinit]
    · intro r; rw [hmem4t_lo _ (by have := r.isLt; simp [ADDR_EDGES, ADDR_DIGS, BitVec.toNat_add]; omega), hs4_edges r]
    · rw [hmem4t_lo _ (by decide), hs4_edge11]
    · intro ri; rw [hmem4t_lo _ (by have := ri.isLt; simp [ADDR_OWNERS, ADDR_DIGS, BitVec.toNat_add]; omega), hs4_ow ri]
    · intro j; rw [hmem4t_lo _ (by have := j.isLt; simp [ADDR_DIGS, BitVec.toNat_add]; omega), hs4_r0 j]
    · intro ri h0 h5 h11 j
      rw [hmem3 _ (fun rng hrng => by
        have := ri.isLt; have := j.isLt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl
        · simp only [ADDR_DIGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · left; simp only [ADDR_DIGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      exact hs7_rgl ri h0 h5 h11 j
  · intro r hr
    by_cases hr1 : r = .x1
    · subst hr1; rw [ht_1, hs7_st0]
    · by_cases hr2 : r = .x2
      · subst hr2; rw [ht_2, hsp]
      · by_cases hr8 : r = .x8
        · subst hr8; rw [ht_8, hmem47_sp 8 (by decide), hs4_st8]
        · by_cases hr9 : r = .x9
          · subst hr9; rw [ht_9, hmem47_sp 16 (by decide), hs4_st16]
          · by_cases hr18 : r = .x18
            · subst hr18; rw [ht_18, hmem47_sp 24 (by decide), hs4_st24]
            · by_cases hr19 : r = .x19
              · subst hr19; rw [ht_19, hmem47_sp 32 (by decide), hs4_st32]
              · by_cases hr20 : r = .x20
                · subst hr20; rw [ht_20, hmem47_sp 40 (by decide), hs4_st40]
                · have hnot : r ∉ (.x1 :: .x2 :: .x8 :: .x9 :: .x18 :: .x19 :: .x20 :: decodeHMsgClob) := by
                    simp [hr1, hr2, hr8, hr9, hr18, hr19, hr20, hr]
                  rw [hreg3 r hnot,
                    hreg2 r (fun hm => hnot (reg_mem_of_subset rfl hm)),
                    hreg1 r (fun hm => hnot (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (0x1100, 0x1500) (by simp)
    rw [hmem3 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> (simp only [ADDR_DIGS, BitVec.toNat_ofNat]; omega)),
      hmem2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_DIGS, BitVec.toNat_ofNat]; omega),
      hmem1 a ha]

end ShrincsGolfCandidate.F5_2871.Machine.CommonSub
