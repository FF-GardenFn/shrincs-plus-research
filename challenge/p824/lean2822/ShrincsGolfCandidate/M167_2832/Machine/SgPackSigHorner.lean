import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields

/-!
# `M167_2832` `pack_sig` Horner Mixed-Radix Encoding (`SgPackSigHorner.lean`)

Proves `ps_horner_spec` (`CODE_pack_sig[151..210]`): encodes all 181 small digits in
`ADDR_SMALL_DIGS` into 44 32-bit limbs at `ADDR_SMALL_LIMBS` whose `FracCodec.ofLimbs`
equals `FracCodec.encode smallRadList (smallDigitsOf p)`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSigHorner

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigR0
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Pure Mixed-Radix & `muladd_limbs32` Call Helper -/

private theorem bv_not_slt_zero {n : Nat} (hn : n < 2 ^ 63) :
    (!(BitVec.ofNat 64 n).slt 0#64) = true := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    show (0#64 : Word).toNat = 0 from rfl, Bool.not_eq_true', decide_eq_false_iff_not]
  split_ifs <;> omega

private def tailVal (p : ParsedSig) (k : Nat) : Nat :=
  FracCodec.encode (smallRadList.drop k) ((smallDigitsOf p).drop k)

private theorem smallRadList_getD_val :
    (∀ k < 10, smallRadList.getD k 0 = smallHeadRad k ∧ smallHeadRad k ≤ 2721772) ∧
    (∀ k, 10 ≤ k → k < 15 → smallRadList.getD k 0 = 146) ∧
    (∀ k, 15 ≤ k → k < 181 → smallRadList.getD k 0 = 136) := by
  have hget : ∀ (l1 l2 : List Nat) (k : Nat),
      (l1 ++ l2).getD k 0 = if k < l1.length then l1.getD k 0 else l2.getD (k - l1.length) 0 := by
    intro l1 l2 k; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; refine ⟨rfl, ?_⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k' <;> first | omega | decide
  · intro k hk1 hk2; unfold smallRadList
    rw [hget]; simp only [List.length_cons, List.length_nil, show ¬ (k < 10) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_STEP1, show k - 10 < 5 by omega, ↓reduceIte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_STEP1, show k - 10 < 5 by omega, ↓reduceIte, Option.getD_some, HI_1]
  · intro k hk1 hk2; unfold smallRadList
    rw [hget]; simp only [List.length_cons, List.length_nil, show ¬ (k < 10) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_STEP1, show ¬ (k - 10 < 5) by omega, ↓reduceIte]
    by_cases h144 : k < 144
    · rw [hget]; simp only [List.length_replicate, N_CHAINS, show k - 10 - 5 < 129 by omega, ↓reduceIte]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_CHAINS, show k - 10 - 5 < 129 by omega, ↓reduceIte, Option.getD_some, HI_A]
    · rw [hget]; simp only [List.length_replicate, N_CHAINS, show ¬ (k - 10 - 5 < 129) by omega, ↓reduceIte]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_MERKLE_UNCARRY, show k - 10 - 5 - 129 < 37 by omega, ↓reduceIte, Option.getD_some, HI_A]

private theorem smallDigitsOf_len {p : ParsedSig} (hp : Encodable p) :
    (smallDigitsOf p).length = 181 := by
  have h := FracCodec.valid_length (smallDigitsOf_valid hp)
  rw [smallRadList_length] at h; exact h

private theorem smallDigitsOf_lt_rad {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 181) :
    (smallDigitsOf p).getD k 0 < smallRadList.getD k 0 := by
  have h := (FracCodec.valid_iff_getD smallRadList (smallDigitsOf p)).mp (smallDigitsOf_valid hp)
  exact h.2 k (by rw [smallDigitsOf_len hp]; exact hk)

private theorem tailVal_step {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 181) :
    tailVal p k = (smallDigitsOf p).getD k 0 + smallRadList.getD k 0 * tailVal p (k + 1) := by
  have hrl : k < smallRadList.length := by rw [smallRadList_length]; exact hk
  have hxl : k < (smallDigitsOf p).length := by rw [smallDigitsOf_len hp]; exact hk
  unfold tailVal
  rw [List.drop_eq_getElem_cons hrl, List.drop_eq_getElem_cons hxl, FracCodec.encode_cons]
  simp [List.getD_eq_getElem?_getD, hrl, hxl]

private theorem tailVal_181 (p : ParsedSig) : tailVal p 181 = 0 := by
  unfold tailVal; rw [List.drop_eq_nil_of_le (by rw [smallRadList_length])]; rfl

private theorem tailVal_lt {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k ≤ 181) :
    tailVal p k < 2 ^ (8 * SMALL_BYTES) := by
  have hsub : ∀ {rs xs : List Nat}, FracCodec.valid rs xs = true →
      ∀ j ≤ rs.length, FracCodec.encode (rs.drop j) (xs.drop j) < (rs.drop j).prod ∧
        (rs.drop j).prod ≤ rs.prod := by
    intro rs xs hv; induction rs generalizing xs with
    | nil => cases xs with
      | nil => intro j hj; simp at hj; subst hj; simp
      | cons _ _ => simp [FracCodec.valid] at hv
    | cons r rs ih => cases xs with
      | nil => simp [FracCodec.valid] at hv
      | cons x xs =>
        obtain ⟨hx, hv'⟩ := FracCodec.valid_cons.mp hv
        intro j hj
        cases j with
        | zero => exact ⟨FracCodec.encode_lt (FracCodec.valid_cons.mpr ⟨hx, hv'⟩), le_rfl⟩
        | succ j' =>
          obtain ⟨h1, h2⟩ := ih hv' j' (by simpa using hj)
          refine ⟨h1, le_trans h2 ?_⟩
          rw [List.prod_cons]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h1 := hsub (smallDigitsOf_valid hp) k (by rw [smallRadList_length]; exact hk)
  exact lt_trans (lt_of_lt_of_le h1.1 h1.2) smallRadList_prod_lt

private theorem ps_call_muladd {image : Image} (hc : PackSigCode image)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_muladd_limbs32)
    (D carry : Nat) (ls : List Nat) (hD : D ≤ 2 ^ 32) (hcarry : carry < 2 ^ 32)
    (hfit : FracCodec.ofLimbs ls * D + carry < 2 ^ (32 * 44))
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 carry)
    (hls : LimbsAt s ls) :
    ∃ (ls' : List Nat) (t : MachineState),
      Steps image s 403 535 t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * D + carry := by
  have hjal := sg_jal hc.ps idx w imm hw hdec s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)
  have hs1pc : s1.pc = SG_PC_muladd_limbs32 := by dsimp only [s1, MachineState.setPC]; rw [hpc, htgt]
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hst, htpc, htpr, htm, htls⟩ := muladdLimbs32_spec hc.mal D carry ls hD hcarry s1 hs1pc
    ((hs1r .x10 (by decide)).trans ha0) ((hs1r .x11 (by decide)).trans ha1)
    ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
  have hsp := FracCodec.mulAddLimbs32_spec D ls carry
  rw [hls.1] at hsp
  have hc0 : (FracCodec.mulAddLimbs32 D ls carry).2 = 0 := by
    by_contra hne
    have hge : 2 ^ (32 * 44) ≤ 2 ^ (32 * 44) * (FracCodec.mulAddLimbs32 D ls carry).2 :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    omega
  rw [hc0, Nat.mul_zero, Nat.add_zero] at hsp
  refine ⟨(FracCodec.mulAddLimbs32 D ls carry).1, t,
    Steps.of_eq (hjal.trans hst) (by decide) (by decide), ?_, ?_, fun a ha => (htm a ha).trans (hs1m a), htls, hsp⟩
  · rw [htpc]; dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
    have h4 : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + 4#64 = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [h4]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
    cases k with
    | zero =>
      have hev : (SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1))).toNat % 2 = 0 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_PC_pack_sig]; omega
      have h0 : (SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1))).getLsbD 0 = false := by
        rw [← BitVec.testBit_toNat, Nat.testBit_zero, hev]; rfl
      rw [h0]; rfl
    | succ k' => simp [hk, show (1#64 : Word).getLsbD (k' + 1) = false by
        rw [← BitVec.testBit_toNat, show (1#64 : Word).toNat = 1 from rfl, Nat.testBit_succ]; simp]
  · intro r hr
    have hne1 : r ≠ .x1 := fun h => hr (h ▸ List.mem_cons_self ..)
    have hnot : r ∉ [.x5, .x6, .x7, .x28, .x29] := fun h => hr (List.mem_cons_of_mem _ h)
    rw [htpr r hnot, hs1r r hne1]

/-! ### Horner Mixed-Radix Batches (`151..210`) -/

private def psH167Tail : List (BitVec 32) := (CODE_pack_sig.drop 151).take 7
private def psH167Init : List (BitVec 32) := (CODE_pack_sig.drop 159).take 3
private def psH167Body : List (BitVec 32) := (CODE_pack_sig.drop 162).take 16
private def psH167Step : List (BitVec 32) := (CODE_pack_sig.drop 179).take 2
private def psH241A    : List (BitVec 32) := (CODE_pack_sig.drop 181).take 7
private def psH241B    : List (BitVec 32) := (CODE_pack_sig.drop 189).take 10
private def psHHeadIni : List (BitVec 32) := (CODE_pack_sig.drop 200).take 3
private def psHHeadBdy : List (BitVec 32) := (CODE_pack_sig.drop 203).take 5
private def psHHeadStp : List (BitVec 32) := (CODE_pack_sig.drop 209).take 2

shrincs_block psH167TailSym := symRun {} psH167Tail 0x1000#64 10
shrincs_block psH167InitSym := symRun {} psH167Init 0x1000#64 6
shrincs_block psH167BodySym := symRun {} psH167Body 0x1000#64 20
shrincs_block psH167StepSym := symRun {} psH167Step 0x1000#64 4
shrincs_block psH241ASym    := symRun {} psH241A    0x1000#64 10
shrincs_block psH241BSym    := symRun {} psH241B    0x1000#64 14
shrincs_block psHHeadIniSym := symRun {} psHHeadIni 0x1000#64 6
shrincs_block psHHeadBdySym := symRun {} psHHeadBdy 0x1000#64 8
shrincs_block psHHeadStpSym := symRun {} psHHeadStp 0x1000#64 4

private theorem psIndepH167Tail : allPcIndep psH167Tail = true := rfl
private theorem psIndepH167Init : allPcIndep psH167Init = true := rfl
private theorem psIndepH167Body : allPcIndep psH167Body = true := rfl
private theorem psIndepH167Step : allPcIndep psH167Step = true := rfl
private theorem psIndepH241A    : allPcIndep psH241A    = true := rfl
private theorem psIndepH241B    : allPcIndep psH241B    = true := rfl
private theorem psIndepHHeadIni : allPcIndep psHHeadIni = true := rfl
private theorem psIndepHHeadBdy : allPcIndep psHHeadBdy = true := rfl
private theorem psIndepHHeadStp : allPcIndep psHHeadStp = true := rfl

private theorem psPresH167Tail : regFilePreserved [.x5, .x6, .x7, .x10, .x11] psH167TailSym.res.st.regs = true := rfl
private theorem psPresH167Init : regFilePreserved [.x9, .x18] psH167InitSym.res.st.regs = true := rfl
private theorem psPresH167Body : regFilePreserved [.x5, .x6, .x7, .x10, .x11] psH167BodySym.res.st.regs = true := rfl
private theorem psPresH167Step : regFilePreserved [.x9] psH167StepSym.res.st.regs = true := rfl
private theorem psPresH241A    : regFilePreserved [.x5, .x6, .x10, .x11] psH241ASym.res.st.regs = true := rfl
private theorem psPresH241B    : regFilePreserved [.x5, .x6, .x10, .x11] psH241BSym.res.st.regs = true := rfl
private theorem psPresHHeadIni : regFilePreserved [.x9, .x18] psHHeadIniSym.res.st.regs = true := rfl
private theorem psPresHHeadBdy : regFilePreserved [.x5, .x6, .x10, .x11] psHHeadBdySym.res.st.regs = true := rfl
private theorem psPresHHeadStp : regFilePreserved [.x9] psHHeadStpSym.res.st.regs = true := rfl

private theorem psMemH167Tail : psH167TailSym.res.st.mem = [] := rfl
private theorem psMemH167Init : psH167InitSym.res.st.mem = [] := rfl
private theorem psMemH167Body : psH167BodySym.res.st.mem = [] := rfl
private theorem psMemH167Step : psH167StepSym.res.st.mem = [] := rfl
private theorem psMemH241A    : psH241ASym.res.st.mem = [] := rfl
private theorem psMemH241B    : psH241BSym.res.st.mem = [] := rfl
private theorem psMemHHeadIni : psHHeadIniSym.res.st.mem = [] := rfl
private theorem psMemHHeadBdy : psHHeadBdySym.res.st.mem = [] := rfl
private theorem psMemHHeadStp : psHHeadStpSym.res.st.mem = [] := rfl

private theorem ps_h167_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) (hp : Encodable p) :
    ∀ (j : Nat), j ≤ 40 →
    ∀ (ls : List Nat) (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x288#64 →
      SmallDigsAt s p → LimbsAt s ls → FracCodec.ofLimbs ls = tailVal p (15 + 4 * (j + 1)) →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x18 = BitVec.ofNat 64 (136 ^ 4) →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ (ls' : List Nat) (st cyc : Nat) (t : MachineState),
        Steps image s st cyc t ∧ st ≤ 430 * (j + 1) ∧ cyc ≤ 570 * (j + 1) ∧
        t.pc = SG_PC_pack_sig + 0x2d4#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t ∧
        LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p 15 := by
  intro j; induction j with
  | zero =>
    intro _ ls s hpc hdg hls hval h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 0 <<< ((2#64 : Word).toNat % 64)) + 15#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + 120#64 := by decide
    have hstB := symRun_reloc psH167BodySym psIndepH167Body (CodeAt.sub hc.ps 162 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH167BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq]; decide)
    set s1 := psH167BodySym.res.st.toState s (psH167BodySym.res.pc.eval s + ((base + 0x288#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 178) := by
      rw [SymState.toState_pc]; dsimp only [psH167BodySym.res, E.eval]; exact bv_reloc_off base 0x288#64 0x1040#64 0x2c8#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH167Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH167Body s _
    set d0 := (smallDigitsOf p).getD 15 0
    set d1 := (smallDigitsOf p).getD 16 0
    set d2 := (smallDigitsOf p).getD 17 0
    set d3 := (smallDigitsOf p).getD 18 0
    have hd0 : d0 < 136 := by have h := smallDigitsOf_lt_rad hp 15 (by omega); rw [smallRadList_getD_val.2.2 15 (by omega) (by omega)] at h; exact h
    have hd1 : d1 < 136 := by have h := smallDigitsOf_lt_rad hp 16 (by omega); rw [smallRadList_getD_val.2.2 16 (by omega) (by omega)] at h; exact h
    have hd2 : d2 < 136 := by have h := smallDigitsOf_lt_rad hp 17 (by omega); rw [smallRadList_getD_val.2.2 17 (by omega) (by omega)] at h; exact h
    have hd3 : d3 < 136 := by have h := smallDigitsOf_lt_rad hp 18 (by omega); rw [smallRadList_getD_val.2.2 18 (by omega) (by omega)] at h; exact h
    set chunk := ((d3 * 136 + d2) * 136 + d1) * 136 + d0
    have hchunkLt : chunk < 136 ^ 4 := by omega
    have htv15 : tailVal p 15 = tailVal p 19 * 136 ^ 4 + chunk := by
      rw [tailVal_step hp 15 (by omega), tailVal_step hp 16 (by omega), tailVal_step hp 17 (by omega), tailVal_step hp 18 (by omega),
        smallRadList_getD_val.2.2 15 (by omega) (by omega), smallRadList_getD_val.2.2 16 (by omega) (by omega),
        smallRadList_getD_val.2.2 17 (by omega) (by omega), smallRadList_getD_val.2.2 18 (by omega) (by omega)]
      dsimp only [chunk, d0, d1, d2, d3]; ring
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 chunk := by
      rw [SymState.toState_getReg]; dsimp only [psH167BodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [h19, h9, hptrEq,
        show (ADDR_SMALL_DIGS + 120#64 + 24#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 18) from by decide,
        show (ADDR_SMALL_DIGS + 120#64 + 16#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 17) from by decide,
        show (ADDR_SMALL_DIGS + 120#64 + 8#64 : Word)  = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 16) from by decide,
        show (ADDR_SMALL_DIGS + 120#64 : Word)         = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 15) from by decide,
        hdg 18 (by decide), hdg 17 (by decide), hdg 16 (by decide), hdg 15 (by decide)]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hfit : FracCodec.ofLimbs ls * 136 ^ 4 + chunk < 2 ^ (32 * 44) := by
      rw [hval, ← htv15]; exact lt_trans (tailVal_lt hp 15 (by decide)) (by decide)
    obtain ⟨ls', s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 178 0xebdfe0ef#32 0x1feebc#21 rfl rfl (by decide) (136 ^ 4) chunk ls (by decide) (by omega) hfit
        s1 hs1pc (by rw [SymState.toState_getReg]; dsimp only [psH167BodySym.res, RegFile.get, E.eval, BinOp.eval]; exact h18)
        hs1_11 ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psH167StepSym psIndepH167Step (CodeAt.sub hc.ps 179 2 (by decide)) s2 hs2pc (by trivial)
    set t := psH167StepSym.res.st.toState s2 (psH167StepSym.res.pc.eval s2 + ((base + 0x2cc#64) - 0x1000#64))
    have htpc : t.pc = base + 0x2d4#64 := by
      rw [SymState.toState_pc]; dsimp only [psH167StepSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x2cc#64 0x1008#64 0x2d4#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresH167Step s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH167Step s2 _
    exact ⟨ls', _, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega,
      by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a)),
      ⟨hs2ls.1, hs2ls.2.1, fun i hi => (htm2 _).trans (hs2ls.2.2 i hi)⟩, by rw [hs2val, hval, ← htv15]⟩
  | succ j' ih =>
    intro hj ls s hpc hdg hls hval h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    set idx := 15 + 4 * (j' + 1)
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 (j' + 1) <<< ((2#64 : Word).toNat % 64)) + 15#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) := by
      apply congrArg (ADDR_SMALL_DIGS + ·); apply BitVec.eq_of_toNat_eq
      rw [show (2#64 : Word).toNat % 64 = 2 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hptrOff : ∀ off : Nat, off ≤ 3 → ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 (8 * off) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off)) := fun off ho => by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hptrN : ∀ off : Nat, off ≤ 3 → (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off))).toNat = 0x1a00 + 8 * (idx + off) :=
      fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hptr0 : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx)).toNat = 0x1a00 + 8 * idx := by simpa using hptrN 0 (by omega)
    have hstB := symRun_reloc psH167BodySym psIndepH167Body (CodeAt.sub hc.ps 162 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH167BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq,
            show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
            show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
            hptrOff 3 (by omega), hptrOff 2 (by omega), hptrOff 1 (by omega)]
          simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hptr0]; omega) (by rw [hptr0]; omega),
                 bgsAccessValid8 (by rw [hptrN 1 (by omega)]; omega) (by rw [hptrN 1 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 2 (by omega)]; omega) (by rw [hptrN 2 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 3 (by omega)]; omega) (by rw [hptrN 3 (by omega)]; omega)⟩)
    set s1 := psH167BodySym.res.st.toState s (psH167BodySym.res.pc.eval s + ((base + 0x288#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 178) := by
      rw [SymState.toState_pc]; dsimp only [psH167BodySym.res, E.eval]; exact bv_reloc_off base 0x288#64 0x1040#64 0x2c8#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH167Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH167Body s _
    set d0 := (smallDigitsOf p).getD idx 0
    set d1 := (smallDigitsOf p).getD (idx + 1) 0
    set d2 := (smallDigitsOf p).getD (idx + 2) 0
    set d3 := (smallDigitsOf p).getD (idx + 3) 0
    have hd0 : d0 < 136 := by have h := smallDigitsOf_lt_rad hp idx (by omega); rw [smallRadList_getD_val.2.2 idx (by omega) (by omega)] at h; exact h
    have hd1 : d1 < 136 := by have h := smallDigitsOf_lt_rad hp (idx + 1) (by omega); rw [smallRadList_getD_val.2.2 (idx + 1) (by omega) (by omega)] at h; exact h
    have hd2 : d2 < 136 := by have h := smallDigitsOf_lt_rad hp (idx + 2) (by omega); rw [smallRadList_getD_val.2.2 (idx + 2) (by omega) (by omega)] at h; exact h
    have hd3 : d3 < 136 := by have h := smallDigitsOf_lt_rad hp (idx + 3) (by omega); rw [smallRadList_getD_val.2.2 (idx + 3) (by omega) (by omega)] at h; exact h
    set chunk := ((d3 * 136 + d2) * 136 + d1) * 136 + d0
    have hchunkLt : chunk < 136 ^ 4 := by omega
    have htv : tailVal p idx = tailVal p (idx + 4) * 136 ^ 4 + chunk := by
      rw [tailVal_step hp idx (by omega), tailVal_step hp (idx + 1) (by omega),
        tailVal_step hp (idx + 2) (by omega), tailVal_step hp (idx + 3) (by omega),
        smallRadList_getD_val.2.2 idx (by omega) (by omega), smallRadList_getD_val.2.2 (idx + 1) (by omega) (by omega),
        smallRadList_getD_val.2.2 (idx + 2) (by omega) (by omega), smallRadList_getD_val.2.2 (idx + 3) (by omega) (by omega)]
      dsimp only [chunk, d0, d1, d2, d3]; ring
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 chunk := by
      rw [SymState.toState_getReg]; dsimp only [psH167BodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [h19, h9, hptrEq,
        show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
        show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
        hptrOff 3 (by omega), hptrOff 2 (by omega), hptrOff 1 (by omega),
        hdg (idx + 3) (by unfold SMALL_DIGITS; omega), hdg (idx + 2) (by unfold SMALL_DIGITS; omega),
        hdg (idx + 1) (by unfold SMALL_DIGITS; omega), hdg idx (by unfold SMALL_DIGITS; omega)]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hidx4 : idx + 4 = 15 + 4 * (j' + 1 + 1) := by omega
    have hfit : FracCodec.ofLimbs ls * 136 ^ 4 + chunk < 2 ^ (32 * 44) := by
      rw [hval, ← hidx4, ← htv]; exact lt_trans (tailVal_lt hp idx (by omega)) (by decide)
    obtain ⟨ls1, s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 178 0xebdfe0ef#32 0x1feebc#21 rfl rfl (by decide) (136 ^ 4) chunk ls (by decide) (by omega) hfit
        s1 hs1pc (by rw [SymState.toState_getReg]; dsimp only [psH167BodySym.res, RegFile.get, E.eval, BinOp.eval]; exact h18)
        hs1_11 ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psH167StepSym psIndepH167Step (CodeAt.sub hc.ps 179 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psH167StepSym.res.st.toState s2 (psH167StepSym.res.pc.eval s2 + ((base + 0x2cc#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (j' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j' := by
      rw [show BitVec.ofNat 64 (j' + 1) = BitVec.ofNat 64 j' + 1#64 from (bv_ofNat_add j' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x288#64 := by
      rw [SymState.toState_pc]; dsimp only [psH167StepSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]
        exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x2cc#64 0xfbc#64 0x288#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresH167Step s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH167Step s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 :=
      ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨ls', stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3, htls', htval'⟩ :=
      ih (by omega) ls1 s3 hs3pc
        (hdg.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; right; decide))
        ⟨hs2ls.1, hs2ls.2.1, fun i hi => (hs3m2 _).trans (hs2ls.2.2 i hi)⟩
        (by rw [hs2val, hval, ← hidx4, ← htv])
        (by rw [SymState.toState_getReg]; dsimp only [psH167StepSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x18 (by decide)).trans h18) ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨ls', _, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega,
      by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3, htls', htval'⟩

private theorem ps_hhead_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig) (hp : Encodable p) :
    ∀ (k : Nat), k ≤ 9 →
    ∀ (ls : List Nat) (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x32c#64 →
      RodataAt s → SmallDigsAt s p → LimbsAt s ls → FracCodec.ofLimbs ls = tailVal p (k + 1) →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = DATA_BASE + RO_SMALL_HEAD →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ (ls' : List Nat) (st cyc : Nat) (t : MachineState),
        Steps image s st cyc t ∧ st ≤ 420 * (k + 1) ∧ cyc ≤ 550 * (k + 1) ∧
        t.pc = SG_PC_pack_sig + 0x34c#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t ∧
        LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p 0 := by
  intro k; induction k with
  | zero =>
    intro _ ls s hpc hro hdg hls hval h9 h18 h19
    set base := SG_PC_pack_sig
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 203 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h18, h19, h9]; decide)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x32c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 208) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x32c#64 0x1014#64 0x340#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    have hr0 := smallRadList_getD_val.1 0 (by decide)
    have hd0 : (smallDigitsOf p).getD 0 0 < smallHeadRad 0 := by
      have h := smallDigitsOf_lt_rad hp 0 (by decide); rw [hr0.1] at h; exact h
    have htv0 : tailVal p 0 = tailVal p 1 * smallHeadRad 0 + (smallDigitsOf p).getD 0 0 := by
      rw [tailVal_step hp 0 (by decide), hr0.1]; ring
    have hfit : FracCodec.ofLimbs ls * smallHeadRad 0 + (smallDigitsOf p).getD 0 0 < 2 ^ (32 * 44) := by
      rw [hval, ← htv0]; exact lt_trans (tailVal_lt hp 0 (by decide)) (by decide)
    obtain ⟨ls', s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 208 0xe45fe0ef#32 0x1fee44#21 rfl rfl (by decide) (smallHeadRad 0) ((smallDigitsOf p).getD 0 0) ls
        (by omega) (by omega) hfit s1 hs1pc
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h18, h9, show (BitVec.ofNat 64 0 <<< ((3#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (8 * 0) from by decide]
            exact hro.smallHead 0 (by decide))
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h19, h9, show (BitVec.ofNat 64 0 <<< ((3#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (8 * 0) from by decide]
            exact hdg 0 (by decide))
        ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 209 2 (by decide)) s2 hs2pc (by trivial)
    set t := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x344#64) - 0x1000#64))
    have htpc : t.pc = base + 0x34c#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x344#64 0x1008#64 0x34c#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresHHeadStp s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    exact ⟨ls', _, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a)),
      ⟨hs2ls.1, hs2ls.2.1, fun i hi => (htm2 _).trans (hs2ls.2.2 i hi)⟩, by rw [hs2val, hval, ← htv0]⟩
  | succ k' ih =>
    intro hk ls s hpc hro hdg hls hval h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hsh8 : BitVec.ofNat 64 (k' + 1) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * (k' + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hroN : (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0xffffb0 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RO_SMALL_HEAD]; omega
    have hdgN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0x1a00 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 203 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h18, h19, h9, hsh8]; simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hdgN]; omega) (by rw [hdgN]; omega),
                 bgsAccessValid8 (by rw [hroN]; omega) (by rw [hroN]; omega)⟩)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x32c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 208) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x32c#64 0x1014#64 0x340#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    have hrk := smallRadList_getD_val.1 (k' + 1) (by omega)
    have hdk : (smallDigitsOf p).getD (k' + 1) 0 < smallHeadRad (k' + 1) := by
      have h := smallDigitsOf_lt_rad hp (k' + 1) (by omega); rw [hrk.1] at h; exact h
    have htvk : tailVal p (k' + 1) = tailVal p (k' + 2) * smallHeadRad (k' + 1) + (smallDigitsOf p).getD (k' + 1) 0 := by
      rw [tailVal_step hp (k' + 1) (by omega), hrk.1]; ring
    have hfit : FracCodec.ofLimbs ls * smallHeadRad (k' + 1) + (smallDigitsOf p).getD (k' + 1) 0 < 2 ^ (32 * 44) := by
      rw [hval, ← htvk]; exact lt_trans (tailVal_lt hp (k' + 1) (by omega)) (by decide)
    obtain ⟨ls1, s2, hstM, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
      ps_call_muladd hc 208 0xe45fe0ef#32 0x1fee44#21 rfl rfl (by decide) (smallHeadRad (k' + 1)) ((smallDigitsOf p).getD (k' + 1) 0) ls
        (by omega) (by omega) hfit s1 hs1pc
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h18, h9, hsh8]; exact hro.smallHead (k' + 1) (by omega))
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadBdySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [h19, h9, hsh8]; exact hdg (k' + 1) (by unfold SMALL_DIGITS; omega))
        ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 209 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x344#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (k' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k' := by
      rw [show BitVec.ofNat 64 (k' + 1) = BitVec.ofNat 64 k' + 1#64 from (bv_ofNat_add k' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x32c#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]
        exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x344#64 0xfe8#64 0x32c#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresHHeadStp s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 :=
      ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨ls', stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3, htls', htval'⟩ :=
      ih (by omega) ls1 s3 hs3pc
        (hro.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; decide))
        (hdg.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; right; decide))
        ⟨hs2ls.1, hs2ls.2.1, fun i hi => (hs3m2 _).trans (hs2ls.2.2 i hi)⟩
        (by rw [hs2val, hval, ← htvk])
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadStpSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x18 (by decide)).trans h18) ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨ls', _, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3, htls', htval'⟩

theorem ps_horner_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig) (hp : Encodable p)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x25c#64)
    (hro : RodataAt s) (hdg : SmallDigsAt s p)
    (hls : LimbsAt s (List.replicate 44 0)) (hval0 : FracCodec.ofLimbs (List.replicate 44 0) = 0)
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ (ls' : List Nat) (st cyc : Nat) (t : MachineState),
      Steps image s st cyc t ∧ st ≤ 24000 ∧ cyc ≤ 32000 ∧
      t.pc = SG_PC_pack_sig + 0x34c#64 ∧
      RegsPreserved (.x9 :: .x18 :: callerClob) s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = FracCodec.encode smallRadList (smallDigitsOf p) := by
  set base := SG_PC_pack_sig
  -- A. 136^2 tail (d[179], d[180])
  have hstA := symRun_reloc psH167TailSym psIndepH167Tail (CodeAt.sub hc.ps 151 7 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, psH167TailSym.res, Oblig.holds, Addr.eval, E.eval]; rw [h19]; decide)
  set s1 := psH167TailSym.res.st.toState s (psH167TailSym.res.pc.eval s + ((base + 0x25c#64) - 0x1000#64))
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 158) := by
    rw [SymState.toState_pc]; dsimp only [psH167TailSym.res, E.eval]; exact bv_reloc_off base 0x25c#64 0x101c#64 0x278#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH167Tail s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH167Tail s _
  set d179 := (smallDigitsOf p).getD 179 0
  set d180 := (smallDigitsOf p).getD 180 0
  have hd179 : d179 < 136 := by have h := smallDigitsOf_lt_rad hp 179 (by omega); rw [smallRadList_getD_val.2.2 179 (by omega) (by omega)] at h; exact h
  have hd180 : d180 < 136 := by have h := smallDigitsOf_lt_rad hp 180 (by omega); rw [smallRadList_getD_val.2.2 180 (by omega) (by omega)] at h; exact h
  have htv179 : tailVal p 179 = d180 * 136 + d179 := by
    rw [tailVal_step hp 179 (by decide), tailVal_step hp 180 (by decide), tailVal_181,
      smallRadList_getD_val.2.2 179 (by decide) (by decide), smallRadList_getD_val.2.2 180 (by decide) (by decide)]
    dsimp only [d179, d180]; ring
  obtain ⟨ls1, s2, hstM1, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val⟩ :=
    ps_call_muladd hc 158 0xf0dfe0ef#32 0x1fef0c#21 rfl rfl (by decide) (136 ^ 2) (d180 * 136 + d179) (List.replicate 44 0)
      (by decide) (by omega) (by rw [hval0]; omega) s1 hs1pc
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psH167TailSym.res, RegFile.get, E.eval]; decide))
      (by rw [SymState.toState_getReg]; dsimp only [psH167TailSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
          rw [h19, show (ADDR_SMALL_DIGS + 1440#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 180) from by decide,
            show (ADDR_SMALL_DIGS + 1432#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 179) from by decide,
            hdg 180 (by decide), hdg 179 (by decide)]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
      ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
  have hs2pr : RegsPreserved callerClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
  have hs2m : MemEqOutside [(0x1800, 0x1960)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
  -- B. 41 x 136^4 loop
  have hstI1 := symRun_reloc psH167InitSym psIndepH167Init (CodeAt.sub hc.ps 159 3 (by decide)) s2 hs2pc (by trivial)
  set s3 := psH167InitSym.res.st.toState s2 (psH167InitSym.res.pc.eval s2 + ((base + 0x27c#64) - 0x1000#64))
  have hs3pc : s3.pc = base + 0x288#64 := by
    rw [SymState.toState_pc]; dsimp only [psH167InitSym.res, E.eval]; exact bv_reloc_off base 0x27c#64 0x100c#64 0x288#64 (by decide)
  have hs3pr2 : RegsPreserved [.x9, .x18] s2 s3 := regsPreserved_of_sym psPresH167Init s2 _
  have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH167Init s2 _
  have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans (hs2m a ha)
  have hs3pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s3 := (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
  obtain ⟨ls2, stB, cycB, s4, hstB, hstBLe, hcycBLe, hs4pc, hs4pr3, hs4m3, hs4ls, hs4val⟩ :=
    ps_h167_loop hc p hp 40 le_rfl ls1 s3 hs3pc
      (hdg.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; right; decide))
      ⟨hs2ls.1, hs2ls.2.1, fun i hi => (hs3m2 _).trans (hs2ls.2.2 i hi)⟩
      (by rw [hs2val, hval0, Nat.zero_mul, Nat.zero_add, ← htv179])
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psH167InitSym.res, RegFile.get, E.eval]; decide))
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psH167InitSym.res, RegFile.get, E.eval]; decide)) ((hs3pr .x19 (by decide)).trans h19)
  have hs4m : MemEqOutside [(0x1800, 0x1960)] s s4 := hs3m.trans hs4m3
  have hs4pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s4 := hs3pr.sgComp (hs4pr3.sgWeaken (by decide))
  have hs4dg : SmallDigsAt s4 p := hdg.of_memEqOutside hs4m (fun r hr => by simp at hr; subst hr; right; decide)
  -- C. 146^2 (d[13], d[14])
  have hstC := symRun_reloc psH241ASym psIndepH241A (CodeAt.sub hc.ps 181 7 (by decide)) s4 hs4pc
    (by dsimp only [Result.obligs, Oblig.all, psH241ASym.res, Oblig.holds, Addr.eval, E.eval]; rw [(hs4pr .x19 (by decide)).trans h19]; decide)
  set s5 := psH241ASym.res.st.toState s4 (psH241ASym.res.pc.eval s4 + ((base + 0x2d4#64) - 0x1000#64))
  have hs5pc : s5.pc = base + BitVec.ofNat 64 (4 * 188) := by
    rw [SymState.toState_pc]; dsimp only [psH241ASym.res, E.eval]; exact bv_reloc_off base 0x2d4#64 0x101c#64 0x2f0#64 (by decide)
  have hs5pr4 : RegsPreserved [.x5, .x6, .x10, .x11] s4 s5 := regsPreserved_of_sym psPresH241A s4 _
  have hs5m4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil psMemH241A s4 _
  set d13 := (smallDigitsOf p).getD 13 0
  set d14 := (smallDigitsOf p).getD 14 0
  have hd13 : d13 < 146 := by have h := smallDigitsOf_lt_rad hp 13 (by omega); rw [smallRadList_getD_val.2.1 13 (by omega) (by omega)] at h; exact h
  have hd14 : d14 < 146 := by have h := smallDigitsOf_lt_rad hp 14 (by omega); rw [smallRadList_getD_val.2.1 14 (by omega) (by omega)] at h; exact h
  have htv13 : tailVal p 13 = tailVal p 15 * 146 ^ 2 + (d14 * 146 + d13) := by
    rw [tailVal_step hp 13 (by decide), tailVal_step hp 14 (by decide),
      smallRadList_getD_val.2.1 13 (by decide) (by decide), smallRadList_getD_val.2.1 14 (by decide) (by decide)]
    dsimp only [d13, d14]; ring
  obtain ⟨ls3, s6, hstM2, hs6pc, hs6pr5, hs6m5, hs6ls, hs6val⟩ :=
    ps_call_muladd hc 188 0xe95fe0ef#32 0x1fee94#21 rfl rfl (by decide) (146 ^ 2) (d14 * 146 + d13) ls2
      (by decide) (by omega) (by rw [hs4val, ← htv13]; exact lt_trans (tailVal_lt hp 13 (by decide)) (by decide)) s5 hs5pc
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psH241ASym.res, RegFile.get, E.eval]; decide))
      (by rw [SymState.toState_getReg]; dsimp only [psH241ASym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
          rw [(hs4pr .x19 (by decide)).trans h19,
            show (ADDR_SMALL_DIGS + 112#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 14) from by decide,
            show (ADDR_SMALL_DIGS + 104#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 13) from by decide,
            hs4dg 14 (by decide), hs4dg 13 (by decide)]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
      ⟨hs4ls.1, hs4ls.2.1, fun i hi => (hs5m4 _).trans (hs4ls.2.2 i hi)⟩
  have hs6m : MemEqOutside [(0x1800, 0x1960)] s s6 := hs4m.trans (fun a ha => (hs6m5 a ha).trans (hs5m4 a))
  have hs6pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s6 :=
    hs4pr.sgComp ((hs5pr4.sgWeaken (by decide)).sgComp (hs6pr5.sgWeaken (by decide)))
  have hs6dg : SmallDigsAt s6 p := hdg.of_memEqOutside hs6m (fun r hr => by simp at hr; subst hr; right; decide)
  -- D. 146^3 (d[10..12])
  have hstD := symRun_reloc psH241BSym psIndepH241B (CodeAt.sub hc.ps 189 10 (by decide)) s6 hs6pc
    (by dsimp only [Result.obligs, Oblig.all, psH241BSym.res, Oblig.holds, Addr.eval, E.eval]; rw [(hs6pr .x19 (by decide)).trans h19]; decide)
  set s7 := psH241BSym.res.st.toState s6 (psH241BSym.res.pc.eval s6 + ((base + 0x2f4#64) - 0x1000#64))
  have hs7pc : s7.pc = base + BitVec.ofNat 64 (4 * 199) := by
    rw [SymState.toState_pc]; dsimp only [psH241BSym.res, E.eval]; exact bv_reloc_off base 0x2f4#64 0x1028#64 0x31c#64 (by decide)
  have hs7pr6 : RegsPreserved [.x5, .x6, .x10, .x11] s6 s7 := regsPreserved_of_sym psPresH241B s6 _
  have hs7m6 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil psMemH241B s6 _
  set d10 := (smallDigitsOf p).getD 10 0
  set d11 := (smallDigitsOf p).getD 11 0
  set d12 := (smallDigitsOf p).getD 12 0
  have hd10 : d10 < 146 := by have h := smallDigitsOf_lt_rad hp 10 (by omega); rw [smallRadList_getD_val.2.1 10 (by omega) (by omega)] at h; exact h
  have hd11 : d11 < 146 := by have h := smallDigitsOf_lt_rad hp 11 (by omega); rw [smallRadList_getD_val.2.1 11 (by omega) (by omega)] at h; exact h
  have hd12 : d12 < 146 := by have h := smallDigitsOf_lt_rad hp 12 (by omega); rw [smallRadList_getD_val.2.1 12 (by omega) (by omega)] at h; exact h
  have htv10 : tailVal p 10 = tailVal p 13 * 146 ^ 3 + ((d12 * 146 + d11) * 146 + d10) := by
    rw [tailVal_step hp 10 (by decide), tailVal_step hp 11 (by decide), tailVal_step hp 12 (by decide),
      smallRadList_getD_val.2.1 10 (by decide) (by decide), smallRadList_getD_val.2.1 11 (by decide) (by decide),
      smallRadList_getD_val.2.1 12 (by decide) (by decide)]
    dsimp only [d10, d11, d12]; ring
  obtain ⟨ls4, s8, hstM3, hs8pc, hs8pr7, hs8m7, hs8ls, hs8val⟩ :=
    ps_call_muladd hc 199 0xe69fe0ef#32 0x1fee68#21 rfl rfl (by decide) (146 ^ 3) ((d12 * 146 + d11) * 146 + d10) ls3
      (by decide) (by omega) (by rw [hs6val, hs4val, ← htv13, ← htv10]; exact lt_trans (tailVal_lt hp 10 (by decide)) (by decide)) s7 hs7pc
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psH241BSym.res, RegFile.get, E.eval]; decide))
      (by rw [SymState.toState_getReg]; dsimp only [psH241BSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
          rw [(hs6pr .x19 (by decide)).trans h19,
            show (ADDR_SMALL_DIGS + 96#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 12) from by decide,
            show (ADDR_SMALL_DIGS + 88#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 11) from by decide,
            show (ADDR_SMALL_DIGS + 80#64 : Word) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 10) from by decide,
            hs6dg 12 (by decide), hs6dg 11 (by decide), hs6dg 10 (by decide)]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
      ⟨hs6ls.1, hs6ls.2.1, fun i hi => (hs7m6 _).trans (hs6ls.2.2 i hi)⟩
  have hs8m : MemEqOutside [(0x1800, 0x1960)] s s8 := hs6m.trans (fun a ha => (hs8m7 a ha).trans (hs7m6 a))
  have hs8pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s8 :=
    hs6pr.sgComp ((hs7pr6.sgWeaken (by decide)).sgComp (hs8pr7.sgWeaken (by decide)))
  -- E. 10 head radices loop
  have hstI2 := symRun_reloc psHHeadIniSym psIndepHHeadIni (CodeAt.sub hc.ps 200 3 (by decide)) s8 hs8pc (by trivial)
  set s9 := psHHeadIniSym.res.st.toState s8 (psHHeadIniSym.res.pc.eval s8 + ((base + 0x320#64) - 0x1000#64))
  have hs9pc : s9.pc = base + 0x32c#64 := by
    rw [SymState.toState_pc]; dsimp only [psHHeadIniSym.res, E.eval]; exact bv_reloc_off base 0x320#64 0x100c#64 0x32c#64 (by decide)
  have hs9pr8 : RegsPreserved [.x9, .x18] s8 s9 := regsPreserved_of_sym psPresHHeadIni s8 _
  have hs9m8 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil psMemHHeadIni s8 _
  have hs9m : MemEqOutside [(0x1800, 0x1960)] s s9 := fun a ha => (hs9m8 a).trans (hs8m a ha)
  have hs9pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s9 := hs8pr.sgComp (hs9pr8.sgWeaken (by decide))
  obtain ⟨ls', stE, cycE, t, hstE, hstELe, hcycELe, htpc, htpr9, htm9, htls', htval'⟩ :=
    ps_hhead_loop hc p hp 9 le_rfl ls4 s9 hs9pc
      (hro.of_memEqOutside hs9m (fun r hr => by simp at hr; subst hr; decide))
      (hdg.of_memEqOutside hs9m (fun r hr => by simp at hr; subst hr; right; decide))
      ⟨hs8ls.1, hs8ls.2.1, fun i hi => (hs9m8 _).trans (hs8ls.2.2 i hi)⟩
      (by rw [hs8val, hs6val, hs4val, ← htv13, ← htv10])
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psHHeadIniSym.res, RegFile.get, E.eval]; decide))
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psHHeadIniSym.res, RegFile.get, E.eval]; decide)) ((hs9pr .x19 (by decide)).trans h19)
  exact ⟨ls', _, _, t, (((((((hstA.trans hstM1).trans hstI1).trans hstB).trans hstC).trans hstM2).trans hstD).trans hstM3).trans (hstI2.trans hstE),
    by dsimp only [psH167TailSym.res, psH167InitSym.res, psH241ASym.res, psH241BSym.res, psHHeadIniSym.res]; omega,
    by dsimp only [psH167TailSym.res, psH167InitSym.res, psH241ASym.res, psH241BSym.res, psHHeadIniSym.res]; omega,
    htpc, hs9pr.sgComp (htpr9.sgWeaken (by decide)), hs9m.trans htm9, htls', htval'⟩

private theorem ps_call_muladd_any {image : Image} (hc : PackSigCode image)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_muladd_limbs32)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx)) :
    ∃ t : MachineState,
      Steps image s 403 535 t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t := by
  have hjal := sg_jal hc.ps idx w imm hw hdec s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)
  have hs1pc : s1.pc = SG_PC_muladd_limbs32 := by dsimp only [s1, MachineState.setPC]; rw [hpc, htgt]
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hst, htpc, htpr, htm⟩ := muladdLimbs32_steps_any hc.mal s1 hs1pc
  refine ⟨t, Steps.of_eq (hjal.trans hst) (by decide) (by decide), ?_, ?_, fun a ha => (htm a ha).trans (hs1m a)⟩
  · rw [htpc]; dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
    have h4 : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + 4#64 = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [BitVec.add_assoc]; exact congrArg (SG_PC_pack_sig + ·) (by rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega])
    rw [h4]; exact bv_ret_align hc.ps (idx + 1)
  · intro r hr
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; simp)
    rw [htpr r (fun h => hr (by revert h; cases r <;> decide)), hs1r r hr1]

private theorem ps_h167_loop_any {image : Image} (hc : PackSigCode image) :
    ∀ (j : Nat), j ≤ 40 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x288#64 →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ st cyc t,
        Steps image s st cyc t ∧ st ≤ 430 * (j + 1) ∧ cyc ≤ 565 * (j + 1) ∧
        t.pc = SG_PC_pack_sig + 0x2d4#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t := by
  intro j; induction j with
  | zero =>
    intro _ s hpc h9 h19
    set base := SG_PC_pack_sig
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 0 <<< ((2#64 : Word).toNat % 64)) + 15#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + 120#64 := by decide
    have hstB := symRun_reloc psH167BodySym psIndepH167Body (CodeAt.sub hc.ps 162 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH167BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]; rw [h19, h9, hptrEq]; decide)
    set s1 := psH167BodySym.res.st.toState s (psH167BodySym.res.pc.eval s + ((base + 0x288#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 178) := by
      rw [SymState.toState_pc]; dsimp only [psH167BodySym.res, E.eval]; exact bv_reloc_off base 0x288#64 0x1040#64 0x2c8#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH167Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH167Body s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 178 0xebdfe0ef#32 0x1feebc#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psH167StepSym psIndepH167Step (CodeAt.sub hc.ps 179 2 (by decide)) s2 hs2pc (by trivial)
    set t := psH167StepSym.res.st.toState s2 (psH167StepSym.res.pc.eval s2 + ((base + 0x2cc#64) - 0x1000#64))
    have htpc : t.pc = base + 0x2d4#64 := by
      rw [SymState.toState_pc]; dsimp only [psH167StepSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x2cc#64 0x1008#64 0x2d4#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresH167Step s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH167Step s2 _
    exact ⟨_, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega, by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a))⟩
  | succ j' ih =>
    intro hj s hpc h9 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    set idx := 15 + 4 * (j' + 1)
    have hptrEq : ADDR_SMALL_DIGS + (((BitVec.ofNat 64 (j' + 1) <<< ((2#64 : Word).toNat % 64)) + 15#64) <<< ((3#64 : Word).toNat % 64)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) := by
      apply congrArg (ADDR_SMALL_DIGS + ·); apply BitVec.eq_of_toNat_eq
      rw [show (2#64 : Word).toNat % 64 = 2 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hptrOff : ∀ off : Nat, off ≤ 3 → ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 (8 * off) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off)) := fun off ho => by
      rw [BitVec.add_assoc]; exact congrArg (ADDR_SMALL_DIGS + ·) (by rw [bv_ofNat_add, show 8 * idx + 8 * off = 8 * (idx + off) by omega])
    have hptrN : ∀ off : Nat, off ≤ 3 → (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (idx + off))).toNat = 0x1a00 + 8 * (idx + off) :=
      fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hptr0 : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * idx)).toNat = 0x1a00 + 8 * idx := by simpa using hptrN 0 (by omega)
    have hstB := symRun_reloc psH167BodySym psIndepH167Body (CodeAt.sub hc.ps 162 16 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psH167BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h19, h9, hptrEq, show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
            show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, hptrOff 3 (by omega), hptrOff 2 (by omega), hptrOff 1 (by omega)]
          simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hptr0]; omega) (by rw [hptr0]; omega),
                 bgsAccessValid8 (by rw [hptrN 1 (by omega)]; omega) (by rw [hptrN 1 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 2 (by omega)]; omega) (by rw [hptrN 2 (by omega)]; omega),
                 bgsAccessValid8 (by rw [hptrN 3 (by omega)]; omega) (by rw [hptrN 3 (by omega)]; omega)⟩)
    set s1 := psH167BodySym.res.st.toState s (psH167BodySym.res.pc.eval s + ((base + 0x288#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 178) := by
      rw [SymState.toState_pc]; dsimp only [psH167BodySym.res, E.eval]; exact bv_reloc_off base 0x288#64 0x1040#64 0x2c8#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH167Body s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH167Body s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 178 0xebdfe0ef#32 0x1feebc#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psH167StepSym psIndepH167Step (CodeAt.sub hc.ps 179 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psH167StepSym.res.st.toState s2 (psH167StepSym.res.pc.eval s2 + ((base + 0x2cc#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (j' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j' := by
      rw [show BitVec.ofNat 64 (j' + 1) = BitVec.ofNat 64 j' + 1#64 from (bv_ofNat_add j' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x288#64 := by
      rw [SymState.toState_pc]; dsimp only [psH167StepSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]; exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x2cc#64 0xfbc#64 0x288#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresH167Step s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH167Step s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 := ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3⟩ :=
      ih (by omega) s3 hs3pc
        (by rw [SymState.toState_getReg]; dsimp only [psH167StepSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨_, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega, by dsimp only [psH167BodySym.res, psH167StepSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3⟩

private theorem ps_hhead_loop_any {image : Image} (hc : PackSigCode image) :
    ∀ (k : Nat), k ≤ 9 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x32c#64 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = DATA_BASE + RO_SMALL_HEAD →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ st cyc t,
        Steps image s st cyc t ∧ st ≤ 420 * (k + 1) ∧ cyc ≤ 550 * (k + 1) ∧
        t.pc = SG_PC_pack_sig + 0x34c#64 ∧
        RegsPreserved (.x9 :: callerClob) s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t := by
  intro k; induction k with
  | zero =>
    intro _ s hpc h9 h18 h19
    set base := SG_PC_pack_sig
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 203 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]; rw [h18, h19, h9]; decide)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x32c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 208) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x32c#64 0x1014#64 0x340#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 208 0xe45fe0ef#32 0x1fee44#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 209 2 (by decide)) s2 hs2pc (by trivial)
    set t := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x344#64) - 0x1000#64))
    have htpc : t.pc = base + 0x34c#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x344#64 0x1008#64 0x34c#64 (by decide)
    have htpr2 : RegsPreserved [.x9] s2 t := regsPreserved_of_sym psPresHHeadStp s2 _
    have htm2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    exact ⟨_, _, t, (hstB.trans hstM).trans hstS,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega, by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      htpc, ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (htpr2.sgWeaken (by decide)),
      fun a ha => (htm2 a).trans ((hs2m1 a ha).trans (hs1m a))⟩
  | succ k' ih =>
    intro hk s hpc h9 h18 h19
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hsh8 : BitVec.ofNat 64 (k' + 1) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * (k' + 1)) := by
      apply BitVec.eq_of_toNat_eq; rw [show (3#64 : Word).toNat % 64 = 3 from rfl]; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hroN : (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0xffffb0 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RO_SMALL_HEAD]; omega
    have hdgN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0x1a00 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hstB := symRun_reloc psHHeadBdySym psIndepHHeadBdy (CodeAt.sub hc.ps 203 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psHHeadBdySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [h18, h19, h9, hsh8]; simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hdgN]; omega) (by rw [hdgN]; omega), bgsAccessValid8 (by rw [hroN]; omega) (by rw [hroN]; omega)⟩)
    set s1 := psHHeadBdySym.res.st.toState s (psHHeadBdySym.res.pc.eval s + ((base + 0x32c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 208) := by
      rw [SymState.toState_pc]; dsimp only [psHHeadBdySym.res, E.eval]; exact bv_reloc_off base 0x32c#64 0x1014#64 0x340#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11] s s1 := regsPreserved_of_sym psPresHHeadBdy s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemHHeadBdy s _
    obtain ⟨s2, hstM, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 208 0xe45fe0ef#32 0x1fee44#21 rfl rfl (by decide) s1 hs1pc
    have hstS := symRun_reloc psHHeadStpSym psIndepHHeadStp (CodeAt.sub hc.ps 209 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := psHHeadStpSym.res.st.toState s2 (psHHeadStpSym.res.pc.eval s2 + ((base + 0x344#64) - 0x1000#64))
    have hdec9 : BitVec.ofNat 64 (k' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k' := by
      rw [show BitVec.ofNat 64 (k' + 1) = BitVec.ofNat 64 k' + 1#64 from (bv_ofNat_add k' 1).symm,
        BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs3pc : s3.pc = base + 0x32c#64 := by
      rw [SymState.toState_pc]; dsimp only [psHHeadStpSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9]; exact bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x344#64 0xfe8#64 0x32c#64 (by decide)
    have hs3pr2 : RegsPreserved [.x9] s2 s3 := regsPreserved_of_sym psPresHHeadStp s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemHHeadStp s2 _
    have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans ((hs2m1 a ha).trans (hs1m a))
    have hs3pr : RegsPreserved (.x9 :: callerClob) s s3 := ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    obtain ⟨stR, cycR, t, hstR, hstRLe, hcycRLe, htpc, htpr3, htm3⟩ :=
      ih (by omega) s3 hs3pc
        (by rw [SymState.toState_getReg]; dsimp only [psHHeadStpSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9, hdec9])
        ((hs3pr .x18 (by decide)).trans h18) ((hs3pr .x19 (by decide)).trans h19)
    exact ⟨_, _, t, ((hstB.trans hstM).trans hstS).trans hstR,
      by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega, by dsimp only [psHHeadBdySym.res, psHHeadStpSym.res]; omega,
      htpc, hs3pr.sgComp htpr3, hs3m.trans htm3⟩

theorem ps_horner_steps_any {image : Image} (hc : PackSigCode image)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x25c#64) (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ st cyc t,
      Steps image s st cyc t ∧ st ≤ 24000 ∧ cyc ≤ 32000 ∧
      t.pc = SG_PC_pack_sig + 0x34c#64 ∧
      RegsPreserved (.x9 :: .x18 :: callerClob) s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t := by
  set base := SG_PC_pack_sig
  have hstA := symRun_reloc psH167TailSym psIndepH167Tail (CodeAt.sub hc.ps 151 7 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, psH167TailSym.res, Oblig.holds, Addr.eval, E.eval]; rw [h19]; decide)
  set s1 := psH167TailSym.res.st.toState s (psH167TailSym.res.pc.eval s + ((base + 0x25c#64) - 0x1000#64))
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 158) := by
    rw [SymState.toState_pc]; dsimp only [psH167TailSym.res, E.eval]; exact bv_reloc_off base 0x25c#64 0x101c#64 0x278#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s1 := regsPreserved_of_sym psPresH167Tail s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemH167Tail s _
  obtain ⟨s2, hstM1, hs2pc, hs2pr1, hs2m1⟩ := ps_call_muladd_any hc 158 0xf0dfe0ef#32 0x1fef0c#21 rfl rfl (by decide) s1 hs1pc
  have hs2pr : RegsPreserved callerClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
  have hs2m : MemEqOutside [(0x1800, 0x1960)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
  have hstI1 := symRun_reloc psH167InitSym psIndepH167Init (CodeAt.sub hc.ps 159 3 (by decide)) s2 hs2pc (by trivial)
  set s3 := psH167InitSym.res.st.toState s2 (psH167InitSym.res.pc.eval s2 + ((base + 0x27c#64) - 0x1000#64))
  have hs3pc : s3.pc = base + 0x288#64 := by
    rw [SymState.toState_pc]; dsimp only [psH167InitSym.res, E.eval]; exact bv_reloc_off base 0x27c#64 0x100c#64 0x288#64 (by decide)
  have hs3pr2 : RegsPreserved [.x9, .x18] s2 s3 := regsPreserved_of_sym psPresH167Init s2 _
  have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemH167Init s2 _
  have hs3m : MemEqOutside [(0x1800, 0x1960)] s s3 := fun a ha => (hs3m2 a).trans (hs2m a ha)
  have hs3pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s3 := (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
  obtain ⟨stB, cycB, s4, hstB, hstBLe, hcycBLe, hs4pc, hs4pr3, hs4m3⟩ := ps_h167_loop_any hc 40 le_rfl s3 hs3pc rfl ((hs3pr .x19 (by decide)).trans h19)
  have hs4m : MemEqOutside [(0x1800, 0x1960)] s s4 := hs3m.trans hs4m3
  have hs4pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s4 := hs3pr.sgComp (hs4pr3.sgWeaken (by decide))
  have hstC := symRun_reloc psH241ASym psIndepH241A (CodeAt.sub hc.ps 181 7 (by decide)) s4 hs4pc
    (by dsimp only [Result.obligs, Oblig.all, psH241ASym.res, Oblig.holds, Addr.eval, E.eval]; rw [(hs4pr .x19 (by decide)).trans h19]; decide)
  set s5 := psH241ASym.res.st.toState s4 (psH241ASym.res.pc.eval s4 + ((base + 0x2d4#64) - 0x1000#64))
  have hs5pc : s5.pc = base + BitVec.ofNat 64 (4 * 188) := by
    rw [SymState.toState_pc]; dsimp only [psH241ASym.res, E.eval]; exact bv_reloc_off base 0x2d4#64 0x101c#64 0x2f0#64 (by decide)
  have hs5pr4 : RegsPreserved [.x5, .x6, .x10, .x11] s4 s5 := regsPreserved_of_sym psPresH241A s4 _
  have hs5m4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil psMemH241A s4 _
  obtain ⟨s6, hstM2, hs6pc, hs6pr5, hs6m5⟩ := ps_call_muladd_any hc 188 0xe95fe0ef#32 0x1fee94#21 rfl rfl (by decide) s5 hs5pc
  have hs6m : MemEqOutside [(0x1800, 0x1960)] s s6 := hs4m.trans (fun a ha => (hs6m5 a ha).trans (hs5m4 a))
  have hs6pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s6 := hs4pr.sgComp ((hs5pr4.sgWeaken (by decide)).sgComp (hs6pr5.sgWeaken (by decide)))
  have hstD := symRun_reloc psH241BSym psIndepH241B (CodeAt.sub hc.ps 189 10 (by decide)) s6 hs6pc
    (by dsimp only [Result.obligs, Oblig.all, psH241BSym.res, Oblig.holds, Addr.eval, E.eval]; rw [(hs6pr .x19 (by decide)).trans h19]; decide)
  set s7 := psH241BSym.res.st.toState s6 (psH241BSym.res.pc.eval s6 + ((base + 0x2f4#64) - 0x1000#64))
  have hs7pc : s7.pc = base + BitVec.ofNat 64 (4 * 199) := by
    rw [SymState.toState_pc]; dsimp only [psH241BSym.res, E.eval]; exact bv_reloc_off base 0x2f4#64 0x1028#64 0x31c#64 (by decide)
  have hs7pr6 : RegsPreserved [.x5, .x6, .x10, .x11] s6 s7 := regsPreserved_of_sym psPresH241B s6 _
  have hs7m6 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil psMemH241B s6 _
  obtain ⟨s8, hstM3, hs8pc, hs8pr7, hs8m7⟩ := ps_call_muladd_any hc 199 0xe69fe0ef#32 0x1fee68#21 rfl rfl (by decide) s7 hs7pc
  have hs8m : MemEqOutside [(0x1800, 0x1960)] s s8 := hs6m.trans (fun a ha => (hs8m7 a ha).trans (hs7m6 a))
  have hs8pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s8 := hs6pr.sgComp ((hs7pr6.sgWeaken (by decide)).sgComp (hs8pr7.sgWeaken (by decide)))
  have hstI2 := symRun_reloc psHHeadIniSym psIndepHHeadIni (CodeAt.sub hc.ps 200 3 (by decide)) s8 hs8pc (by trivial)
  set s9 := psHHeadIniSym.res.st.toState s8 (psHHeadIniSym.res.pc.eval s8 + ((base + 0x320#64) - 0x1000#64))
  have hs9pc : s9.pc = base + 0x32c#64 := by
    rw [SymState.toState_pc]; dsimp only [psHHeadIniSym.res, E.eval]; exact bv_reloc_off base 0x320#64 0x100c#64 0x32c#64 (by decide)
  have hs9pr8 : RegsPreserved [.x9, .x18] s8 s9 := regsPreserved_of_sym psPresHHeadIni s8 _
  have hs9m8 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil psMemHHeadIni s8 _
  have hs9m : MemEqOutside [(0x1800, 0x1960)] s s9 := fun a ha => (hs9m8 a).trans (hs8m a ha)
  have hs9pr : RegsPreserved (.x9 :: .x18 :: callerClob) s s9 := hs8pr.sgComp (hs9pr8.sgWeaken (by decide))
  obtain ⟨stE, cycE, t, hstE, hstELe, hcycELe, htpc, htpr9, htm9⟩ := ps_hhead_loop_any hc 9 le_rfl s9 hs9pc rfl rfl ((hs9pr .x19 (by decide)).trans h19)
  exact ⟨_, _, t, (((((((hstA.trans hstM1).trans hstI1).trans hstB).trans hstC).trans hstM2).trans hstD).trans hstM3).trans (hstI2.trans hstE),
    by dsimp only [psH167TailSym.res, psH167InitSym.res, psH241ASym.res, psH241BSym.res, psHHeadIniSym.res]; omega,
    by dsimp only [psH167TailSym.res, psH167InitSym.res, psH241ASym.res, psH241BSym.res, psHHeadIniSym.res]; omega,
    htpc, hs9pr.sgComp (htpr9.sgWeaken (by decide)), hs9m.trans htm9⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSigHorner
