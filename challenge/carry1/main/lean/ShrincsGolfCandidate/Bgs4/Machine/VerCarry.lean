import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Carry1.TopNode
import ShrincsGolfCandidate.Carry1.DecodeC
import ShrincsGolfCandidate.Bgs4.SchemeCodec

/-!
# Carry1 verifier stub `rsn179` (the top-node splice hook of `ht_ver_tree`'s auth loop)

Derived from the accepted 2,881-byte leader's `Bgs4/Machine/*` proofs (the organizer's repository, Apache License
2.0): the block style, `readSigNode_narr` and the `symRun` blocks are the leader's; the `mulhu` lemma follows the
earlier accepted family's `UnrankWots.lean` (same licence).

`rsn179` (`verifyImage` words `1291..1330`, `0x242c`) replaces `jal read_sig_node` at `ht_ver_tree` word `78`
(verify word `939`). With `a0 ≠ RSN_HOOK` it is `read_sig_node` behind `li t0, 171; bne a0, t0` (`2` extra steps,
`rsn179_other_spec`). With `a0 = RSN_HOOK` (`= 171 = 139 + htAuthBase 3`, layer 3's first authentication node, read
once, after the layer-3 leaf hash and before any climb hash) it first completes `NARR[179]` (Merkle wire slot `40`,
`auth[3][8]`, read at level `8`): it recomposes
`q = d0 + T0 (d1 + T1 (d2 + T2 (d3 + T3 sq)))` from `DIGV[0..3]` (`0x2ec0`) and `sq = HIDIG[178]` (`0x49b2`),
branches to `ver_fail` when `q ≥ 69 · 2^63`, else ORs `(q mod 64) << 58` into `NARR[179].lo0`, writes
`NARR[179].lo1 = q >> 6`, then reads `NARR[171]` (`rsn179_splice_spec`): exactly `Carry1.topRecomp` on the pieces
(gate, raw, digits, `sq`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerCarry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Carry1
open ShrincsGolfCandidate.Bgs4.Security.WaveD
open ShrincsGolfCandidate.Bgs4.Codebook

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Code slice -/

/-- The `40` RV64IM instructions of `rsn179` in `verifyImage` (`0x242c..0x24cc`, words `1291..1330`). -/
def rsn179Code : List (BitVec 32) := [
  0x0ab00293#32, 0x925514e3#32, 0x000032b7#32, 0x00005337#32, 0x9b234603#32, 0x0000d337#32,
  0x58a30313#32, 0xed82b683#32, 0x02660633#32, 0x00d60633#32, 0xed02b683#32, 0x02660633#32,
  0x00d60633#32, 0x0000e337#32, 0x2f330313#32, 0xec82b683#32, 0x02660633#32, 0x00d60633#32,
  0xec02b683#32, 0x026605b3#32, 0x026638b3#32, 0x00d585b3#32, 0x00d5b6b3#32, 0x00d888b3#32,
  0x00189313#32, 0x03f5d693#32, 0x00d36333#32, 0x04500693#32, 0x8cd37e63#32, 0x000042b7#32,
  0x6602b303#32, 0x03a59693#32, 0x00d36333#32, 0x6662b023#32, 0x0065d693#32, 0x03a89893#32,
  0x0116e6b3#32, 0x66d2b423#32, 0x0ab00513#32, 0x891ff06f#32
]

theorem rsn179Code_len : rsn179Code.length = 40 := rfl

set_option maxRecDepth 100000 in
theorem rsn179Code_eq : AutoLayout.VR_CODE_rsn179 = rsn179Code := rfl

theorem codeAt_rsn179 : CodeAt verifyImage AutoLayout.VR_PC_rsn179 rsn179Code :=
  rsn179Code_eq ▸ AutoLayout.codeAt_VR_rsn179

/-- The `NARR` index whose read completes the top node (Merkle wire slot `40`, `auth[3][8]`). -/
def RSN_HOOK : Nat := 171

private abbrev RS : Word := AutoLayout.VR_PC_rsn179

/-! ### Symbolic blocks -/

private def rsBlkSel : List (BitVec 32) := (rsn179Code.drop 0).take 2
private def rsBlkLui : List (BitVec 32) := (rsn179Code.drop 2).take 2
private def rsBlkQ   : List (BitVec 32) := (rsn179Code.drop 5).take 24
private def rsBlkSt  : List (BitVec 32) := (rsn179Code.drop 29).take 11

shrincs_block rsSymSel := symRun {} rsBlkSel 0x1000#64 4
shrincs_block rsSymLui := symRun {} rsBlkLui 0x1000#64 4
shrincs_block rsSymQ   := symRun {} rsBlkQ   0x1000#64 32
shrincs_block rsSymSt  := symRun {} rsBlkSt  0x1000#64 16

private theorem rsIndepSel : allPcIndep rsBlkSel = true := rfl
private theorem rsIndepLui : allPcIndep rsBlkLui = true := rfl
private theorem rsIndepQ   : allPcIndep rsBlkQ   = true := rfl
private theorem rsIndepSt  : allPcIndep rsBlkSt  = true := rfl

private theorem rsPresSel : regFilePreserved [.x5] rsSymSel.res.st.regs = true := rfl
private theorem rsPresLui : regFilePreserved [.x5, .x6] rsSymLui.res.st.regs = true := rfl
private theorem rsPresQ   : regFilePreserved [.x6, .x11, .x12, .x13, .x17] rsSymQ.res.st.regs = true := rfl
private theorem rsPresSt  : regFilePreserved [.x5, .x6, .x10, .x13, .x17] rsSymSt.res.st.regs = true := rfl

private theorem rsMemNilSel : rsSymSel.res.st.mem = [] := rfl
private theorem rsMemNilLui : rsSymLui.res.st.mem = [] := rfl
private theorem rsMemNilQ   : rsSymQ.res.st.mem = [] := rfl

private theorem decode_lbu_x12_x6 :
    decodeInstruction 0x9b234603#32 = some (.base (.LBU .x12 .x6 0x9b2#12)) := rfl

/-! ### Small helpers -/

private theorem bv_ofNat_eq_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rwa [bv_ofNat_toNat_of_lt (lt_trans ha (by decide)), bv_ofNat_toNat_of_lt (lt_trans hb (by decide))] at this
  · intro h; rw [h]

theorem rv64_mulhu_toNat (a b : Word) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu; dsimp only
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans a.isLt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))),
      Nat.mod_eq_of_lt (lt_trans b.isLt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)))]
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by
    have ha := a.isLt; have hb := b.isLt
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := (pow_add 2 64 64).symm
  rw [Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64)]

/-- The quotient `rsn179` composes from the four layer digits and `sq`. -/
def rsnQ (d0 d1 d2 d3 sq : Nat) : Nat := d0 + 58099 * (d1 + 58099 * (d2 + 54666 * (d3 + 54666 * sq)))

theorem topPiecesQ_four (g r d0 d1 d2 d3 sq : Nat) :
    topPiecesQ ⟨g, r, [d0, d1, d2, d3], sq⟩ = rsnQ d0 d1 d2 d3 sq := by
  simp [topPiecesQ, FracCodec.encode, topRadices, htDigitRadix, TOP_SQ_RADIX, rsnQ]

theorem rsnQ_lt {d0 d1 d2 d3 sq : Nat} (h0 : d0 < 58099) (h1 : d1 < 58099) (h2 : d2 < 54666) (h3 : d3 < 54666)
    (hsq : sq < 256) : rsnQ d0 d1 d2 d3 sq < 2 ^ 73 := by
  unfold rsnQ; omega

/-! ### `rsn179` on an ordinary read (`a0 ≠ RSN_HOOK`) -/

/-- `rsn179` with `a0 = idx ≠ RSN_HOOK`: `li t0, 179; bne a0, t0, read_sig_node`, then `read_sig_node`
    (`9` steps / cycles in all): `(a4, a5, a6) ← NARR[idx]`, memory unchanged, clobbers `read_sig_node`'s. -/
theorem rsn179_other_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_rsn179)
    (idx : Nat) (hidx : idx < N_NARR) (hne : idx ≠ RSN_HOOK)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) (nd : Node) (hn : NarrAt s idx nd) :
    ∃ t : MachineState,
      Steps verifyImage s 9 9 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 nd ∧ t.getReg .x15 = nodeLo1 nd ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      RegsPreserved readSigNodeClob s t := by
  have hsub : CodeAt verifyImage RS rsBlkSel := by
    have := CodeAt.sub codeAt_rsn179 0 2 (by decide)
    simpa [rsBlkSel] using this
  have hst := symRun_reloc rsSymSel rsIndepSel hsub s hpc trivial
  set u := rsSymSel.res.st.toState s (rsSymSel.res.pc.eval s + (RS - 0x1000#64)) with hu
  have hidx' : idx < 0x10000000 := by unfold N_NARR at hidx; omega
  have hbne : (BitVec.ofNat 64 idx != (171#64 : Word)) = true := by
    rw [bne_iff_ne, ne_eq, show (171#64 : Word) = BitVec.ofNat 64 171 from rfl,
      bv_ofNat_eq_small hidx' (by decide)]
    exact hne
  have hupc : u.pc = AutoLayout.VR_PC_read_sig_node := by
    simp only [hu, SymState.toState_pc, rsSymSel.res, E.eval, CmpOp.eval, ha0, hbne, ↓reduceIte]
    decide
  have hregsU : RegsPreserved [.x5] s u := SymState.regsPreserved rsPresSel s _
  have hmemU : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rsMemNilSel s _
  have hu10 : u.getReg .x10 = BitVec.ofNat 64 idx := by rw [hregsU .x10 (by decide), ha0]
  obtain ⟨t, hstR, hpcR, h14, h15, h16, hmemR, hregsR⟩ :=
    readSigNode_narr codeAt_readSigNode_verify u hupc idx hidx hu10 nd
      ⟨(hmemU _).trans hn.1, (hmemU _).trans hn.2.1, (hmemU _).trans hn.2.2⟩
  refine ⟨t, Steps.of_eq (hst.trans hstR) (by rfl) (by rfl), ?_, h14, h15, h16,
    fun a => (hmemR a).trans (hmemU a), ?_⟩
  · rw [hpcR, hregsU .x1 (by decide)]
  · exact hregsU.trans hregsR (fun r h => by simp only [List.mem_singleton] at h; subst h; decide)
      (fun _ h => h)

/-! ### `rsn179` on the hook read (`a0 = RSN_HOOK = 171`): the recomposition, the range check, the splice -/

/-- The wire index of the spliced node (`auth[3][8]`). -/
def TOP_IDX : Nat := 179

/-- Registers `rsn179` may change on the hook path (`a0` is rewritten with `171`). -/
def rsnSpliceClob : List Reg := [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

theorem bv_ofNat_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod]

theorem rv64_mulhu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    rv64_mulhu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 ((a * b) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]
  have hq : a * b / 2 ^ 64 < 2 ^ 64 := by
    have : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    omega
  rw [bv_ofNat_toNat_of_lt hq]

/-- The high word of `P + d0` from `mulhu`'s high word of `P` and the `sltu` carry. -/
theorem rsn_carry (P d0 : Nat) (hP : P < 2 ^ 128) (hd0 : d0 < 2 ^ 64) :
    BitVec.ofNat 64 (P / 2 ^ 64) +
      (if BitVec.ult (BitVec.ofNat 64 (P + d0)) (BitVec.ofNat 64 d0) then (1 : Word) else 0) =
      BitVec.ofNat 64 ((P + d0) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  by_cases hc : (P + d0) % 2 ^ 64 < d0
  · have hu : BitVec.ult (BitVec.ofNat 64 (P + d0)) (BitVec.ofNat 64 d0) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd0, decide_eq_true_eq]; exact hc
    rw [if_pos hu, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl]
    omega
  · have hu : BitVec.ult (BitVec.ofNat 64 (P + d0)) (BitVec.ofNat 64 d0) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd0, decide_eq_false_iff_not]; exact hc
    rw [if_neg (by rw [hu]; exact Bool.false_ne_true), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (0 : Word).toNat = 0 from rfl]
    omega

/-- `slli t1, a7, 1; srli a3, a1, 63; or t1, t1, a3` on `q = (a7, a1)`: `q >> 63`. -/
theorem rsn_t1 (Q : Nat) (hQ : Q < 2 ^ 73) :
    (BitVec.ofNat 64 (Q / 2 ^ 64) <<< 1 ||| BitVec.ofNat 64 (Q % 2 ^ 64) >>> 63) =
      BitVec.ofNat 64 (Q / 2 ^ 63) := by
  have ha : Q % 2 ^ 64 / 2 ^ 63 < 2 ^ 1 := by omega
  have hb : Q / 2 ^ 64 * 2 ^ 1 < 2 ^ 64 := by omega
  rw [BitVec.or_comm, bv_ofNat_shr (Nat.mod_lt _ (by decide)), bv_or_shift_eq_add ha (by decide) hb]
  congr 1
  omega

/-- `bgeu t1, a3 (= 69)`: taken iff `q ≥ 69 · 2^63`. -/
theorem rsn_cmp (Q : Nat) (hQ : Q < 2 ^ 73) :
    BitVec.ult (BitVec.ofNat 64 (Q / 2 ^ 63)) 69#64 = decide (Q < TOP_Q_LIMIT) := by
  have hlt : Q / 2 ^ 63 < 2 ^ 64 := by omega
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, decide_eq_decide]
  unfold TOP_Q_LIMIT
  constructor <;> intro h <;> omega

theorem rsn_word_lo0 {g r q : Nat} (hg : g < 2 ^ 16) (hr : r < 2 ^ 42) :
    nodeLo0 (BitVec.ofNat 129 (g + 2 ^ 16 * r)) ||| (BitVec.ofNat 64 (q % 2 ^ 64) <<< 58) =
      nodeLo0 (BitVec.ofNat 129 (g + 2 ^ 16 * (r + 2 ^ 42 * q))) := by
  have hA : g + 2 ^ 16 * r < 2 ^ 58 := by omega
  have hlo : nodeLo0 (BitVec.ofNat 129 (g + 2 ^ 16 * r)) = BitVec.ofNat 64 (g + 2 ^ 16 * r) := by
    apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hsh : BitVec.ofNat 64 (q % 2 ^ 64) <<< 58 = BitVec.ofNat 64 (q % 64) <<< 58 := by
    rw [bv_ofNat_shl, bv_ofNat_shl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [hlo, hsh, bv_or_shift_eq_add hA (by decide) (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [nodeLo0_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem rsn_word_lo1 {g r q : Nat} (hg : g < 2 ^ 16) (hr : r < 2 ^ 42) (hq : q < 2 ^ 70) :
    (BitVec.ofNat 64 (q % 2 ^ 64) >>> 6) ||| (BitVec.ofNat 64 (q / 2 ^ 64) <<< 58) =
      nodeLo1 (BitVec.ofNat 129 (g + 2 ^ 16 * (r + 2 ^ 42 * q))) := by
  have ha : q % 2 ^ 64 / 2 ^ 6 < 2 ^ 58 := by omega
  have hb : q / 2 ^ 64 * 2 ^ 58 < 2 ^ 64 := by omega
  rw [bv_ofNat_shr (Nat.mod_lt _ (by decide)), bv_or_shift_eq_add ha (by decide) hb]
  apply BitVec.eq_of_toNat_eq
  rw [nodeLo1_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem rsn_hiBit {g r q : Nat} (hg : g < 2 ^ 16) (hr : r < 2 ^ 42) (hq : q < 2 ^ 70) :
    nodeHiBit (BitVec.ofNat 129 (g + 2 ^ 16 * (r + 2 ^ 42 * q))) = 0 := by
  rw [nodeHiBit_eq_div, BitVec.toNat_ofNat]
  omega

theorem rsn_hiBit0 {g r : Nat} (hg : g < 2 ^ 16) (hr : r < 2 ^ 42) :
    nodeHiBit (BitVec.ofNat 129 (g + 2 ^ 16 * r)) = 0 := by
  rw [nodeHiBit_eq_div, BitVec.toNat_ofNat]
  omega

private theorem e1_sh : (1#64 : Word).toNat % 64 = 1 := rfl
private theorem e6_sh : (6#64 : Word).toNat % 64 = 6 := rfl
private theorem e58_sh : (58#64 : Word).toNat % 64 = 58 := rfl
private theorem e63_sh : (63#64 : Word).toNat % 64 = 63 := rfl

/-- The state after `rsn179`'s words `0..28` on the hook read: `a1 = q mod 2^64`, `a7 = q / 2^64`, and the pc of the
    range check (`ver_fail` iff `q ≥ 69 · 2^63`). -/
private theorem rsn179_head (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_rsn179)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 RSN_HOOK)
    (d0 d1 d2 d3 sq : Nat)
    (h0 : d0 < 58099) (h1 : d1 < 58099) (h2 : d2 < 54666) (h3 : d3 < 54666) (hsq : sq < 64)
    (hm0 : s.getMem 0x2ec0#64 = BitVec.ofNat 64 d0) (hm1 : s.getMem 0x2ec8#64 = BitVec.ofNat 64 d1)
    (hm2 : s.getMem 0x2ed0#64 = BitVec.ofNat 64 d2) (hm3 : s.getMem 0x2ed8#64 = BitVec.ofNat 64 d3)
    (hmsq : s.getByte 0x49b2#64 = BitVec.ofNat 8 sq) :
    ∃ t : MachineState, Steps verifyImage s 29 44 t ∧
      t.pc = (if rsnQ d0 d1 d2 d3 sq < TOP_Q_LIMIT then RS + BitVec.ofNat 64 (4 * 29)
              else AutoLayout.VR_PC_ver_fail) ∧
      t.getReg .x11 = BitVec.ofNat 64 (rsnQ d0 d1 d2 d3 sq % 2 ^ 64) ∧
      t.getReg .x17 = BitVec.ofNat 64 (rsnQ d0 d1 d2 d3 sq / 2 ^ 64) ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      RegsPreserved [.x5, .x6, .x11, .x12, .x13, .x17] s t := by
  have hQlt : rsnQ d0 d1 d2 d3 sq < 2 ^ 73 := rsnQ_lt h0 h1 h2 h3 (by omega)
  -- [0..1] `li t0, 171; bne a0, t0` falls through
  have hsubSel : CodeAt verifyImage RS rsBlkSel := by
    have := CodeAt.sub codeAt_rsn179 0 2 (by decide)
    simpa [rsBlkSel] using this
  have hst1 := symRun_reloc rsSymSel rsIndepSel hsubSel s hpc trivial
  set s1 := rsSymSel.res.st.toState s (rsSymSel.res.pc.eval s + (RS - 0x1000#64)) with hs1
  have hpc1 : s1.pc = RS + BitVec.ofNat 64 (4 * 2) := by
    simp only [hs1, SymState.toState_pc, rsSymSel.res, E.eval, CmpOp.eval, ha0, RSN_HOOK]
    decide
  have hregs1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved rsPresSel s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rsMemNilSel s _
  -- [2..3] `lui t0, 3; lui t1, 5`
  have hsubLui : CodeAt verifyImage (RS + BitVec.ofNat 64 (4 * 2)) rsBlkLui :=
    CodeAt.sub codeAt_rsn179 2 2 (by decide)
  have hst2 := symRun_reloc rsSymLui rsIndepLui hsubLui s1 hpc1 trivial
  set s2 := rsSymLui.res.st.toState s1 (rsSymLui.res.pc.eval s1 + (RS + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
    with hs2
  have hpc2 : s2.pc = RS + BitVec.ofNat 64 (4 * 4) := by
    simp only [hs2, SymState.toState_pc, rsSymLui.res, E.eval]; decide
  have hregs2 : RegsPreserved [.x5, .x6] s1 s2 := SymState.regsPreserved rsPresLui s1 _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil rsMemNilLui s1 _ a).trans (hmem1 a)
  have hs2_5 : s2.getReg .x5 = 0x3000#64 := by simp [hs2, rsSymLui.res, RegFile.get, E.eval]
  have hs2_6 : s2.getReg .x6 = 0x5000#64 := by simp [hs2, rsSymLui.res, RegFile.get, E.eval]
  -- [4] `lbu a2, -1614(t1)`: `a2 = HIDIG[178] = sq`
  have hf4 : fetch verifyImage s2 = some (.base (.LBU .x12 .x6 0x9b2#12)) := by
    rw [CodeAt.fetch_at codeAt_rsn179 4 _ rfl s2 hpc2, decode_lbu_x12_x6]
  have haddr4 : s2.getReg .x6 + signExtend12 0x9b2#12 = 0x49b2#64 := by rw [hs2_6]; rfl
  have hst3 := Steps.of_lbu hf4 (by rw [haddr4]; decide)
  set s3 := (s2.setReg .x12 ((s2.getByte (s2.getReg .x6 + signExtend12 0x9b2#12)).zeroExtend 64)).setPC
    (s2.pc + 4#64) with hs3
  have hpc3 : s3.pc = RS + BitVec.ofNat 64 (4 * 5) := by
    have : s3.pc = s2.pc + 4#64 := rfl
    rw [this, hpc2]; decide
  have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
    rw [hs3, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2]
  have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 sq := by
    rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr4]
    have hb : s2.getByte 0x49b2#64 = BitVec.ofNat 8 sq := by
      unfold MachineState.getByte; rw [hmem2]; exact hmsq
    rw [hb]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat]
    omega
  have hs3_5 : s3.getReg .x5 = 0x3000#64 := by
    rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_5]
  have hregs3 : RegsPreserved [.x5, .x6, .x12] s s3 := by
    refine RegsPreserved.trans (t := s2) (c₁ := [.x5, .x6]) (c₂ := [.x12]) ?_ ?_ (by decide) (by decide)
    · exact hregs1.trans hregs2 (by decide) (by decide)
    · exact (setReg_regsPreserved (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h)
        (by simp)
  have hd0 : s3.getMem 0x2ec0#64 = BitVec.ofNat 64 d0 := (hmem3 _).trans hm0
  have hd1 : s3.getMem 0x2ec8#64 = BitVec.ofNat 64 d1 := (hmem3 _).trans hm1
  have hd2 : s3.getMem 0x2ed0#64 = BitVec.ofNat 64 d2 := (hmem3 _).trans hm2
  have hd3 : s3.getMem 0x2ed8#64 = BitVec.ofNat 64 d3 := (hmem3 _).trans hm3
  -- [5..28] the recomposition and `bgeu (q >> 63), 69, ver_fail`
  have hsubQ : CodeAt verifyImage (RS + BitVec.ofNat 64 (4 * 5)) rsBlkQ :=
    CodeAt.sub codeAt_rsn179 5 24 (by decide)
  have hoblQ : rsSymQ.res.obligs s3 := by
    simp only [Result.obligs, rsSymQ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_5]
    decide
  have hst4 := symRun_reloc rsSymQ rsIndepQ hsubQ s3 hpc3 hoblQ
  set s4 := rsSymQ.res.st.toState s3 (rsSymQ.res.pc.eval s3 + (RS + BitVec.ofNat 64 (4 * 5) - 0x1000#64))
    with hs4
  have hregs4 : RegsPreserved [.x6, .x11, .x12, .x13, .x17] s3 s4 := SymState.regsPreserved rsPresQ s3 _
  have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil rsMemNilQ s3 _ a).trans (hmem3 a)
  have hlo : s4.getReg .x11 = BitVec.ofNat 64 (rsnQ d0 d1 d2 d3 sq % 2 ^ 64) := by
    simp only [hs4, SymState.toState_getReg, rsSymQ.res, RegFile.get, E.eval, BinOp.eval, hs3_12, hs3_5,
      BitVec.reduceAdd, hd0, hd1, hd2, hd3]
    simp only [bv_ofNat_mul, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]
    unfold rsnQ; ring_nf
  have hhi : s4.getReg .x17 = BitVec.ofNat 64 (rsnQ d0 d1 d2 d3 sq / 2 ^ 64) := by
    simp only [hs4, SymState.toState_getReg, rsSymQ.res, RegFile.get, E.eval, BinOp.eval, hs3_12, hs3_5,
      BitVec.reduceAdd, hd0, hd1, hd2, hd3]
    simp only [bv_ofNat_mul, bv_ofNat_add]
    rw [rv64_mulhu_ofNat _ _ (by omega) (by decide), rsn_carry _ _ (by omega) (by omega)]
    unfold rsnQ; ring_nf
  have hpc4 : s4.pc = (if rsnQ d0 d1 d2 d3 sq < TOP_Q_LIMIT then RS + BitVec.ofNat 64 (4 * 29)
      else AutoLayout.VR_PC_ver_fail) := by
    have hlo' := hlo
    have hhi' := hhi
    simp only [hs4, SymState.toState_getReg, rsSymQ.res, RegFile.get, E.eval, BinOp.eval, hs3_12, hs3_5,
      BitVec.reduceAdd, hd0, hd1, hd2, hd3] at hlo' hhi'
    simp only [hlo'] at hhi'
    simp only [hs4, SymState.toState_pc, rsSymQ.res, E.eval, BinOp.eval, CmpOp.eval, hs3_12, hs3_5,
      BitVec.reduceAdd, hd0, hd1, hd2, hd3, hlo', hhi', e1_sh, e63_sh, rsn_t1 _ hQlt, rsn_cmp _ hQlt]
    by_cases hq : rsnQ d0 d1 d2 d3 sq < TOP_Q_LIMIT
    · simp only [hq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
    · simp only [hq, decide_false, Bool.not_false, ↓reduceIte]; decide
  refine ⟨s4, Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) (by rfl) (by rfl), hpc4, hlo, hhi,
    hmem4, ?_⟩
  exact hregs3.trans hregs4 (by decide) (by decide)

private theorem rsMemSt_len : rsSymSt.res.st.mem.length = 2 := rfl

/-- **`rsn179` on the hook read** (`a0 = RSN_HOOK = 171`): with `DIGV[l] = d_l` (`d_l < T_l`), `HIDIG[178] = sq < 64`
    and `NARR[179] = gate + 2^16 raw` (`vf179n`'s raw bits under `vgate`'s gate bits), `rsn179` lockstep-computes
    `Carry1.topRecomp ⟨gate, raw, [d0, d1, d2, d3], sq⟩`: on `none` (`q ≥ 69 · 2^63`) it reaches `ver_fail`
    (`29` steps, `44` cycles, memory untouched); on `some node` it writes `node` into `NARR[179]` and returns with
    `NARR[171]` in `(a4, a5, a6)` (`47` steps, `62` cycles). -/
theorem rsn179_splice_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_rsn179)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 RSN_HOOK)
    (g r d0 d1 d2 d3 sq : Nat) (hg : g < 2 ^ 16) (hr : r < 2 ^ 42)
    (h0 : d0 < 58099) (h1 : d1 < 58099) (h2 : d2 < 54666) (h3 : d3 < 54666) (hsq : sq < 64)
    (hm0 : s.getMem 0x2ec0#64 = BitVec.ofNat 64 d0) (hm1 : s.getMem 0x2ec8#64 = BitVec.ofNat 64 d1)
    (hm2 : s.getMem 0x2ed0#64 = BitVec.ofNat 64 d2) (hm3 : s.getMem 0x2ed8#64 = BitVec.ofNat 64 d3)
    (hmsq : s.getByte 0x49b2#64 = BitVec.ofNat 8 sq)
    (hn : NarrAt s TOP_IDX (BitVec.ofNat 129 (g + 2 ^ 16 * r)))
    (nd : Node) (hnd : NarrAt s RSN_HOOK nd) :
    match topRecomp ⟨g, r, [d0, d1, d2, d3], sq⟩ with
    | none =>
      ∃ t : MachineState, Steps verifyImage s 29 44 t ∧ t.pc = AutoLayout.VR_PC_ver_fail ∧
        (∀ a, t.getMem a = s.getMem a)
    | some node =>
      ∃ t : MachineState, Steps verifyImage s 47 62 t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 nd ∧ t.getReg .x15 = nodeLo1 nd ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
        NarrAt t TOP_IDX node ∧
        (∀ a : Word, a ≠ narrW TOP_IDX 0 → a ≠ narrW TOP_IDX 8 → t.getMem a = s.getMem a) ∧
        RegsPreserved rsnSpliceClob s t := by
  obtain ⟨s4, hst4, hpc4, hlo, hhi, hmem4, hregs4⟩ :=
    rsn179_head s hpc ha0 d0 d1 d2 d3 sq h0 h1 h2 h3 hsq hm0 hm1 hm2 hm3 hmsq
  have hrec : topRecomp ⟨g, r, [d0, d1, d2, d3], sq⟩ =
      if rsnQ d0 d1 d2 d3 sq < TOP_Q_LIMIT then
        some (BitVec.ofNat 129 (g + 2 ^ 16 * (r + 2 ^ 42 * rsnQ d0 d1 d2 d3 sq))) else none := by
    simp only [topRecomp, topPiecesQ_four]
  rw [hrec]
  by_cases hq : rsnQ d0 d1 d2 d3 sq < TOP_Q_LIMIT
  · rw [if_pos hq]
    dsimp only
    have hQ70 : rsnQ d0 d1 d2 d3 sq < 2 ^ 70 := by unfold TOP_Q_LIMIT at hq; omega
    -- [29..39] the two stores into `NARR[179]`, `li a0, 171; j read_sig_node`
    have hpc4' : s4.pc = RS + BitVec.ofNat 64 (4 * 29) := by rw [hpc4, if_pos hq]
    have hsubSt : CodeAt verifyImage (RS + BitVec.ofNat 64 (4 * 29)) rsBlkSt :=
      CodeAt.sub codeAt_rsn179 29 11 (by decide)
    have hoblSt : rsSymSt.res.obligs s4 := by
      simp only [Result.obligs, rsSymSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    have hst5 := symRun_reloc rsSymSt rsIndepSt hsubSt s4 hpc4' hoblSt
    set s5 := rsSymSt.res.st.toState s4 (rsSymSt.res.pc.eval s4 + (RS + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
      with hs5
    have hpc5 : s5.pc = AutoLayout.VR_PC_read_sig_node := by
      simp only [hs5, SymState.toState_pc, rsSymSt.res, E.eval]; decide
    have hregs5 : RegsPreserved [.x5, .x6, .x10, .x13, .x17] s4 s5 := SymState.regsPreserved rsPresSt s4 _
    have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 RSN_HOOK := by
      simp only [hs5, SymState.toState_getReg, rsSymSt.res, RegFile.get, E.eval, RSN_HOOK]
    have hm5 : ∀ a, s5.getMem a = memEval s4 rsSymSt.res.st.mem a := fun a => SymState.toState_getMem _ _ _ a
    have h4660 : narrW TOP_IDX 0 = 0x4660#64 := by decide
    have h4668 : narrW TOP_IDX 8 = 0x4668#64 := by decide
    have h4670 : narrW TOP_IDX 16 = 0x4670#64 := by decide
    have hs4_old : s4.getMem 0x4660#64 = nodeLo0 (BitVec.ofNat 129 (g + 2 ^ 16 * r)) := by
      rw [hmem4, ← h4660]; exact hn.1
    have hw0 : s5.getMem 0x4660#64 =
        nodeLo0 (BitVec.ofNat 129 (g + 2 ^ 16 * (r + 2 ^ 42 * rsnQ d0 d1 d2 d3 sq))) := by
      rw [hm5]
      simp only [rsSymSt.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.reduceAdd, BitVec.reduceEq,
        ↓reduceIte, hs4_old, hlo, e58_sh]
      exact rsn_word_lo0 hg hr
    have hw8 : s5.getMem 0x4668#64 =
        nodeLo1 (BitVec.ofNat 129 (g + 2 ^ 16 * (r + 2 ^ 42 * rsnQ d0 d1 d2 d3 sq))) := by
      rw [hm5]
      simp only [rsSymSt.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.reduceAdd, BitVec.reduceEq,
        ↓reduceIte, hlo, hhi, e6_sh, e58_sh]
      exact rsn_word_lo1 hg hr hQ70
    have hfar : ∀ a : Word, a ≠ 0x4660#64 → a ≠ 0x4668#64 → s5.getMem a = s.getMem a := by
      intro a h0' h8'
      rw [hm5, memEval_eq_of_ne, hmem4]
      intro kv hkv
      simp only [rsSymSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BitVec.reduceAdd] <;>
        first | exact h0' | exact h8'
    have hnarr5 : NarrAt s5 TOP_IDX (BitVec.ofNat 129 (g + 2 ^ 16 * (r + 2 ^ 42 * rsnQ d0 d1 d2 d3 sq))) := by
      refine ⟨by rw [h4660]; exact hw0, by rw [h4668]; exact hw8, ?_⟩
      rw [h4670, hfar _ (by decide) (by decide), ← h4670, hn.2.2, rsn_hiBit0 hg hr, rsn_hiBit hg hr hQ70]
    have hnd5 : NarrAt s5 RSN_HOOK nd :=
      ⟨(hfar _ (by decide) (by decide)).trans hnd.1, (hfar _ (by decide) (by decide)).trans hnd.2.1,
        (hfar _ (by decide) (by decide)).trans hnd.2.2⟩
    obtain ⟨t, hstR, hpcR, h14, h15, h16, hmemR, hregsR⟩ :=
      readSigNode_narr codeAt_readSigNode_verify s5 hpc5 RSN_HOOK (by decide) hs5_10 nd hnd5
    have hra : s5.getReg .x1 = s.getReg .x1 := by
      rw [hregs5 .x1 (by decide), hregs4 .x1 (by decide)]
    refine ⟨t, Steps.of_eq ((hst4.trans hst5).trans hstR) (by rfl) (by rfl), by rw [hpcR, hra], h14, h15, h16,
      ⟨(hmemR _).trans hnarr5.1, (hmemR _).trans hnarr5.2.1, (hmemR _).trans hnarr5.2.2⟩, ?_, ?_⟩
    · intro a ha0' ha8'
      rw [hmemR, hfar a (by rwa [h4660] at ha0') (by rwa [h4668] at ha8')]
    · exact (hregs4.trans hregs5 (c := [.x5, .x6, .x10, .x11, .x12, .x13, .x17]) (by decide) (by decide)).trans
        hregsR (by decide) (by decide)
  · rw [if_neg hq]
    dsimp only
    exact ⟨s4, hst4, by rw [hpc4, if_neg hq], hmem4⟩

/-! ### `vdec` (verify words `1275..1290`, `0x23ec`): one probe of a layer digest

`vdec` replaces `jal decode_wots` at verify word `316`. `a0 = l = gp`, the layer digest in `HOUT`.
`check_hwots_carry` (M1's `checkHwotsCarry_spec`); on accept `DIGV[l] = digit`, `wots_unrank` (M1's
`wotsUnrank_spec_verify`) writes the word at `DIGITS`, `a1 = step1Idx`, `a0 = 1`; on reject `a0 = 0`. The two callee
contracts are hypotheses `hchk`, `hunr` here, stated in the form M1's statements give after the frame lemmas
(`NOTES-machine-M1.md`); `decodePairC_eq_some_iff` turns M1's `(rank, carry)` into `decodePairC`. -/

/-- The `16` RV64IM instructions of `vdec` in `verifyImage` (`0x23ec..0x242c`, words `1275..1290`). -/
def vdecCode : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0x110000ef#32, 0x02050463#32, 0x00319293#32, 0x00003337#32,
  0x006282b3#32, 0xecc2b023#32, 0x00068613#32, 0x00018513#32, 0x4f8000ef#32, 0x00050593#32,
  0x00100513#32, 0x00013083#32, 0x01010113#32, 0x00008067#32
]

theorem vdecCode_len : vdecCode.length = 16 := rfl

set_option maxRecDepth 100000 in
theorem vdecCode_eq : AutoLayout.VR_CODE_vdec = vdecCode := rfl

theorem codeAt_vdec : CodeAt verifyImage AutoLayout.VR_PC_vdec vdecCode :=
  vdecCode_eq ▸ AutoLayout.codeAt_VR_vdec

private abbrev VD : Word := AutoLayout.VR_PC_vdec

/-- Registers `vdec` may change (the callees' clobber sets; `ra`, `sp` are restored). -/
def vdecClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private def vdBlk0   : List (BitVec 32) := (vdecCode.drop 0).take 2
private def vdBlkChk : List (BitVec 32) := (vdecCode.drop 3).take 1
private def vdBlkSt  : List (BitVec 32) := (vdecCode.drop 4).take 6
private def vdBlkOk  : List (BitVec 32) := (vdecCode.drop 11).take 4
private def vdBlkRet : List (BitVec 32) := (vdecCode.drop 13).take 2

shrincs_block vdSym0   := symRun {} vdBlk0   0x1000#64 4
shrincs_block vdSymChk := symRun {} vdBlkChk 0x1000#64 4
shrincs_block vdSymSt  := symRun {} vdBlkSt  0x1000#64 8
shrincs_block vdSymOk  := symRun {} vdBlkOk  0x1000#64 8
shrincs_block vdSymRet := symRun {} vdBlkRet 0x1000#64 4

private theorem vdIndep0   : allPcIndep vdBlk0   = true := rfl
private theorem vdIndepChk : allPcIndep vdBlkChk = true := rfl
private theorem vdIndepSt  : allPcIndep vdBlkSt  = true := rfl
private theorem vdIndepOk  : allPcIndep vdBlkOk  = true := rfl
private theorem vdIndepRet : allPcIndep vdBlkRet = true := rfl

private theorem vdPres0   : regFilePreserved [.x2] vdSym0.res.st.regs = true := rfl
private theorem vdPresChk : regFilePreserved [] vdSymChk.res.st.regs = true := rfl
private theorem vdPresSt  : regFilePreserved [.x5, .x6, .x10, .x12] vdSymSt.res.st.regs = true := rfl
private theorem vdPresOk  : regFilePreserved [.x1, .x2, .x10, .x11] vdSymOk.res.st.regs = true := rfl
private theorem vdPresRet : regFilePreserved [.x1, .x2] vdSymRet.res.st.regs = true := rfl

private theorem vdMemNilChk : vdSymChk.res.st.mem = [] := rfl
private theorem vdMemNilOk  : vdSymOk.res.st.mem = [] := rfl
private theorem vdMemNilRet : vdSymRet.res.st.mem = [] := rfl

private theorem Steps.of_jal_ra_code' {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (next target : Word)
    (hnext : base + BitVec.ofNat 64 (4 * idx) + 4#64 = next)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 off = target)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x1 next).setPC target) := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hst := Steps.of_jal_ra hf
  rwa [hpc, hnext, htgt] at hst

private theorem vdCallChk : ∀ s : MachineState, s.pc = VD + BitVec.ofNat 64 (4 * 2) →
    Steps verifyImage s 1 1
      ((s.setReg .x1 (VD + BitVec.ofNat 64 (4 * 3))).setPC AutoLayout.VR_PC_check_hwots_carry) :=
  Steps.of_jal_ra_code' codeAt_vdec 2 0x110000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vdCallUnr : ∀ s : MachineState, s.pc = VD + BitVec.ofNat 64 (4 * 10) →
    Steps verifyImage s 1 1
      ((s.setReg .x1 (VD + BitVec.ofNat 64 (4 * 11))).setPC AutoLayout.VR_PC_wots_unrank) :=
  Steps.of_jal_ra_code' codeAt_vdec 10 0x4f8000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem sp16_toNat {sp : Word} (hlo : 16 ≤ sp.toNat) :
    (sp + 0xfffffffffffffff0#64).toNat = sp.toNat - 16 := by
  rw [BitVec.toNat_add, show (0xfffffffffffffff0#64 : Word).toNat = 2 ^ 64 - 16 by decide]
  have := sp.isLt
  omega

private theorem sp16_back (sp : Word) : sp + 0xfffffffffffffff0#64 + 16#64 = sp := by
  rw [BitVec.add_assoc]; simp

/-- **`vdec`**: one probe of the layer-`l` digest `ans` (in `HOUT`, through `hchk`). Returns to `ra` with `sp`
    restored; on `decodePairC l ans = none` `a0 = 0`; on `some (v, d)` `a0 = 1`, `a1 = step1Idx l v`,
    `DIGV[l] = d` and the digits of `v` at `DIGITS`. At most `16 + 44 + U` steps and `16 + 62 + U` cycles
    (`U` = the unrank bound of `hunr`). -/
theorem vdec_spec (l : Nat) (hl : l < 4) (ans : BitVec 256) (U : Nat)
    (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_vdec)
    (hgp : s.getReg .x3 = BitVec.ofNat 64 l) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l)
    (hsp_lo : 0x10000 ≤ (s.getReg .x2).toNat) (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hchk : ∀ u : MachineState, u.pc = AutoLayout.VR_PC_check_hwots_carry →
      u.getReg .x10 = BitVec.ofNat 64 l →
      MemEqOutside [((s.getReg .x2).toNat - 16, (s.getReg .x2).toNat)] s u →
      ∃ (k c : Nat) (t : MachineState), k ≤ 44 ∧ c ≤ 62 ∧ Steps verifyImage u k c t ∧
        t.pc = u.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved vdecClob u t ∧ (∀ a, t.getMem a = u.getMem a) ∧
        match decodePairC l ans with
        | none => t.getReg .x10 = 0#64
        | some (v, d) => t.getReg .x10 = 1#64 ∧ t.getReg .x12 = BitVec.ofNat 64 d ∧
            ∃ rank, rank < N_HTX l ∧ Carry1.unrankWots l rank = v ∧
              t.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) ∧ t.getReg .x13 = BitVec.ofNat 64 (rank / 2 ^ 64))
    (hunr : ∀ (rank : Nat) (u : MachineState), rank < N_HTX l → u.pc = AutoLayout.VR_PC_wots_unrank →
      u.getReg .x10 = BitVec.ofNat 64 l → u.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) →
      u.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) → u.getReg .x2 = s.getReg .x2 + 0xfffffffffffffff0#64 →
      MemEqOutside [((s.getReg .x2).toNat - 16, (s.getReg .x2).toNat), (0x2ec0 + 8 * l, 0x2ec8 + 8 * l)] s u →
      ∃ (k c : Nat) (t : MachineState), k ≤ U ∧ c ≤ U ∧ Steps verifyImage u k c t ∧
        t.pc = u.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved vdecClob u t ∧
        MemEqOutside [(0x1300, 0x1318), ((u.getReg .x2).toNat - 96, (u.getReg .x2).toNat)] u t ∧
        t.getReg .x10 = BitVec.ofNat 64 (Scheme.step1Idx l (Carry1.unrankWots l rank)) ∧
        ∀ ci < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = wotsNat (Carry1.unrankWots l rank) ci) :
    ∃ (k c : Nat) (t : MachineState), k ≤ 16 + 44 + U ∧ c ≤ 16 + 62 + U ∧ Steps verifyImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved vdecClob s t ∧
      MemEqOutside [(0x1300, 0x1318), (0x2ec0 + 8 * l, 0x2ec8 + 8 * l),
        ((s.getReg .x2).toNat - 112, (s.getReg .x2).toNat)] s t ∧
      match decodePairC l ans with
      | none => t.getReg .x10 = 0#64
      | some (v, d) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 (Scheme.step1Idx l v) ∧
          t.getMem (BitVec.ofNat 64 (0x2ec0 + 8 * l)) = BitVec.ofNat 64 d ∧
          ∀ ci < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = wotsNat v ci := by
  set sp₀ := s.getReg .x2 with hsp₀
  have hslot := sp16_toNat (sp := sp₀) (by omega)
  have hvslot : accessValid (sp₀ + 0xfffffffffffffff0#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hslot]; omega) (by rw [hslot]; omega)
  -- [0..1] `addi sp, sp, -16; sd ra, 0(sp)`
  have hsub0 : CodeAt verifyImage VD vdBlk0 := by
    simpa [vdBlk0] using CodeAt.sub codeAt_vdec 0 2 (by decide)
  have hobl0 : vdSym0.res.obligs s := by
    simp only [Result.obligs, vdSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    simpa using hvslot
  have hst0 := symRun_reloc vdSym0 vdIndep0 hsub0 s hpc hobl0
  set s1 := vdSym0.res.st.toState s (vdSym0.res.pc.eval s + (VD - 0x1000#64)) with hs1
  have hpc1 : s1.pc = VD + BitVec.ofNat 64 (4 * 2) := by
    simp only [hs1, SymState.toState_pc, vdSym0.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x2] s s1 := SymState.regsPreserved vdPres0 s _
  have hs1_sp : s1.getReg .x2 = sp₀ + 0xfffffffffffffff0#64 := by
    simp [hs1, vdSym0.res, RegFile.get, E.eval, BinOp.eval, hsp₀]
  have hm1 : ∀ a, s1.getMem a = memEval s vdSym0.res.st.mem a := fun a => SymState.toState_getMem _ _ _ a
  have hs1_slot : s1.getMem (sp₀ + 0xfffffffffffffff0#64) = s.getReg .x1 := by
    rw [hm1]; simp [vdSym0.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp₀]
  have hmem1 : MemEqOutside [(sp₀.toNat - 16, sp₀.toNat)] s s1 := by
    intro a ha
    have hout := ha (sp₀.toNat - 16, sp₀.toNat) (by simp)
    have hne : a ≠ sp₀ + 0xfffffffffffffff0#64 := by
      intro h; rw [h, hslot] at hout; omega
    rw [hm1]; simp [vdSym0.res, memEval, Addr.eval, E.eval, BinOp.eval, ← hsp₀, hne]
  -- [2] `jal check_hwots_carry`
  have hstJ := vdCallChk s1 hpc1
  set s2 := (s1.setReg .x1 (VD + BitVec.ofNat 64 (4 * 3))).setPC AutoLayout.VR_PC_check_hwots_carry with hs2
  have hm2 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    rw [hs2, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 l := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregs1 .x10 (by decide), ha0]
  obtain ⟨kC, cC, t1, hkC, hcC, hstC, hpcC, hregsC, hmemC, hres⟩ :=
    hchk s2 rfl hs2_10 (fun a ha => (hm2 a).trans (hmem1 a ha))
  have hpcC' : t1.pc = VD + BitVec.ofNat 64 (4 * 3) := by
    rw [hpcC, hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  have hregs_t1 : ∀ r, r ∉ (.x1 :: .x2 :: vdecClob) → t1.getReg r = s.getReg r := fun r hr => by
    rw [hregsC r (fun h => hr (by simp [h])), hs2, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [← h])),
      hregs1 r (fun h => hr (by simp at h; simp [h]))]
  have hmem_t1 : ∀ a, t1.getMem a = s1.getMem a := fun a => (hmemC a).trans (hm2 a)
  have ht1_sp : t1.getReg .x2 = sp₀ + 0xfffffffffffffff0#64 := by
    rw [hregsC .x2 (by decide), hs2, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_sp]
  have ht1_gp : t1.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs_t1 .x3 (by decide), hgp]
  -- [3] `beqz a0, vdec_ret`
  have hsubChk : CodeAt verifyImage (VD + BitVec.ofNat 64 (4 * 3)) vdBlkChk := CodeAt.sub codeAt_vdec 3 1 (by decide)
  have hstK := symRun_reloc vdSymChk vdIndepChk hsubChk t1 hpcC' trivial
  set t2 := vdSymChk.res.st.toState t1 (vdSymChk.res.pc.eval t1 + (VD + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
    with ht2
  have hregs2 : RegsPreserved [] t1 t2 := SymState.regsPreserved vdPresChk t1 _
  have hmem2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil vdMemNilChk t1 _
  -- the return block `ld ra, 0(sp); addi sp, sp, 16` (words 13..14) and `ret` (word 15), from any state with
  -- `sp = sp₀ - 16` and the saved `ra` intact
  have hret : ∀ w : MachineState, w.pc = VD + BitVec.ofNat 64 (4 * 13) →
      w.getReg .x2 = sp₀ + 0xfffffffffffffff0#64 → w.getMem (sp₀ + 0xfffffffffffffff0#64) = s.getReg .x1 →
      ∃ z : MachineState, Steps verifyImage w 3 3 z ∧ z.pc = s.getReg .x1 &&& ~~~1#64 ∧
        z.getReg .x1 = s.getReg .x1 ∧ z.getReg .x2 = sp₀ ∧ RegsPreserved [.x1, .x2] w z ∧
        (∀ a, z.getMem a = w.getMem a) := by
    intro w hwpc hwsp hwra
    have hsubR : CodeAt verifyImage (VD + BitVec.ofNat 64 (4 * 13)) vdBlkRet := CodeAt.sub codeAt_vdec 13 2 (by decide)
    have hoblR : vdSymRet.res.obligs w := by
      simp only [Result.obligs, vdSymRet.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hwsp]
      simpa using hvslot
    have hstR := symRun_reloc vdSymRet vdIndepRet hsubR w hwpc hoblR
    set z0 := vdSymRet.res.st.toState w (vdSymRet.res.pc.eval w + (VD + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
      with hz0
    have hz0pc : z0.pc = VD + BitVec.ofNat 64 (4 * 15) := by
      simp only [hz0, SymState.toState_pc, vdSymRet.res, E.eval]; decide
    have hz0ra : z0.getReg .x1 = s.getReg .x1 := by
      simp only [hz0, SymState.toState_getReg, vdSymRet.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval,
        LoadKind.fromWord, hwsp]
      simpa using hwra
    have hz0sp : z0.getReg .x2 = sp₀ := by
      simp only [hz0, SymState.toState_getReg, vdSymRet.res, RegFile.get, E.eval, BinOp.eval, hwsp]
      exact sp16_back sp₀
    have hretS := Steps.of_ret codeAt_vdec 15 rfl z0 hz0pc
    refine ⟨_, hstR.trans hretS, ?_, ?_, ?_, ?_, ?_⟩
    · show z0.getReg .x1 &&& ~~~1#64 = _; rw [hz0ra]
    · rw [MachineState.getReg_setPC, hz0ra]
    · rw [MachineState.getReg_setPC, hz0sp]
    · exact (SymState.regsPreserved vdPresRet w _).trans (setPC_regsPreserved [] _ _) (fun _ h => h)
        (fun _ h => by simp at h)
    · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil vdMemNilRet w _ a
  cases hdec : decodePairC l ans with
  | none =>
    rw [hdec] at hres
    have hpc2 : t2.pc = VD + BitVec.ofNat 64 (4 * 13) := by
      simp only [ht2, SymState.toState_pc, vdSymChk.res, E.eval, CmpOp.eval, hres]; decide
    obtain ⟨z, hstZ, hzpc, hzra, hzsp, hregsZ, hmemZ⟩ :=
      hret t2 hpc2 (by rw [hregs2 .x2 (by decide), ht1_sp])
        (by rw [hmem2, hmem_t1, hs1_slot])
    have hall := ((hst0.trans hstJ).trans hstC).trans (hstK.trans hstZ)
    have e0s : vdSym0.res.steps = 2 := rfl
    have e0c : vdSym0.res.cycles = 2 := rfl
    have eKs : vdSymChk.res.steps = 1 := rfl
    have eKc : vdSymChk.res.cycles = 1 := rfl
    refine ⟨_, _, z, ?_, ?_, hall, hzpc, ?_, ?_, ?_⟩
    · rw [e0s, eKs]; omega
    · rw [e0c, eKc]; omega
    · intro r hr
      by_cases h1 : r = .x1
      · subst h1; exact hzra
      by_cases h2 : r = .x2
      · subst h2; exact hzsp
      rw [hregsZ r (by simp [h1, h2]), hregs2 r (by simp), hregs_t1 r (by simp [h1, h2, hr])]
    · intro a ha
      rw [hmemZ, hmem2, hmem_t1, hmem1 a (fun rng hr => by
        simp only [List.mem_singleton] at hr; subst hr
        have := ha (sp₀.toNat - 112, sp₀.toNat) (by simp)
        simp only at this ⊢; omega)]
    · show z.getReg .x10 = 0#64
      rw [hregsZ .x10 (by decide), hregs2 .x10 (by decide), hres]
  | some vd =>
    obtain ⟨v, d⟩ := vd
    rw [hdec] at hres
    obtain ⟨hres10, hres12, rank, hrank, hrankv, hres11, hres13⟩ := hres
    have e3 : (3#64 : Word).toNat % 64 = 3 := rfl
    have hpc2 : t2.pc = VD + BitVec.ofNat 64 (4 * 4) := by
      simp only [ht2, SymState.toState_pc, vdSymChk.res, E.eval, CmpOp.eval, hres10]; decide
    -- [4..9] `DIGV[l] = a2 (= d)`, `a2 = a3 (rank / 2^64)`, `a0 = gp (= l)`
    have hsubSt : CodeAt verifyImage (VD + BitVec.ofNat 64 (4 * 4)) vdBlkSt := CodeAt.sub codeAt_vdec 4 6 (by decide)
    have ht2_gp : t2.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs2 .x3 (by decide), ht1_gp]
    have hoblSt : vdSymSt.res.obligs t2 := by
      simp only [Result.obligs, vdSymSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ht2_gp, e3]
      interval_cases l <;> decide
    have hstS := symRun_reloc vdSymSt vdIndepSt hsubSt t2 hpc2 hoblSt
    set t3 := vdSymSt.res.st.toState t2 (vdSymSt.res.pc.eval t2 + (VD + BitVec.ofNat 64 (4 * 4) - 0x1000#64))
      with ht3
    have hpc3 : t3.pc = VD + BitVec.ofNat 64 (4 * 10) := by
      simp only [ht3, SymState.toState_pc, vdSymSt.res, E.eval]; decide
    have hregs3 : RegsPreserved [.x5, .x6, .x10, .x12] t2 t3 := SymState.regsPreserved vdPresSt t2 _
    have hm3 : ∀ a, t3.getMem a = memEval t2 vdSymSt.res.st.mem a := fun a => SymState.toState_getMem _ _ _ a
    have h12 : t2.getReg .x12 = BitVec.ofNat 64 d := by rw [hregs2 .x12 (by decide), hres12]
    have ht3_dv : t3.getMem (BitVec.ofNat 64 (0x2ec0 + 8 * l)) = BitVec.ofNat 64 d := by
      rw [hm3]
      simp only [vdSymSt.res, memEval, Addr.eval, E.eval, BinOp.eval, ht2_gp, e3, h12]
      interval_cases l <;> simp
    have hmem3 : ∀ a, a ≠ BitVec.ofNat 64 (0x2ec0 + 8 * l) → t3.getMem a = t2.getMem a := by
      intro a ha
      rw [hm3, memEval_eq_of_ne]
      intro kv hkv
      simp only [vdSymSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv
      simp only [Addr.eval, E.eval, BinOp.eval, ht2_gp, e3]
      interval_cases l <;> simpa using ha
    have ht3_10 : t3.getReg .x10 = BitVec.ofNat 64 l := by
      simp only [ht3, SymState.toState_getReg, vdSymSt.res, RegFile.get, E.eval, ht2_gp]
    have ht3_12 : t3.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) := by
      have : t3.getReg .x12 = t2.getReg .x13 := by
        simp only [ht3, SymState.toState_getReg, vdSymSt.res, RegFile.get, E.eval]
      rw [this, hregs2 .x13 (by decide), hres13]
    have ht3_11 : t3.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) := by
      rw [hregs3 .x11 (by decide), hregs2 .x11 (by decide), hres11]
    have ht3_sp : t3.getReg .x2 = sp₀ + 0xfffffffffffffff0#64 := by
      rw [hregs3 .x2 (by decide), hregs2 .x2 (by decide), ht1_sp]
    -- [10] `jal wots_unrank`
    have hstJU := vdCallUnr t3 hpc3
    set u := (t3.setReg .x1 (VD + BitVec.ofNat 64 (4 * 11))).setPC AutoLayout.VR_PC_wots_unrank with hu
    have hu_r : ∀ r, r ≠ .x1 → u.getReg r = t3.getReg r := fun r hr => by
      rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have hmu : ∀ a, u.getMem a = t3.getMem a := fun a => by
      rw [hu, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hdv_lt : 0x2ec8 + 8 * l ≤ sp₀.toNat - 112 := by omega
    have hfr_u : MemEqOutside [(sp₀.toNat - 16, sp₀.toNat), (0x2ec0 + 8 * l, 0x2ec8 + 8 * l)] s u := by
      intro a ha
      have h2 := ha (0x2ec0 + 8 * l, 0x2ec8 + 8 * l) (by simp)
      have hne : a ≠ BitVec.ofNat 64 (0x2ec0 + 8 * l) := by
        intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at h2; simp only at h2; omega
      rw [hmu, hmem3 a hne, hmem2, hmem_t1, hmem1 a (fun rng hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact ha _ (by simp))]
    obtain ⟨kU, cU, t4, hkU, hcU, hstU, hpcU, hregsU, hmemU, hU10, hUdig⟩ :=
      hunr rank u hrank rfl (by rw [hu_r .x10 (by decide), ht3_10]) (by rw [hu_r .x11 (by decide), ht3_11])
        (by rw [hu_r .x12 (by decide), ht3_12]) (by rw [hu_r .x2 (by decide), ht3_sp]) hfr_u
    have hu_sp : (u.getReg .x2).toNat = sp₀.toNat - 16 := by rw [hu_r .x2 (by decide), ht3_sp, hslot]
    have hpcU' : t4.pc = VD + BitVec.ofNat 64 (4 * 11) := by
      rw [hpcU, hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
    have ht4_sp : t4.getReg .x2 = sp₀ + 0xfffffffffffffff0#64 := by
      rw [hregsU .x2 (by decide), hu_r .x2 (by decide), ht3_sp]
    have ht4_slot : t4.getMem (sp₀ + 0xfffffffffffffff0#64) = s.getReg .x1 := by
      rw [hmemU _ (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · rw [hslot]; simp only; omega
          · rw [hslot, hu_sp]; simp only; omega),
        hmu, hmem3 _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [hslot, bv_ofNat_toNat_of_lt (by omega)] at this; omega),
        hmem2, hmem_t1, hs1_slot]
    -- [11..14] `mv a1, a0; li a0, 1; ld ra, 0(sp); addi sp, sp, 16`, [15] `ret`
    have hsubOk : CodeAt verifyImage (VD + BitVec.ofNat 64 (4 * 11)) vdBlkOk := CodeAt.sub codeAt_vdec 11 4 (by decide)
    have hoblOk : vdSymOk.res.obligs t4 := by
      simp only [Result.obligs, vdSymOk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ht4_sp]
      simpa using hvslot
    have hstO := symRun_reloc vdSymOk vdIndepOk hsubOk t4 hpcU' hoblOk
    set t5 := vdSymOk.res.st.toState t4 (vdSymOk.res.pc.eval t4 + (VD + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
      with ht5
    have hpc5 : t5.pc = VD + BitVec.ofNat 64 (4 * 15) := by
      simp only [ht5, SymState.toState_pc, vdSymOk.res, E.eval]; decide
    have hregs5 : RegsPreserved [.x1, .x2, .x10, .x11] t4 t5 := SymState.regsPreserved vdPresOk t4 _
    have hmem5 : ∀ a, t5.getMem a = t4.getMem a := SymState.memEq_of_nil vdMemNilOk t4 _
    have ht5_ra : t5.getReg .x1 = s.getReg .x1 := by
      simp only [ht5, SymState.toState_getReg, vdSymOk.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval,
        LoadKind.fromWord, ht4_sp]
      simpa using ht4_slot
    have ht5_sp : t5.getReg .x2 = sp₀ := by
      simp only [ht5, SymState.toState_getReg, vdSymOk.res, RegFile.get, E.eval, BinOp.eval, ht4_sp]
      exact sp16_back sp₀
    have ht5_10 : t5.getReg .x10 = 1#64 := by
      simp only [ht5, SymState.toState_getReg, vdSymOk.res, RegFile.get, E.eval]
    have ht5_11 : t5.getReg .x11 = BitVec.ofNat 64 (Scheme.step1Idx l v) := by
      have : t5.getReg .x11 = t4.getReg .x10 := by
        simp only [ht5, SymState.toState_getReg, vdSymOk.res, RegFile.get, E.eval]
      rw [this, hU10, hrankv]
    have hretS := Steps.of_ret codeAt_vdec 15 rfl t5 hpc5
    set z := t5.setPC (t5.getReg .x1 &&& ~~~1#64) with hz
    have hall := (((((hst0.trans hstJ).trans hstC).trans hstK).trans hstS).trans
      ((hstJU.trans hstU).trans (hstO.trans hretS)))
    have e0s : vdSym0.res.steps = 2 := rfl
    have e0c : vdSym0.res.cycles = 2 := rfl
    have eKs : vdSymChk.res.steps = 1 := rfl
    have eKc : vdSymChk.res.cycles = 1 := rfl
    have eSs : vdSymSt.res.steps = 6 := rfl
    have eSc : vdSymSt.res.cycles = 6 := rfl
    have eOs : vdSymOk.res.steps = 4 := rfl
    have eOc : vdSymOk.res.cycles = 4 := rfl
    have hmem_t4 : ∀ a : Word, (∀ rng ∈ [((0x1300 : Nat), (0x1318 : Nat)), (0x2ec0 + 8 * l, 0x2ec8 + 8 * l),
        (sp₀.toNat - 112, sp₀.toNat)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → t4.getMem a = s.getMem a := by
      intro a ha
      have hA := ha (0x1300, 0x1318) (by simp)
      have hB := ha (0x2ec0 + 8 * l, 0x2ec8 + 8 * l) (by simp)
      have hC := ha (sp₀.toNat - 112, sp₀.toNat) (by simp)
      simp only at hA hB hC
      have hne : a ≠ BitVec.ofNat 64 (0x2ec0 + 8 * l) := by
        intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at hB; omega
      rw [hmemU a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact hA
          · rw [hu_sp]; simp only; omega),
        hmu, hmem3 a hne, hmem2, hmem_t1, hmem1 a (fun rng hr => by
          simp only [List.mem_singleton] at hr; subst hr; simp only; omega)]
    refine ⟨_, _, z, ?_, ?_, hall, ?_, ?_, ?_, ?_⟩
    · rw [e0s, eKs, eSs, eOs]; omega
    · rw [e0c, eKc, eSc, eOc]; omega
    · rw [hz]; show t5.getReg .x1 &&& ~~~1#64 = _; rw [ht5_ra]
    · intro r hr
      by_cases h1 : r = .x1
      · subst h1; rw [hz, MachineState.getReg_setPC, ht5_ra]
      by_cases h2 : r = .x2
      · subst h2; rw [hz, MachineState.getReg_setPC, ht5_sp]
      have hr' : r ∉ vdecClob := hr
      have n5 : r ∉ [Reg.x1, .x2, .x10, .x11] := by
        intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
        · exact hr' (by decide)
        · exact hr' (by decide)
      have n3 : r ∉ [Reg.x5, .x6, .x10, .x12] := by
        intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> exact hr' (by decide)
      have nT : r ∉ (Reg.x1 :: Reg.x2 :: vdecClob) := by
        intro h; simp only [List.mem_cons] at h
        rcases h with rfl | rfl | h
        · exact h1 rfl
        · exact h2 rfl
        · exact hr' h
      rw [hz, MachineState.getReg_setPC, hregs5 r n5, hregsU r hr', hu_r r h1, hregs3 r n3,
        hregs2 r (by simp), hregs_t1 r nT]
    · intro a ha
      rw [hz, MachineState.getMem_setPC, hmem5, hmem_t4 a ha]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hz, MachineState.getReg_setPC, ht5_10]
      · rw [hz, MachineState.getReg_setPC, ht5_11]
      · rw [hz, MachineState.getMem_setPC, hmem5, hmemU _ (fun rng hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · rw [bv_ofNat_toNat_of_lt (by omega)]; simp only; omega
            · rw [bv_ofNat_toNat_of_lt (by omega), hu_sp]; simp only; omega),
          hmu, ht3_dv]
      · intro ci hci
        have hb : z.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = t4.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
          unfold MachineState.getByte; rw [hz, MachineState.getMem_setPC, hmem5]
        rw [hb, hUdig ci hci, hrankv]

end ShrincsGolfCandidate.Bgs4.Machine.VerCarry
