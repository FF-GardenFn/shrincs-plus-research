import ShrincsGolfCandidate.Bgs4.Machine.GcTable

/-!
# Carry1 signer: the appended target stubs `node_split` and `htsel` (`SignTargets.lean`)

New file of the Carry1 entry built on the accepted 2,881-byte leader (the organizer's repository, Apache License
2.0). Proof patterns are the leader's (`SignHt.lean`, `SignStart.lean`); `rv64_divu_ofNat` / `rv64_remu_ofNat` are
copied from the earlier accepted family's `CodebookHelpers.lean` (same licence). Code: `carry1/asm/flows.py`.

* `node_split` (sign words `1758..1783`, pc `0x2b78`): for a node `x < 2^128` in `a4, a5` and `a2 = out`, writes
  `out[l] = nodeDigit l x` for `l < 4` and `out[4] = topSq x` (the last quotient, `= nodeDigit 4 x` on the honest
  range); one call of `divmod128_64` (hypothesis `DivmodSpec`, the earlier family's `divmod128_64_spec`).
* `htsel` (sign words `1802..1818`, pc `0x2c28`): `gp = 0` and `TGT[l] = TG[(tp >> 36) xor 1][l]` for `l < 4`;
  with `TgAt s tbl` this is `TGT[l] = layerTgt tbl pos l`.

Main results: `nodeSplit_spec`, `htsel_spec`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignTargets

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Carry1
open ShrincsGolfCandidate.Bgs4.Security.WaveD
open ShrincsGolfCandidate.Bgs4.Codebook

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. The decoder group's `divmod128_64` (hypothesis; the earlier family's `divmod128_64_spec`) -/

/-- Registers `divmod128_64` may change (the earlier family's `divmod128_64Clob`). -/
def dmClob : List Reg := [.x5, .x6, .x7, .x10, .x11]

/-- The contract of `divmod128_64` at its sign-image address (`O/UnrankWots.lean` `divmod128_64_spec`):
    for `hi < d < 2^63`, `lo < 2^64`, `a0 = (hi 2^64 + lo) / d`, `a1 = (hi 2^64 + lo) % d`, no memory writes. -/
def DivmodSpec : Prop :=
  ∀ (hi lo d : Nat), hi < d → d < 2 ^ 63 → lo < 2 ^ 64 → ∀ s : MachineState,
    s.pc = AutoLayout.SG_PC_divmod128_64 →
    s.getReg .x10 = BitVec.ofNat 64 hi → s.getReg .x11 = BitVec.ofNat 64 lo →
    s.getReg .x12 = BitVec.ofNat 64 d →
    ∃ k c t, k ≤ 645 ∧ c ≤ 645 ∧ Steps signImage s k c t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 ((hi * 2 ^ 64 + lo) / d) ∧
      t.getReg .x11 = BitVec.ofNat 64 ((hi * 2 ^ 64 + lo) % d) ∧
      RegsPreserved dmClob s t ∧ (∀ a, t.getMem a = s.getMem a)

/-- The eight `HT_PARAMS[l]` fields the signer reads and `cinit` keeps (the leader's `HtParamsTableAt` without the
    `+32 .. +56` fields, which `cinit` rewrites for the decoder group). -/
def HtKeepAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    s.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
    s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    s.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase l)

theorem HtKeepAt.of_htParams {s : MachineState} (h : TablesAndCtrs.HtParamsTableAt s) : HtKeepAt s := by
  intro l hl
  obtain ⟨h0, h8, h16, h24, _, _, _, _, h64, h72, h80, h104⟩ := h l hl
  exact ⟨h0, h8, h16, h24, h64, h72, h80, h104⟩

theorem HtKeepAt.ttParams {s : MachineState} (h : HtKeepAt s) : GcTable.TtParamsAt s := by
  obtain ⟨_, h8, h16, _, _, _, h80, _⟩ := h 3 (by norm_num)
  exact ⟨h8, h16, h80⟩

/-! ### 2. Arithmetic helpers -/

theorem rv64_divu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n / d) := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1
    simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
    bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem rv64_remu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n % d) := by
  unfold rv64_remu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1
    simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
    bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn)]

/-- `sp - k` for a register value `sp ≥ k` (the symbolic executor's `sp + (2^64 - k)`). -/
theorem add_neg_toNat (sp : Word) (k : Nat) (hk : k ≤ sp.toNat) (hk64 : 0 < k) (hk' : k < 2 ^ 64) :
    (sp + BitVec.ofNat 64 (2 ^ 64 - k)).toNat = sp.toNat - k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := sp.isLt
  rw [Nat.mod_eq_of_lt (show 2 ^ 64 - k < 2 ^ 64 by omega)]
  omega

theorem ofNat_add_ne (out a b : Nat) (hab : a ≠ b) (ha : a < 64) (hb : b < 64) (hout : out + 64 < 2 ^ 64) :
    BitVec.ofNat 64 (out + a) ≠ BitVec.ofNat 64 out + BitVec.ofNat 64 b := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega)] at this
  omega

theorem not_mem_of_sub {r : Reg} {l1 l2 : List Reg} (h : r ∉ l2) (hsub : ∀ x ∈ l1, x ∈ l2) : r ∉ l1 :=
  fun h1 => h (hsub r h1)

theorem bv_ofNat_xor_one' (a : Nat) : BitVec.ofNat 64 a ^^^ 1#64 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, BitVec.getLsbD_one, Nat.testBit_xor,
    hi, decide_true, Bool.true_and]

/-! ### 3. The digits of a top node -/

/-- The last quotient of `node_split`: `topQ x / (T0 T1 T2 T3)` (`= nodeDigit 4 x` when `x < 69 · 2^121`). -/
def topSq (x : Node) : Nat := topQ x / 58099 / 58099 / 54666 / 54666

theorem nodeDigit_zero (x : Node) : nodeDigit 0 x = topQ x % 58099 := by
  simp [nodeDigit, topRadices, htDigitRadix, FracCodec.decode]

theorem nodeDigit_one (x : Node) : nodeDigit 1 x = topQ x / 58099 % 58099 := by
  simp [nodeDigit, topRadices, htDigitRadix, FracCodec.decode]

theorem nodeDigit_two (x : Node) : nodeDigit 2 x = topQ x / 58099 / 58099 % 54666 := by
  simp [nodeDigit, topRadices, htDigitRadix, FracCodec.decode]

theorem nodeDigit_three (x : Node) : nodeDigit 3 x = topQ x / 58099 / 58099 / 54666 % 54666 := by
  simp [nodeDigit, topRadices, htDigitRadix, FracCodec.decode]

theorem nodeDigit_four (x : Node) : nodeDigit 4 x = topSq x % 64 := by
  simp [nodeDigit, topRadices, htDigitRadix, FracCodec.decode, topSq, TOP_SQ_RADIX]

/-- On the honest range the last quotient is the radix-`64` digit `sq`. -/
theorem topSq_eq_nodeDigit_four (x : Node) (hx : x.toNat < 69 * 2 ^ 121) : topSq x = nodeDigit 4 x := by
  rw [nodeDigit_four]
  have : topSq x < 64 := by
    unfold topSq topQ
    have : x.toNat / 2 ^ 58 < 69 * 2 ^ 63 := by omega
    omega
  omega

/-! ### 4. `node_split` -/

/-- `signCode[i, i + n)`. -/
def sc (i n : Nat) : List (BitVec 32) := (signCode.drop i).take n

shrincs_block nsSymA := symRun {} (sc 1758 10) 0x2b78#64 12
shrincs_block nsSymB := symRun {} (sc 1768 13) 0x2ba0#64 16
shrincs_block nsSymC := symRun {} (sc 1781 3) 0x2bd4#64 5

theorem nsCodeA : CodeAt signImage 0x2b78#64 (sc 1758 10) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem nsCodeB : CodeAt signImage 0x2ba0#64 (sc 1768 13) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem nsCodeC : CodeAt signImage 0x2bd4#64 (sc 1781 3) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem nsPresA : regFilePreserved [.x1, .x2, .x5, .x10, .x11, .x12, .x13] nsSymA.res.st.regs = true := rfl
theorem nsPresB : regFilePreserved [.x5, .x6, .x10] nsSymB.res.st.regs = true := rfl
theorem nsPresC : regFilePreserved [.x1, .x2] nsSymC.res.st.regs = true := rfl
theorem nsMemNilC : nsSymC.res.st.mem = [] := rfl

/-- Registers `node_split` may change (`ra` is restored to its entry value; `sp` too). -/
def nsClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13]

def NS_STEPS : Nat := 26 + 645
def NS_CYCLES : Nat := 44 + 645

theorem lo1_shr58 (x : Node) (hx : x.toNat < 2 ^ 128) :
    nodeLo1 x >>> 58 = BitVec.ofNat 64 (x.toNat / 2 ^ 122) := by
  have e1 : nodeLo1 x = BitVec.ofNat 64 (x.toNat / 2 ^ 64 % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by norm_num))]
  rw [e1, bv_ofNat_shr (Nat.mod_lt _ (by norm_num))]
  congr 1
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_div_eq_div_mul, ← pow_add]

theorem qlo_eq (x : Node) :
    (nodeLo0 x >>> 58) ||| (nodeLo1 x <<< 6) = BitVec.ofNat 64 (x.toNat / 2 ^ 58 % 2 ^ 64) := by
  have e0 : nodeLo0 x = BitVec.ofNat 64 (x.toNat % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by norm_num))]
  have e1 : nodeLo1 x = BitVec.ofNat 64 (x.toNat / 2 ^ 64 % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by norm_num))]
  rw [e0, e1, bv_ofNat_shr (Nat.mod_lt _ (by norm_num))]
  have h6 : BitVec.ofNat 64 (x.toNat / 2 ^ 64 % 2 ^ 64) <<< 6 =
      BitVec.ofNat 64 (x.toNat / 2 ^ 64 % 2 ^ 58) <<< 6 := by
    rw [bv_ofNat_shl, bv_ofNat_shl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  rw [h6, bv_or_shift_eq_add (by omega) (by norm_num) (by omega)]
  congr 1
  omega

/-- The symbolic executor's `-16`. -/
theorem neg16_eq : (0xfffffffffffffff0#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 16) := by decide

/-- **`node_split`**: for `x < 2^128` in `a4, a5` (`nodeLo0`, `nodeLo1`) and `a2 = out`, writes the four layer digits
    `nodeDigit l x` to `out + 8 l` and the last quotient `topSq x` to `out + 32`; `sp` is restored, the only other
    writes are the `16`-byte frame below `sp`. -/
theorem nodeSplit_spec (hdm : DivmodSpec) (x : Node) (hx : x.toNat < 2 ^ 128) (out : Nat) (hal : out % 8 = 0)
    (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_node_split)
    (hsp : 16 ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat ≤ 2 ^ 24 ∧ (s.getReg .x2).toNat % 8 = 0)
    (hdisj : out + 40 ≤ (s.getReg .x2).toNat - 16)
    (h14 : s.getReg .x14 = nodeLo0 x) (h15 : s.getReg .x15 = nodeLo1 x)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 out) :
    ∃ k c t, k ≤ NS_STEPS ∧ c ≤ NS_CYCLES ∧ Steps signImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = s.getReg .x2 ∧
      (∀ l < 4, t.getMem (BitVec.ofNat 64 (out + 8 * l)) = BitVec.ofNat 64 (nodeDigit l x)) ∧
      t.getMem (BitVec.ofNat 64 (out + 32)) = BitVec.ofNat 64 (topSq x) ∧
      RegsPreserved nsClob s t ∧
      MemEqOutside [(out, out + 40), ((s.getReg .x2).toNat - 16, (s.getReg .x2).toNat - 8)] s t := by
  obtain ⟨hsp16, hspM, hsp8⟩ := hsp
  have hsp16' : (s.getReg .x2 + 0xfffffffffffffff0#64).toNat = (s.getReg .x2).toNat - 16 := by
    rw [neg16_eq]; exact add_neg_toNat _ 16 hsp16 (by norm_num) (by norm_num)
  have hvsp : accessValid (s.getReg .x2 + 0xfffffffffffffff0#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hsp16']; unfold MEMORY_BYTES; omega) (by rw [hsp16']; omega)
  -- block A: prologue, `q` into `a0, a1`, `a2 = T0`, `jal divmod128_64`
  have hoblA : nsSymA.res.obligs s := by
    simp only [Result.obligs, nsSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact hvsp
  have hstA := symRun_sound nsSymA nsCodeA s hpc hoblA
  have h1ra := Result.toState_getMem_of_read nsSymA.res s (cfg := {})
    (k := ⟨some (.reg .x2), 0xfffffffffffffff0#64⟩) rfl trivial
  simp only [Addr.eval, E.eval] at h1ra
  set s1 := nsSymA.res.toState s with hs1
  have hpc1 : s1.pc = AutoLayout.SG_PC_divmod128_64 := by
    simp only [hs1, Result.toState_pc, nsSymA.res, E.eval] <;> rfl
  have hregs1 : RegsPreserved [.x1, .x2, .x5, .x10, .x11, .x12, .x13] s s1 :=
    SymState.regsPreserved nsPresA s _
  have h1x1 : s1.getReg .x1 = 0x2ba0#64 := by simp [hs1, nsSymA.res, RegFile.get, E.eval]
  have h1x2 : s1.getReg .x2 = s.getReg .x2 + 0xfffffffffffffff0#64 := by
    simp [hs1, nsSymA.res, RegFile.get, E.eval, BinOp.eval]
  have h1x10 : s1.getReg .x10 = BitVec.ofNat 64 (x.toNat / 2 ^ 122) := by
    rw [← lo1_shr58 x hx, ← h15]; simp [hs1, nsSymA.res, RegFile.get, E.eval, BinOp.eval]
  have h1x11 : s1.getReg .x11 = BitVec.ofNat 64 (x.toNat / 2 ^ 58 % 2 ^ 64) := by
    rw [← qlo_eq x, ← h14, ← h15]; simp [hs1, nsSymA.res, RegFile.get, E.eval, BinOp.eval]
  have h1x12 : s1.getReg .x12 = BitVec.ofNat 64 58099 := by
    simp [hs1, nsSymA.res, RegFile.get, E.eval, BinOp.eval]
  have h1x13 : s1.getReg .x13 = BitVec.ofNat 64 out := by
    rw [← h12]; simp [hs1, nsSymA.res, RegFile.get, E.eval, BinOp.eval]
  have h1mem : ∀ a, a ≠ s.getReg .x2 + 0xfffffffffffffff0#64 → s1.getMem a = s.getMem a := by
    intro a ha
    apply Result.toState_getMem_frame
    intro p hp
    simp only [nsSymA.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simpa [Addr.eval, E.eval] using ha
  -- `divmod128_64`: `q = x >> 58`, `a0 = q / T0`, `a1 = q % T0`
  have hhi : x.toNat / 2 ^ 122 < 58099 := by omega
  obtain ⟨k2, c2, t2, hk2, hc2, hst2, hpc2, h2x10, h2x11, hregs2, hmem2⟩ :=
    hdm (x.toNat / 2 ^ 122) (x.toNat / 2 ^ 58 % 2 ^ 64) 58099 hhi (by norm_num) (Nat.mod_lt _ (by norm_num))
      s1 hpc1 h1x10 h1x11 h1x12
  set q := x.toNat / 2 ^ 58 with hqdef
  have hq : x.toNat / 2 ^ 122 * 2 ^ 64 + x.toNat / 2 ^ 58 % 2 ^ 64 = q := by
    have : x.toNat / 2 ^ 122 = x.toNat / 2 ^ 58 / 2 ^ 64 := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    rw [this, hqdef]; exact Nat.div_add_mod' _ _
  rw [hq] at h2x10 h2x11
  have hqlt : q < 2 ^ 70 := by rw [hqdef]; omega
  have hpc2' : t2.pc = 0x2ba0#64 := by rw [hpc2, h1x1]; decide
  have h2x12 : t2.getReg .x12 = BitVec.ofNat 64 58099 := (hregs2 .x12 (by decide)).trans h1x12
  have h2x13 : t2.getReg .x13 = BitVec.ofNat 64 out := (hregs2 .x13 (by decide)).trans h1x13
  have h2x2 : t2.getReg .x2 = s.getReg .x2 + 0xfffffffffffffff0#64 := (hregs2 .x2 (by decide)).trans h1x2
  -- block B: the five digit stores
  have hout64 : out + 64 < 2 ^ 64 := by omega
  have hadr : ∀ k, t2.getReg .x13 + BitVec.ofNat 64 k = BitVec.ofNat 64 (out + k) := by
    intro k; rw [h2x13, bv_ofNat_add]
  have hvalid : ∀ k, k ≤ 32 → k % 8 = 0 → accessValid (BitVec.ofNat 64 (out + k)) 8 = true := by
    intro k hk hk8
    exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hoblB : nsSymB.res.obligs t2 := by
    simp only [Result.obligs, nsSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hadr]
    and_intros <;>
      first
        | exact hvalid 32 (by norm_num) (by norm_num) | exact hvalid 24 (by norm_num) (by norm_num)
        | exact hvalid 16 (by norm_num) (by norm_num) | exact hvalid 8 (by norm_num) (by norm_num)
        | simpa [h2x13] using hvalid 0 (by norm_num) (by norm_num)
  have hstB := symRun_sound nsSymB nsCodeB t2 hpc2' hoblB
  have hd1 : q / 58099 < 2 ^ 64 := by omega
  have e1 : rv64_remu (BitVec.ofNat 64 (q / 58099)) (BitVec.ofNat 64 58099) =
      BitVec.ofNat 64 (q / 58099 % 58099) := rv64_remu_ofNat _ _ hd1 (by norm_num) (by norm_num)
  have e2 : rv64_divu (BitVec.ofNat 64 (q / 58099)) (BitVec.ofNat 64 58099) =
      BitVec.ofNat 64 (q / 58099 / 58099) := rv64_divu_ofNat _ _ hd1 (by norm_num) (by norm_num)
  have e3 : rv64_remu (BitVec.ofNat 64 (q / 58099 / 58099)) (BitVec.ofNat 64 54666) =
      BitVec.ofNat 64 (q / 58099 / 58099 % 54666) := rv64_remu_ofNat _ _ (by omega) (by norm_num) (by norm_num)
  have e4 : rv64_divu (BitVec.ofNat 64 (q / 58099 / 58099)) (BitVec.ofNat 64 54666) =
      BitVec.ofNat 64 (q / 58099 / 58099 / 54666) := rv64_divu_ofNat _ _ (by omega) (by norm_num) (by norm_num)
  have e5 : rv64_remu (BitVec.ofNat 64 (q / 58099 / 58099 / 54666)) (BitVec.ofNat 64 54666) =
      BitVec.ofNat 64 (q / 58099 / 58099 / 54666 % 54666) :=
    rv64_remu_ofNat _ _ (by omega) (by norm_num) (by norm_num)
  have e6 : rv64_divu (BitVec.ofNat 64 (q / 58099 / 58099 / 54666)) (BitVec.ofNat 64 54666) =
      BitVec.ofNat 64 (q / 58099 / 58099 / 54666 / 54666) :=
    rv64_divu_ofNat _ _ (by omega) (by norm_num) (by norm_num)
  have r0 := Result.toState_getMem_of_read nsSymB.res t2 (cfg := {}) (k := ⟨some (.reg .x13), 0#64⟩) rfl trivial
  have r8 := Result.toState_getMem_of_read nsSymB.res t2 (cfg := {}) (k := ⟨some (.reg .x13), 8#64⟩) rfl trivial
  have r16 := Result.toState_getMem_of_read nsSymB.res t2 (cfg := {}) (k := ⟨some (.reg .x13), 16#64⟩) rfl trivial
  have r24 := Result.toState_getMem_of_read nsSymB.res t2 (cfg := {}) (k := ⟨some (.reg .x13), 24#64⟩) rfl trivial
  have r32 := Result.toState_getMem_of_read nsSymB.res t2 (cfg := {}) (k := ⟨some (.reg .x13), 32#64⟩) rfl trivial
  simp only [Addr.eval, E.eval, BinOp.eval, hadr, h2x10, h2x11, h2x12, e1, e2, e3, e4, e5, e6] at r0 r8 r16 r24 r32
  have hmB : ∀ a : Word, (a.toNat < out ∨ out + 40 ≤ a.toNat) → (nsSymB.res.toState t2).getMem a = t2.getMem a := by
    intro a ha
    apply Result.toState_getMem_frame
    intro p hp
    have hne : ∀ k, k ≤ 32 → a ≠ BitVec.ofNat 64 (out + k) := by
      intro k hk heq
      rw [heq, bv_ofNat_toNat_of_lt (by omega)] at ha
      omega
    simp only [nsSymB.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hadr] <;>
      first
        | exact hne 32 (by norm_num) | exact hne 24 (by norm_num) | exact hne 16 (by norm_num)
        | exact hne 8 (by norm_num)
        | simpa [h2x13] using hne 0 (by norm_num)
  set s3 := nsSymB.res.toState t2 with hs3
  have hpc3 : s3.pc = 0x2bd4#64 := by simp only [hs3, Result.toState_pc, nsSymB.res, E.eval] <;> rfl
  have hregs3 : RegsPreserved [.x5, .x6, .x10] t2 s3 := SymState.regsPreserved nsPresB t2 _
  have hq0 : topQ x = q := rfl
  have hm3 : ∀ l < 5, s3.getMem (BitVec.ofNat 64 (out + 8 * l)) =
      BitVec.ofNat 64 (if l < 4 then nodeDigit l x else topSq x) := by
    intro l hl
    interval_cases l
    · simp only [Nat.mul_zero, Nat.add_zero] at r0 ⊢
      rw [r0, if_pos (by norm_num), nodeDigit_zero, hq0]
    · rw [show 8 * 1 = 8 from rfl, r8, if_pos (by norm_num), nodeDigit_one, hq0]
    · rw [show 8 * 2 = 16 from rfl, r16, if_pos (by norm_num), nodeDigit_two, hq0]
    · rw [show 8 * 3 = 24 from rfl, r24, if_pos (by norm_num), nodeDigit_three, hq0]
    · rw [show 8 * 4 = 32 from rfl, r32, if_neg (by norm_num), topSq, hq0]
  -- block C: `ld ra`, `addi sp, 16`, `ret`
  have hx2_3 : s3.getReg .x2 = s.getReg .x2 + 0xfffffffffffffff0#64 := (hregs3 .x2 (by decide)).trans h2x2
  have hoblC : nsSymC.res.obligs s3 := by
    simp only [Result.obligs, nsSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx2_3]
    simpa using hvsp
  have hstC := symRun_sound nsSymC nsCodeC s3 hpc3 hoblC
  have hra3 : s3.getMem (s.getReg .x2 + 0xfffffffffffffff0#64) = s.getReg .x1 := by
    rw [hs3, hmB _ (Or.inr (by rw [hsp16']; omega)), hmem2, h1ra]
  set t := nsSymC.res.toState s3 with ht
  have htmem : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil nsMemNilC s3 _
  have htpc : t.pc = s.getReg .x1 &&& ~~~1#64 := by
    simp [ht, Result.toState_pc, nsSymC.res, E.eval, BinOp.eval, hx2_3, hra3]
  have htx2 : t.getReg .x2 = s.getReg .x2 := by
    have h16 : (0xfffffffffffffff0#64 : Word) + 16#64 = 0#64 := by decide
    simp [ht, nsSymC.res, RegFile.get, E.eval, BinOp.eval, hx2_3, BitVec.add_assoc, h16]
  refine ⟨10 + k2 + 13 + 3, 10 + c2 + 31 + 3, t, by unfold NS_STEPS; omega, by unfold NS_CYCLES; omega,
    Steps.of_eq (((hstA.trans hst2).trans hstB).trans hstC) (by simp [nsSymA.res, nsSymB.res, nsSymC.res] <;> omega)
      (by simp [nsSymA.res, nsSymB.res, nsSymC.res] <;> omega), htpc, htx2, ?_, ?_, ?_, ?_⟩
  · intro l hl
    rw [htmem, hm3 l (by omega), if_pos hl]
  · rw [htmem, show out + 32 = out + 8 * 4 by ring, hm3 4 (by norm_num), if_neg (by norm_num)]
  · intro r hr
    by_cases hr2 : r = .x2
    · subst hr2; exact htx2
    have hpC : RegsPreserved [.x1, .x2] s3 t := SymState.regsPreserved nsPresC s3 _
    have hr1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
    rw [hpC r (List.not_mem_cons_of_ne_of_not_mem hr1 (List.not_mem_cons_of_ne_of_not_mem hr2 List.not_mem_nil)),
      hregs3 r (not_mem_of_sub hr (by decide)), hregs2 r (not_mem_of_sub hr (by decide)),
      hregs1 r (List.not_mem_cons_of_ne_of_not_mem hr1 (List.not_mem_cons_of_ne_of_not_mem hr2
        (not_mem_of_sub hr (by decide))))]
  · intro a ha
    have h1 := ha (out, out + 40) (by simp)
    have h2 := ha ((s.getReg .x2).toNat - 16, (s.getReg .x2).toNat - 8) (by simp)
    rw [htmem, hs3, hmB a h1, hmem2, h1mem a (by intro heq; rw [heq, hsp16'] at h2; omega)]

/-! ### 5. The target tables and `htsel` (sign words `1802..1818`, pc `0x2c28`) -/

/-- `TG[j]` (`0x2e00 + 40 j`) holds the four layer digits of the top half `j`'s root child `merkleNodeOf (tbl 8 j)`
    (written by `tsetup`; `TG[j][4]`, the last quotient, is written but not used by the signer). -/
def TgAt (s : MachineState) (tbl : Nat → Nat → BitVec 256) : Prop :=
  ∀ j < 2, ∀ l < 4, s.getMem (BitVec.ofNat 64 (0x2e00 + 40 * j + 8 * l)) =
    BitVec.ofNat 64 (nodeDigit l (merkleNodeOf (tbl 8 j)))

/-- `TGT[l]` (`0x2e60 + 8 l`) holds the layer target `tg l`. -/
def TgtAt (s : MachineState) (tg : Nat → Nat) : Prop :=
  ∀ l < 4, s.getMem (BitVec.ofNat 64 (0x2e60 + 8 * l)) = BitVec.ofNat 64 (tg l)

theorem TgAt.of_frame {s t : MachineState} {tbl : Nat → Nat → BitVec 256} (h : TgAt s tbl)
    (hm : ∀ a : Word, 0x2e00 ≤ a.toNat → a.toNat < 0x2e50 → t.getMem a = s.getMem a) : TgAt t tbl := by
  intro j hj l hl
  rw [← h j hj l hl]
  apply hm <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega

theorem TgtAt.of_frame {s t : MachineState} {tg : Nat → Nat} (h : TgtAt s tg)
    (hm : ∀ a : Word, 0x2e60 ≤ a.toNat → a.toNat < 0x2e80 → t.getMem a = s.getMem a) : TgtAt t tg := by
  intro l hl
  rw [← h l hl]
  apply hm <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega

theorem sh36 : (36#64 : Word).toNat % 64 = 36 := rfl
theorem sh3 : (3#64 : Word).toNat % 64 = 3 := rfl
theorem sh5 : (5#64 : Word).toNat % 64 = 5 := rfl

theorem layerTgt_eq (tbl : Nat → Nat → BitVec 256) (pos l : Nat) :
    layerTgt tbl pos l = nodeDigit l (merkleNodeOf (tbl 8 ((pos / 2 ^ 36) ^^^ 1))) := by
  have h : pos / 2 ^ htBitOffset 3 / 2 ^ GC_LEVEL = pos / 2 ^ 36 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl
  unfold layerTgt topNodeOf
  rw [h]; rfl

shrincs_block hsSymP := symRun {} (sc 1802 8) 0x2c28#64 10
shrincs_block hsSymM := symRun {noAlias := true} (sc 1810 8) 0x2c48#64 10
shrincs_block hsSymR := symRun {} (sc 1818 1) 0x2c68#64 2

theorem hsCodeP : CodeAt signImage 0x2c28#64 (sc 1802 8) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem hsCodeM : CodeAt signImage 0x2c48#64 (sc 1810 8) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem hsCodeR : CodeAt signImage 0x2c68#64 (sc 1818 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem hsPresP : regFilePreserved [.x3, .x5, .x6] hsSymP.res.st.regs = true := rfl
theorem hsPresM : regFilePreserved [.x7] hsSymM.res.st.regs = true := rfl
theorem hsPresR : regFilePreserved [] hsSymR.res.st.regs = true := rfl
theorem hsMemNilP : hsSymP.res.st.mem = [] := rfl
theorem hsMemNilR : hsSymR.res.st.mem = [] := rfl

/-- **`htsel`** (the HT entry, sign word `227` `jal htsel`): `gp = 0` and, with `tp = pos < 2^37` and the digit table
    `TgAt s tbl`, `TGT[l] = layerTgt tbl pos l` for `l < 4` (the digits of the root child opposite to the target
    leaf, `topNodeOf tbl pos`). `17` steps, `17` cycles; writes only `TGT`. -/
theorem htsel_spec (tbl : Nat → Nat → BitVec 256) (pos : Nat) (hpos : pos < 2 ^ 37) (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_htsel) (htp : s.getReg .x4 = BitVec.ofNat 64 pos) (htg : TgAt s tbl) :
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x3 = 0#64 ∧
      TgtAt t (layerTgt tbl pos) ∧ RegsPreserved [.x3, .x5, .x6, .x7] s t ∧
      MemEqOutside [(0x2e60, 0x2e80)] s t := by
  set j := (pos / 2 ^ 36) ^^^ 1 with hjdef
  have hj : j < 2 := by
    have : pos / 2 ^ 36 = 0 ∨ pos / 2 ^ 36 = 1 := by omega
    rw [hjdef]; rcases this with h | h <;> rw [h] <;> decide
  -- prefix: `gp = 0`, `t0 = 0x3000 + 40 j`, `t1 = 0x3000`
  have hstP := symRun_sound hsSymP hsCodeP s hpc trivial
  set s1 := hsSymP.res.toState s with hs1
  have hpc1 : s1.pc = 0x2c48#64 := by simp only [hs1, Result.toState_pc, hsSymP.res, E.eval] <;> rfl
  have h1x3 : s1.getReg .x3 = 0#64 := by simp [hs1, hsSymP.res, RegFile.get, E.eval]
  have e1 : BitVec.ofNat 64 pos >>> 36 = BitVec.ofNat 64 (pos / 2 ^ 36) := bv_ofNat_shr (by omega)
  have e2 : BitVec.ofNat 64 (pos / 2 ^ 36) ^^^ 1#64 = BitVec.ofNat 64 j := bv_ofNat_xor_one' _
  have h1x5raw : s1.getReg .x5 = (((s.getReg .x4 >>> 36) ^^^ 1#64) <<< 3) +
      (((s.getReg .x4 >>> 36) ^^^ 1#64) <<< 5) + 12288#64 := by
    simp only [hs1, Result.toState_getReg, hsSymP.res, RegFile.get, E.eval, BinOp.eval, sh36, sh3, sh5]
  have h1x5 : s1.getReg .x5 = BitVec.ofNat 64 (0x3000 + 40 * j) := by
    rw [h1x5raw, htp, e1, e2, bv_ofNat_shl, bv_ofNat_shl, bv_ofNat_add, bv_ofNat_add]
    congr 1; omega
  have h1x6 : s1.getReg .x6 = BitVec.ofNat 64 0x3000 := by
    simp [hs1, hsSymP.res, RegFile.get, E.eval, BinOp.eval]
  have h1mem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemNilP s _
  have hregs1 : RegsPreserved [.x3, .x5, .x6] s s1 := SymState.regsPreserved hsPresP s _
  -- the four copies `TGT[l] ← TG[j][l]`
  have hld : ∀ (c : Word) (k : Nat), k < 4 → c = BitVec.ofNat 64 (2 ^ 64 - 512 + 8 * k) →
      BitVec.ofNat 64 (0x3000 + 40 * j) + c = BitVec.ofNat 64 (0x2e00 + 40 * j + 8 * k) := by
    intro c k hk hc; subst hc
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hst : ∀ (c : Word) (k : Nat), k < 4 → c = BitVec.ofNat 64 (2 ^ 64 - 416 + 8 * k) →
      BitVec.ofNat 64 0x3000 + c = BitVec.ofNat 64 (0x2e60 + 8 * k) := by
    intro c k hk hc; subst hc
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hvalid : ∀ n, n < 0x3000 → n % 8 = 0 → accessValid (BitVec.ofNat 64 n) 8 = true := fun n hn h8 =>
    accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hoblM : hsSymM.res.obligs s1 := by
    simp only [Result.obligs, hsSymM.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h1x5, h1x6]
    rw [hld 18446744073709551104#64 0 (by norm_num) (by decide),
      hld 18446744073709551112#64 1 (by norm_num) (by decide),
      hld 18446744073709551120#64 2 (by norm_num) (by decide),
      hld 18446744073709551128#64 3 (by norm_num) (by decide),
      hst 18446744073709551200#64 0 (by norm_num) (by decide),
      hst 18446744073709551208#64 1 (by norm_num) (by decide),
      hst 18446744073709551216#64 2 (by norm_num) (by decide),
      hst 18446744073709551224#64 3 (by norm_num) (by decide)]
    and_intros <;>
      first
        | exact hvalid _ (by omega) (by omega)
        | (intro h; have := congrArg BitVec.toNat h
           rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)
  have hstM := symRun_sound hsSymM hsCodeM s1 hpc1 hoblM
  set s2 := hsSymM.res.toState s1 with hs2
  have hpc2 : s2.pc = 0x2c68#64 := by simp only [hs2, Result.toState_pc, hsSymM.res, E.eval] <;> rfl
  have hregs2 : RegsPreserved [.x7] s1 s2 := SymState.regsPreserved hsPresM s1 _
  have r0 := Result.toState_getMem_of_read hsSymM.res s1 (cfg := {})
    (k := ⟨some (.reg .x6), 18446744073709551200#64⟩) rfl trivial
  have r1 := Result.toState_getMem_of_read hsSymM.res s1 (cfg := {})
    (k := ⟨some (.reg .x6), 18446744073709551208#64⟩) rfl trivial
  have r2 := Result.toState_getMem_of_read hsSymM.res s1 (cfg := {})
    (k := ⟨some (.reg .x6), 18446744073709551216#64⟩) rfl trivial
  have r3 := Result.toState_getMem_of_read hsSymM.res s1 (cfg := {})
    (k := ⟨some (.reg .x6), 18446744073709551224#64⟩) rfl trivial
  simp only [Addr.eval, E.eval, BinOp.eval, h1x5, h1x6] at r0 r1 r2 r3
  rw [hst 18446744073709551200#64 0 (by norm_num) (by decide),
    hld 18446744073709551104#64 0 (by norm_num) (by decide), h1mem] at r0
  rw [hst 18446744073709551208#64 1 (by norm_num) (by decide),
    hld 18446744073709551112#64 1 (by norm_num) (by decide), h1mem] at r1
  rw [hst 18446744073709551216#64 2 (by norm_num) (by decide),
    hld 18446744073709551120#64 2 (by norm_num) (by decide), h1mem] at r2
  rw [hst 18446744073709551224#64 3 (by norm_num) (by decide),
    hld 18446744073709551128#64 3 (by norm_num) (by decide), h1mem] at r3
  have hmM : ∀ a : Word, (a.toNat < 0x2e60 ∨ 0x2e80 ≤ a.toNat) → s2.getMem a = s1.getMem a := by
    intro a ha
    apply Result.toState_getMem_frame
    intro p hp
    have hne : ∀ k, k < 4 → a ≠ BitVec.ofNat 64 (0x2e60 + 8 * k) := by
      intro k hk heq; rw [heq, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    simp only [hsSymM.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h1x6] <;>
      first
        | (rw [hst 18446744073709551224#64 3 (by norm_num) (by decide)]; exact hne 3 (by norm_num))
        | (rw [hst 18446744073709551216#64 2 (by norm_num) (by decide)]; exact hne 2 (by norm_num))
        | (rw [hst 18446744073709551208#64 1 (by norm_num) (by decide)]; exact hne 1 (by norm_num))
        | (rw [hst 18446744073709551200#64 0 (by norm_num) (by decide)]; exact hne 0 (by norm_num))
  -- `ret`
  have hstR := symRun_sound hsSymR hsCodeR s2 hpc2 trivial
  set t := hsSymR.res.toState s2 with ht
  have htmem : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil hsMemNilR s2 _
  have hregsR : RegsPreserved [] s2 t := SymState.regsPreserved hsPresR s2 _
  have hr12 : RegsPreserved [.x3, .x5, .x6, .x7] s t :=
    ((hregs1.trans hregs2 (by decide) (by decide)).trans hregsR (fun _ h => h) (by simp))
  refine ⟨t, Steps.of_eq ((hstP.trans hstM).trans hstR) (by simp [hsSymP.res, hsSymM.res, hsSymR.res])
    (by simp [hsSymP.res, hsSymM.res, hsSymR.res]), ?_, ?_, ?_, hr12, ?_⟩
  · have hx1 : s2.getReg .x1 = s.getReg .x1 := (hregs2 .x1 (by decide)).trans (hregs1 .x1 (by decide))
    simp [ht, Result.toState_pc, hsSymR.res, E.eval, BinOp.eval, hx1]
  · rw [hregsR .x3 (by simp), hregs2 .x3 (by decide), h1x3]
  · intro l hl
    rw [htmem, layerTgt_eq, ← hjdef]
    interval_cases l
    · rw [r0]; exact htg j hj 0 (by norm_num)
    · rw [r1]; exact htg j hj 1 (by norm_num)
    · rw [r2]; exact htg j hj 2 (by norm_num)
    · rw [r3]; exact htg j hj 3 (by norm_num)
  · intro a ha
    rw [htmem, hmM a (ha (0x2e60, 0x2e80) (by simp)), h1mem]

/-! ### 6. `tsetup` (sign word `30` `jal tsetup`; `tsetup` at words `1784..1801`, pc `0x2be0`) -/

shrincs_block tsSymJ := symRun {} (sc 30 1) 0x1078#64 2
shrincs_block tsSym0 := symRun {} (sc 1784 2) 0x2be0#64 3
shrincs_block tsSym1 := symRun {} (sc 1787 6) 0x2bec#64 8
shrincs_block tsSym2 := symRun {} (sc 1793 6) 0x2c04#64 8
shrincs_block tsSym3 := symRun {} (sc 1799 3) 0x2c1c#64 5

theorem tsCodeJ : CodeAt signImage 0x1078#64 (sc 30 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tsCode0 : CodeAt signImage 0x2be0#64 (sc 1784 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tsCode1 : CodeAt signImage 0x2bec#64 (sc 1787 6) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tsCode2 : CodeAt signImage 0x2c04#64 (sc 1793 6) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tsCode3 : CodeAt signImage 0x2c1c#64 (sc 1799 3) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem tsPresJ : regFilePreserved [.x1] tsSymJ.res.st.regs = true := rfl
theorem tsPres0 : regFilePreserved [.x2] tsSym0.res.st.regs = true := rfl
theorem tsPres1 : regFilePreserved [.x1, .x5, .x12, .x14, .x15] tsSym1.res.st.regs = true := rfl
theorem tsPres2 : regFilePreserved [.x1, .x5, .x12, .x14, .x15] tsSym2.res.st.regs = true := rfl
theorem tsPres3 : regFilePreserved [.x1, .x2] tsSym3.res.st.regs = true := rfl
theorem tsMemNilJ : tsSymJ.res.st.mem = [] := rfl
theorem tsMemNil1 : tsSym1.res.st.mem = [] := rfl
theorem tsMemNil2 : tsSym2.res.st.mem = [] := rfl
theorem tsMemNil3 : tsSym3.res.st.mem = [] := rfl

/-- A `SimRun` continuation with a data-dependent number of steps (the leader's `SignHMsg.SimRun.then_steps_var`,
    restated here so this file does not import the trial loop). -/
theorem SimRun.then_steps_var' {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : SimRun image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧ Steps image t k cyc u ∧ Q u a (c.add ⟨k, cyc, 0, 0⟩)) :
    SimRun image s ideal (m + M) Q := by
  intro fuel hfuel β cont R hcont
  apply hr fuel (by omega) cont R
  intro t a c₁ hp₁ hst₁
  obtain ⟨k, cyc, u, hk, hst, hq⟩ := hs t a c₁ hp₁ hst₁
  have hfk : (fuel - c₁.steps) - k + k = fuel - c₁.steps := by omega
  rw [← hfk, hst.execute ((fuel - c₁.steps) - k)]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  have hc := hcont u a (c₁.add ⟨k, cyc, 0, 0⟩) hq (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e b tailBlks tailCalls h
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using h

/-- `SimRun.bind` with an outcome-dependent step budget: the second stage gets what the first stage left of `M`. -/
theorem SimRun.bind_var {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β} {m₁ M : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁) (hm : m₁ ≤ M)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      c₁.steps ≤ M ∧ SimRun image t (ideal₂ a) (M - c₁.steps) (P₂ t a c₁)) :
    SimRun image s (ideal₁ >>= ideal₂) M
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧ P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ M - c₁.steps ∧
        c = c₁.add c₂) := by
  intro fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h₁ fuel (by omega) (fun a => ideal₂ a >>= cont) R
  intro t a c₁ hp₁ hst₁
  obtain ⟨hle, h2⟩ := h₂ t a c₁ hp₁ hst₁
  apply h2 (fuel - c₁.steps) (by omega) cont
    (fun e b tailBlks tailCalls =>
      R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
  intro u b c₂ hp₂ hst₂
  have hc := hcont u b (c₁.add c₂) ⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
    (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e g tailBlks tailCalls hr
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hr

theorem merkleNodeOf_lt (a : BitVec 256) : (merkleNodeOf a).toNat < 2 ^ 128 :=
  lt_of_lt_of_le (inMerkle_merkleNodeOf a) (by unfold MERKLE_RADIX; norm_num)

/-- The two halves' digit stores of `tsetup`: `node_split` of `TBL(8, j)` into `TG[j]` (`j = 0, 1`), then the epilogue. -/
def TS_TAIL_STEPS : Nat := 15 + 2 * NS_STEPS
def TS_TAIL_CYCLES : Nat := 15 + 2 * NS_CYCLES

theorem tsetupTail (hdm : DivmodSpec) (tbl : Nat → Nat → BitVec 256) (t : MachineState)
    (hpc : t.pc = 0x2bec#64) (hsp : t.getReg .x2 = GcTable.TT_SP) (hra : t.getMem GcTable.TT_SP = 0x107c#64)
    (htbl : GcTable.TblAt t tbl) :
    ∃ k c u, k ≤ TS_TAIL_STEPS ∧ c ≤ TS_TAIL_CYCLES ∧ Steps signImage t k c u ∧ u.pc = 0x107c#64 ∧
      u.getReg .x2 = SEL_BASE ∧ GcTable.TblAt u tbl ∧ TgAt u tbl ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] t u ∧
      MemEqOutside [(0x2e00, 0x2e50), (GcTable.TT_LO - 16, GcTable.TT_LO - 8)] t u := by
  have hspN : (t.getReg .x2).toNat = GcTable.TT_LO := by rw [hsp]; rfl
  have hTL : GcTable.TT_LO = 16772592 := rfl
  have hTS : GcTable.TT_SP.toNat = 16772592 := rfl
  obtain ⟨n00, n01, _⟩ := htbl 8 0 (by norm_num) (by norm_num)
  obtain ⟨n10, n11, _⟩ := htbl 8 1 (by norm_num) (by norm_num)
  rw [show GcTable.tblW 8 0 0 = 131136#64 by decide] at n00
  rw [show GcTable.tblW 8 0 8 = 131144#64 by decide] at n01
  rw [show GcTable.tblW 8 1 0 = 131168#64 by decide] at n10
  rw [show GcTable.tblW 8 1 8 = 131176#64 by decide] at n11
  -- block 1: `a4, a5 = TBL(8, 0)`, `a2 = TG[0]`, `jal node_split`
  have hst1 := symRun_sound tsSym1 tsCode1 t hpc trivial
  set s1 := tsSym1.res.toState t with hs1
  have hpc1 : s1.pc = AutoLayout.SG_PC_node_split := by
    simp only [hs1, Result.toState_pc, tsSym1.res, E.eval] <;> rfl
  have hr1 : RegsPreserved [.x1, .x5, .x12, .x14, .x15] t s1 := SymState.regsPreserved tsPres1 t _
  have hm1 : ∀ a, s1.getMem a = t.getMem a := SymState.memEq_of_nil tsMemNil1 t _
  have h1x1 : s1.getReg .x1 = 0x2c04#64 := by simp [hs1, tsSym1.res, RegFile.get, E.eval]
  have h1x12 : s1.getReg .x12 = BitVec.ofNat 64 0x2e00 := by simp [hs1, tsSym1.res, RegFile.get, E.eval]
  have h1x14 : s1.getReg .x14 = nodeLo0 (merkleNodeOf (tbl 8 0)) := by
    rw [← n00]; simp [hs1, tsSym1.res, RegFile.get, E.eval]
  have h1x15 : s1.getReg .x15 = nodeLo1 (merkleNodeOf (tbl 8 0)) := by
    rw [← n01]; simp [hs1, tsSym1.res, RegFile.get, E.eval]
  have h1x2 : s1.getReg .x2 = GcTable.TT_SP := (hr1 .x2 (by decide)).trans hsp
  have hsp1 : 16 ≤ (s1.getReg .x2).toNat ∧ (s1.getReg .x2).toNat ≤ 2 ^ 24 ∧ (s1.getReg .x2).toNat % 8 = 0 := by
    rw [h1x2]; decide
  obtain ⟨k2, c2, s2, hk2, hc2, hst2, hpc2, h2x2, h2d, _, hr2, hm2⟩ :=
    nodeSplit_spec hdm (merkleNodeOf (tbl 8 0)) (merkleNodeOf_lt _) 0x2e00 (by norm_num) s1 hpc1 hsp1
      (by rw [h1x2]; decide) h1x14 h1x15 h1x12
  rw [h1x1] at hpc2
  replace hpc2 : s2.pc = 0x2c04#64 := by rw [hpc2]; decide
  rw [h1x2] at hm2
  -- block 2: `a4, a5 = TBL(8, 1)`, `a2 = TG[1]`, `jal node_split`
  have hst3 := symRun_sound tsSym2 tsCode2 s2 hpc2 trivial
  set s3 := tsSym2.res.toState s2 with hs3
  have hpc3 : s3.pc = AutoLayout.SG_PC_node_split := by
    simp only [hs3, Result.toState_pc, tsSym2.res, E.eval] <;> rfl
  have hr3 : RegsPreserved [.x1, .x5, .x12, .x14, .x15] s2 s3 := SymState.regsPreserved tsPres2 s2 _
  have hm3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil tsMemNil2 s2 _
  have hfr12 : ∀ a : Word, 0x20000 ≤ a.toNat → a.toNat < 0x28000 → s2.getMem a = t.getMem a := by
    intro a h1 h2
    rw [hm2 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (dsimp only; omega)), hm1]
  have h3x1 : s3.getReg .x1 = 0x2c1c#64 := by simp [hs3, tsSym2.res, RegFile.get, E.eval]
  have h3x12 : s3.getReg .x12 = BitVec.ofNat 64 0x2e28 := by simp [hs3, tsSym2.res, RegFile.get, E.eval]
  have h3x14 : s3.getReg .x14 = nodeLo0 (merkleNodeOf (tbl 8 1)) := by
    rw [← n10, ← hfr12 _ (by decide) (by decide)]; simp [hs3, tsSym2.res, RegFile.get, E.eval]
  have h3x15 : s3.getReg .x15 = nodeLo1 (merkleNodeOf (tbl 8 1)) := by
    rw [← n11, ← hfr12 _ (by decide) (by decide)]; simp [hs3, tsSym2.res, RegFile.get, E.eval]
  have h3x2 : s3.getReg .x2 = GcTable.TT_SP := (hr3 .x2 (by decide)).trans (h2x2.trans h1x2)
  have hsp3 : 16 ≤ (s3.getReg .x2).toNat ∧ (s3.getReg .x2).toNat ≤ 2 ^ 24 ∧ (s3.getReg .x2).toNat % 8 = 0 := by
    rw [h3x2]; decide
  obtain ⟨k4, c4, s4, hk4, hc4, hst4, hpc4, h4x2, h4d, _, hr4, hm4⟩ :=
    nodeSplit_spec hdm (merkleNodeOf (tbl 8 1)) (merkleNodeOf_lt _) 0x2e28 (by norm_num) s3 hpc3 hsp3
      (by rw [h3x2]; decide) h3x14 h3x15 h3x12
  rw [h3x1] at hpc4
  replace hpc4 : s4.pc = 0x2c1c#64 := by rw [hpc4]; decide
  rw [h3x2] at hm4
  -- block 3: `ld ra`, `addi sp, 16`, `ret`
  have h4x2' : s4.getReg .x2 = GcTable.TT_SP := h4x2.trans h3x2
  have hob3 : tsSym3.res.obligs s4 := by
    simp only [Result.obligs, tsSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h4x2']
    simpa using accessValid_of_nat GcTable.TT_SP 8 (by decide) (by decide)
  have hst5 := symRun_sound tsSym3 tsCode3 s4 hpc4 hob3
  set u := tsSym3.res.toState s4 with hu
  have hmu : ∀ a, u.getMem a = s4.getMem a := SymState.memEq_of_nil tsMemNil3 s4 _
  have hfar : ∀ a : Word, (a.toNat < 0x2e00 ∨ 0x2e50 ≤ a.toNat) →
      (a.toNat < GcTable.TT_LO - 16 ∨ GcTable.TT_LO - 8 ≤ a.toNat) → s4.getMem a = t.getMem a := by
    intro a h1 h2
    rw [hm4 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (dsimp only; omega)), hm3,
      hm2 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (dsimp only; omega)), hm1]
  have hra4 : s4.getMem GcTable.TT_SP = 0x107c#64 := by
    rw [hfar _ (by right; decide) (by right; decide), hra]
  refine ⟨6 + k2 + 6 + k4 + 3, 6 + c2 + 6 + c4 + 3, u, by unfold TS_TAIL_STEPS; omega,
    by unfold TS_TAIL_CYCLES; omega,
    Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5)
      (by simp [tsSym1.res, tsSym2.res, tsSym3.res] <;> omega)
      (by simp [tsSym1.res, tsSym2.res, tsSym3.res] <;> omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hu, Result.toState_pc, tsSym3.res, E.eval, BinOp.eval, h4x2', hra4] <;> decide
  · simp [hu, tsSym3.res, RegFile.get, E.eval, BinOp.eval, h4x2'] <;> decide
  · refine GcTable.TblAt.of_frame htbl fun a h1 h2 => ?_
    rw [hmu, hfar a (by right; omega) (by left; omega)]
  · intro j hj l hl
    rw [hmu]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [hm4 _ (by
        intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]
        rcases hr with rfl | rfl <;> (dsimp only; omega)), hm3,
        show 0x2e00 + 40 * 0 + 8 * l = 0x2e00 + 8 * l by ring]
      exact h2d l hl
    · rw [show 0x2e00 + 40 * 1 + 8 * l = 0x2e28 + 8 * l by ring]
      exact h4d l hl
  · intro r hr
    have hu' : RegsPreserved [.x1, .x2] s4 u := SymState.regsPreserved tsPres3 s4 _
    rw [hu' r (not_mem_of_sub hr (by decide)), hr4 r (not_mem_of_sub hr (by decide)),
      hr3 r (not_mem_of_sub hr (by decide)), hr2 r (not_mem_of_sub hr (by decide)),
      hr1 r (not_mem_of_sub hr (by decide))]
  · intro a ha
    rw [hmu, hfar a (ha (0x2e00, 0x2e50) (by simp)) (ha (GcTable.TT_LO - 16, GcTable.TT_LO - 8) (by simp))]

/-- What `tsetup` may write: `ttab`'s footprint, `TG`, `tsetup`'s and `node_split`'s stack frames. -/
def tsetupMem : List (Nat × Nat) := GcTable.ttabMem ++ [(0x2e00, 0x2e50), (GcTable.TT_LO - 16, SEL_LO)]

def TSETUP_STEPS (TS : Nat) : Nat := 3 + (TS + TS_TAIL_STEPS)
def TSETUP_CYCLES (TC : Nat) : Nat := 3 + (TC + TS_TAIL_CYCLES)

/-- **`tsetup`** (sign word `30`, `jal tsetup`, `pc = 0x1078`): lockstep-simulates `topTableM skSeed` through `ttab`
    (hypothesis `TableBuildHyp`, discharged by `GcTableProof.tableBuild_spec`), then writes the four layer digits of
    both top halves' root children into `TG` (`TgAt`), and returns to word `31` (`0x107c`) with `sp`, `s0`, `s1`
    unchanged and `s5 = 0`. -/
theorem tsetup_spec (hdm : DivmodSpec) (skSeed : BitVec 128) (TS TC : Nat)
    (hTab : GcTable.TableBuildHyp skSeed TS TC) (s : MachineState) (hpc : s.pc = 0x1078#64)
    (hsp : s.getReg .x2 = SEL_BASE) (hsk : BgsOwnerBase.SkSeedAt s skSeed) (hhp : GcTable.TtParamsAt s) :
    SimRun signImage s (topTableM skSeed) (TSETUP_STEPS TS)
      (fun t tbl c => t.pc = 0x107c#64 ∧ GcTable.TblAt t tbl ∧ TgAt t tbl ∧
        t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
        t.getReg .x21 = 0#64 ∧ MemEqOutside tsetupMem s t ∧ c.steps ≤ TSETUP_STEPS TS ∧
        c.cycles ≤ TSETUP_CYCLES TC) := by
  -- `jal tsetup`, then `addi sp, -16`, `sd ra, 0(sp)`
  have hstJ := symRun_sound tsSymJ tsCodeJ s hpc trivial
  set s0 := tsSymJ.res.toState s with hs0
  have hpc0 : s0.pc = 0x2be0#64 := by simp only [hs0, Result.toState_pc, tsSymJ.res, E.eval] <;> rfl
  have hrJ : RegsPreserved [.x1] s s0 := SymState.regsPreserved tsPresJ s _
  have hmJ : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil tsMemNilJ s _
  have h0x1 : s0.getReg .x1 = 0x107c#64 := by simp [hs0, tsSymJ.res, RegFile.get, E.eval]
  have h0x2 : s0.getReg .x2 = SEL_BASE := (hrJ .x2 (by decide)).trans hsp
  have hob0 : tsSym0.res.obligs s0 := by
    simp only [Result.obligs, tsSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h0x2]
    exact accessValid_of_nat _ 8 (by decide) (by decide)
  have hst0 := symRun_sound tsSym0 tsCode0 s0 hpc0 hob0
  have hra := Result.toState_getMem_of_read tsSym0.res s0 (cfg := {})
    (k := ⟨some (.reg .x2), 0xfffffffffffffff0#64⟩) rfl trivial
  simp only [Addr.eval, E.eval, h0x2, h0x1] at hra
  rw [show SEL_BASE + 0xfffffffffffffff0#64 = GcTable.TT_SP by decide] at hra
  set s1 := tsSym0.res.toState s0 with hs1
  have hpc1 : s1.pc = 0x2be8#64 := by simp only [hs1, Result.toState_pc, tsSym0.res, E.eval] <;> rfl
  have hr0 : RegsPreserved [.x2] s0 s1 := SymState.regsPreserved tsPres0 s0 _
  have h1x2 : s1.getReg .x2 = GcTable.TT_SP := by
    simp [hs1, tsSym0.res, RegFile.get, E.eval, BinOp.eval, h0x2] <;> decide
  have hm01 : ∀ a, a ≠ GcTable.TT_SP → s1.getMem a = s.getMem a := by
    intro a ha
    rw [hs1, Result.toState_getMem_frame _ _ _ (by
      intro p hp
      simp only [tsSym0.res, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp only [Addr.eval, E.eval, h0x2]
      rw [show SEL_BASE + 0xfffffffffffffff0#64 = GcTable.TT_SP by decide]; exact ha), hmJ]
  have hsk1 : BgsOwnerBase.SkSeedAt s1 skSeed :=
    ⟨(hm01 _ (by decide)).trans hsk.1, (hm01 _ (by decide)).trans hsk.2⟩
  have hhp1 : GcTable.TtParamsAt s1 :=
    ⟨(hm01 _ (by decide)).trans hhp.1, (hm01 _ (by decide)).trans hhp.2.1, (hm01 _ (by decide)).trans hhp.2.2⟩
  have hsj : Steps signImage s 3 3 s1 :=
    Steps.of_eq (hstJ.trans hst0) (by simp [tsSymJ.res, tsSym0.res]) (by simp [tsSymJ.res, tsSym0.res])
  refine (SimRun.steps_then hsj (SimRun.then_steps_var' (M := TS_TAIL_STEPS)
    (Q := fun u tbl c => u.pc = 0x107c#64 ∧ GcTable.TblAt u tbl ∧ TgAt u tbl ∧
        u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x8 = s.getReg .x8 ∧ u.getReg .x9 = s.getReg .x9 ∧
        u.getReg .x21 = 0#64 ∧ MemEqOutside tsetupMem s u ∧ c.steps ≤ TS + TS_TAIL_STEPS ∧
        c.cycles ≤ TC + TS_TAIL_CYCLES)
    (hTab s1 hpc1 h1x2 hsk1 hhp1) ?_)).conseq le_rfl ?_
  · rintro t tbl c ⟨hpcT, htblT, hx2T, hx8T, hx9T, hx21T, hmT, hcs, hcc⟩ _
    have hraT : t.getMem GcTable.TT_SP = 0x107c#64 := by
      rw [hmT _ (by
        intro r hr
        simp only [GcTable.ttabMem, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))]
      exact hra
    obtain ⟨k, cyc, u, hk, hcy, hstU, hpcU, hx2U, htblU, htgU, hrU, hmU⟩ :=
      tsetupTail hdm tbl t hpcT (hx2T.trans h1x2) hraT htblT
    refine ⟨k, cyc, u, hk, hstU, hpcU, htblU, htgU, by rw [hx2U, hsp], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrU .x8 (by decide), hx8T, hr0 .x8 (by decide), hrJ .x8 (by decide)]
    · rw [hrU .x9 (by decide), hx9T, hr0 .x9 (by decide), hrJ .x9 (by decide)]
    · rw [hrU .x21 (by decide), hx21T]
    · intro a ha
      have hT : ∀ r ∈ GcTable.ttabMem, a.toNat < r.1 ∨ r.2 ≤ a.toNat := fun r hr => ha r (by simp [tsetupMem, hr])
      have hTG := ha (0x2e00, 0x2e50) (by simp [tsetupMem])
      have hFr := ha (GcTable.TT_LO - 16, SEL_LO) (by simp [tsetupMem])
      have hTL : GcTable.TT_LO = 16772592 := rfl
      rw [hmU a (by
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact hTG
          · dsimp only at hFr ⊢; unfold SEL_LO at hFr; omega),
        hmT a hT, hm01 a (by intro h; rw [h] at hFr; exact absurd hFr (by decide))]
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add]; omega
  · rintro t tbl c ⟨c', ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, _, rfl⟩ _
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simp only [ExecCost.add]; unfold TSETUP_STEPS; omega,
      by simp only [ExecCost.add]; unfold TSETUP_CYCLES; omega⟩

/-! ### 7. The decoder group's other routines (hypotheses) and `sdec` -/

/-- `HT_PARAMS` and `[0x40000, 0x60000)`: where the decoder group's read-only state lives. -/
def InGrp (a : Nat) : Prop := (0x2c00 ≤ a ∧ a < 0x2e00) ∨ (0x40000 ≤ a ∧ a < 0x60000)

/-- Registers `check_hwots_carry` may change (M1's `checkHwotsCarryClob`). -/
def chkClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Registers `wots_unrank` may change (M1's `wotsUnrankClob`). -/
def unrClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Cycle (and step) bound of `wots_unrank` (M1's `wotsUnrankMaxCycles l ≤ 4,985`). -/
def UNRANK_MAX : Nat := 4985

/-- The contract of `check_hwots_carry` at its sign address (M1's `checkHwotsCarry_spec`), over the group state
    `Tab`: `a0 = 1` iff `hwX ans < hwCap l`, then `a1, a3` = the rank `hwX ans % N_HTX l` (low, high word) and
    `a2` = the digit `(hwX ans / N_HTX l) % htDigitRadix l`; no writes. -/
def CheckSpec (Tab : MachineState → Prop) : Prop :=
  ∀ (l : Nat), l < 4 → ∀ (ans : BitVec 256) (s : MachineState), s.pc = AutoLayout.SG_PC_check_hwots_carry →
    s.getReg .x10 = BitVec.ofNat 64 l → Tab s →
    s.getMem ADDR_HOUT = ans.extractLsb' 0 64 → s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 →
    s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 →
    ∃ k c t, k ≤ (if hwX ans < hwCap l then 44 else 33) ∧ c ≤ (if hwX ans < hwCap l then 62 else 48) ∧
      Steps signImage s k c t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if hwX ans < hwCap l then 1#64 else 0#64) ∧
      (hwX ans < hwCap l →
        t.getReg .x11 = BitVec.ofNat 64 (hwX ans % N_HTX l % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 (hwX ans / N_HTX l % htDigitRadix l) ∧
        t.getReg .x13 = BitVec.ofNat 64 (hwX ans % N_HTX l / 2 ^ 64)) ∧
      RegsPreserved chkClob s t ∧ (∀ a, t.getMem a = s.getMem a)

/-- The contract of `wots_unrank` at its sign address (M1's `wotsUnrank_spec_sign`), over the group state `Tab`. -/
def UnrankSpec (Tab : MachineState → Prop) : Prop :=
  ∀ (l rank : Nat), l < 4 → rank < N_HTX l → ∀ s : MachineState, s.pc = AutoLayout.SG_PC_wots_unrank → Tab s →
    0x1f0040 ≤ (s.getReg .x2).toNat → (s.getReg .x2).toNat ≤ SEL_LO → (s.getReg .x2).toNat % 8 = 0 →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) →
    s.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) →
    ∃ k c t, k ≤ UNRANK_MAX ∧ c ≤ UNRANK_MAX ∧ Steps signImage s k c t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (step1Idx l (Carry1.unrankWots l rank)) ∧ RegsPreserved unrClob s t ∧
      MemEqOutside [(0x1300, 0x1318), ((s.getReg .x2).toNat - 96, (s.getReg .x2).toNat)] s t ∧
      (∀ i (hi : i < htL l), t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) =
        BitVec.ofNat 8 (Carry1.unrankWots l rank ⟨i, by have := htL_le_24 l; omega⟩).val)

/-- **The decoder group, as the signer's proofs consume it** (worker M1's `UnrankWots.lean`): its read-only state
    `Tab` (instance: `HtRankParamsAt s ∧ WotsDpTableAt 0 s ∧ WotsDpTableAt 1 s`), which only depends on memory in
    `InGrp`, and the contracts of `divmod128_64`, `check_hwots_carry`, `wots_unrank`. -/
structure GrpSpecs where
  Tab : MachineState → Prop
  frame : ∀ {s t : MachineState}, Tab s → (∀ a : Word, InGrp a.toNat → t.getMem a = s.getMem a) → Tab t
  divmod : DivmodSpec
  check : CheckSpec Tab
  unrank : UnrankSpec Tab

def sdecClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def SDEC_MISS_STEPS : Nat := 57
def SDEC_MISS_CYCLES : Nat := 75
def SDEC_HIT_STEPS : Nat := 62 + UNRANK_MAX
def SDEC_HIT_CYCLES : Nat := 80 + UNRANK_MAX

shrincs_block sdSym0 := symRun {} (sc 1819 3) 0x2c6c#64 4
shrincs_block sdSym1 := symRun {} (sc 1822 1) 0x2c78#64 2
shrincs_block sdSym2 := symRun {} (sc 1823 6) 0x2c7c#64 8
shrincs_block sdSym3 := symRun {} (sc 1829 3) 0x2c94#64 4
shrincs_block sdSym4 := symRun {} (sc 1832 2) 0x2ca0#64 4
shrincs_block sdSymR := symRun {} (sc 1834 3) 0x2ca8#64 4

theorem sdCode0 : CodeAt signImage 0x2c6c#64 (sc 1819 3) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem sdCode1 : CodeAt signImage 0x2c78#64 (sc 1822 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem sdCode2 : CodeAt signImage 0x2c7c#64 (sc 1823 6) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem sdCode3 : CodeAt signImage 0x2c94#64 (sc 1829 3) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem sdCode4 : CodeAt signImage 0x2ca0#64 (sc 1832 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem sdCodeR : CodeAt signImage 0x2ca8#64 (sc 1834 3) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem sdPres0 : regFilePreserved [.x1, .x2] sdSym0.res.st.regs = true := rfl
theorem sdPres1 : regFilePreserved [] sdSym1.res.st.regs = true := rfl
theorem sdPres2 : regFilePreserved [.x5, .x6, .x10] sdSym2.res.st.regs = true := rfl
theorem sdPres3 : regFilePreserved [.x1, .x10, .x12] sdSym3.res.st.regs = true := rfl
theorem sdPres4 : regFilePreserved [.x10, .x11] sdSym4.res.st.regs = true := rfl
theorem sdPresR : regFilePreserved [.x1, .x2] sdSymR.res.st.regs = true := rfl
theorem sdMemNil1 : sdSym1.res.st.mem = [] := rfl
theorem sdMemNil2 : sdSym2.res.st.mem = [] := rfl
theorem sdMemNil3 : sdSym3.res.st.mem = [] := rfl
theorem sdMemNil4 : sdSym4.res.st.mem = [] := rfl
theorem sdMemNilR : sdSymR.res.st.mem = [] := rfl

/-- `sdec_ret` (`ld ra, 0(sp)`, `addi sp, 16`, `ret`) from `sp = TT_SP`. -/
theorem sdRet (u : MachineState) (hpc : u.pc = 0x2ca8#64) (hsp : u.getReg .x2 = GcTable.TT_SP) :
    Steps signImage u 3 3 (sdSymR.res.toState u) ∧
      (sdSymR.res.toState u).pc = u.getMem GcTable.TT_SP &&& ~~~1#64 ∧
      (sdSymR.res.toState u).getReg .x2 = SEL_BASE ∧
      RegsPreserved [.x1, .x2] u (sdSymR.res.toState u) ∧ (∀ a, (sdSymR.res.toState u).getMem a = u.getMem a) := by
  have hob : sdSymR.res.obligs u := by
    simp only [Result.obligs, sdSymR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    simpa using accessValid_of_nat GcTable.TT_SP 8 (by decide) (by decide)
  refine ⟨symRun_sound sdSymR sdCodeR u hpc hob, ?_, ?_, SymState.regsPreserved sdPresR u _,
    SymState.memEq_of_nil sdMemNilR u _⟩
  · simp [Result.toState_pc, sdSymR.res, E.eval, BinOp.eval, hsp]
  · simp [sdSymR.res, RegFile.get, E.eval, BinOp.eval, hsp] <;> decide

theorem decodeTargetC_none_of (l c : Nat) (ans : BitVec 256) (h : ¬ hwX ans < hwCap l) :
    decodeTargetC l c ans = none := by
  unfold decodeTargetC decodePairC; rw [if_neg h]

theorem decodeTargetC_none_of_ne (l c : Nat) (ans : BitVec 256) (h : hwX ans / N_HTX l % htDigitRadix l ≠ c) :
    decodeTargetC l c ans = none := by
  unfold decodeTargetC decodePairC
  split_ifs with h1
  · simp only [h, ↓reduceIte]
  · rfl

theorem decodeTargetC_eq_some (l c : Nat) (ans : BitVec 256) (h1 : hwX ans < hwCap l)
    (h2 : hwX ans / N_HTX l % htDigitRadix l = c) :
    decodeTargetC l c ans = some (Carry1.unrankWots l (hwX ans % N_HTX l)) := by
  unfold decodeTargetC decodePairC; rw [if_pos h1]; simp [h2]

theorem htDigitRadix_lt64 (l : Nat) : htDigitRadix l < 2 ^ 64 := by
  match l with
  | 0 | 1 | 2 => decide
  | k + 3 => rw [htDigitRadix_of_three_le (by omega)]; decide

/-- **`sdec`** (sign word `278`, `jal sdec`, in the counter loop): with `a0 = gp = l`, the layer digest `ans` in `HOUT`
    and the target `TGT[l] = c`, `a0 = 1` iff the target decoder `decodeTargetC l c` accepts `ans`; then the word is
    at `DIGITS` and `a1 = step1Idx`. A miss costs at most `57` steps / `75` cycles, a hit at most `62 + 4,985` /
    `80 + 4,985`. `sp` and every register outside `sdecClob` are kept; writes: `DIGITS`, the frames below `sp`. -/
theorem sdec_spec (G : GrpSpecs) (l : Nat) (hl : l < 4) (c : Nat) (hc : c < 2 ^ 64) (ans : BitVec 256)
    (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_sdec) (hsp : s.getReg .x2 = SEL_BASE)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx10 : s.getReg .x10 = BitVec.ofNat 64 l) (htab : G.Tab s)
    (htgt : s.getMem (BitVec.ofNat 64 (0x2e60 + 8 * l)) = BitVec.ofNat 64 c)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64) (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ k cy t, Steps signImage s k cy t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = s.getReg .x2 ∧
      RegsPreserved sdecClob s t ∧ MemEqOutside [(0x1300, 0x1318), (SEL_LO - 112, SEL_LO)] s t ∧
      (decodeTargetC l c ans = none → k ≤ SDEC_MISS_STEPS ∧ cy ≤ SDEC_MISS_CYCLES ∧ t.getReg .x10 = 0#64) ∧
      (∀ v, decodeTargetC l c ans = some v → k ≤ SDEC_HIT_STEPS ∧ cy ≤ SDEC_HIT_CYCLES ∧
        t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧
        ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) := by
  -- block 0: frame, `jal check_hwots_carry`
  have hob0 : sdSym0.res.obligs s := by
    simp only [Result.obligs, sdSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact accessValid_of_nat _ 8 (by decide) (by decide)
  have hst0 := symRun_sound sdSym0 sdCode0 s hpc hob0
  have hra := Result.toState_getMem_of_read sdSym0.res s (cfg := {})
    (k := ⟨some (.reg .x2), 0xfffffffffffffff0#64⟩) rfl trivial
  simp only [Addr.eval, E.eval, hsp] at hra
  rw [show SEL_BASE + 0xfffffffffffffff0#64 = GcTable.TT_SP by decide] at hra
  set s1 := sdSym0.res.toState s with hs1
  have hpc1 : s1.pc = AutoLayout.SG_PC_check_hwots_carry := by
    simp only [hs1, Result.toState_pc, sdSym0.res, E.eval] <;> rfl
  have hr1 : RegsPreserved [.x1, .x2] s s1 := SymState.regsPreserved sdPres0 s _
  have h1x1 : s1.getReg .x1 = 0x2c78#64 := by simp [hs1, sdSym0.res, RegFile.get, E.eval]
  have h1x2 : s1.getReg .x2 = GcTable.TT_SP := by
    simp [hs1, sdSym0.res, RegFile.get, E.eval, BinOp.eval, hsp] <;> decide
  have hm1f : ∀ a, a ≠ GcTable.TT_SP → s1.getMem a = s.getMem a := by
    intro a ha
    apply Result.toState_getMem_frame
    intro p hp
    simp only [sdSym0.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp only [Addr.eval, E.eval, hsp]
    rw [show SEL_BASE + 0xfffffffffffffff0#64 = GcTable.TT_SP by decide]; exact ha
  have hTSn : GcTable.TT_SP.toNat = 16772592 := rfl
  have hfarS : ∀ a : Word, (a.toNat < 0xffedf0 ∨ 0xffedf8 ≤ a.toNat) → s1.getMem a = s.getMem a := by
    intro a ha; apply hm1f; intro h; rw [h, hTSn] at ha; omega
  have htab1 : G.Tab s1 := G.frame htab fun a ha => hfarS a (by unfold InGrp at ha; omega)
  -- `check_hwots_carry`
  obtain ⟨k1, c1, t1, hk1, hc1, hst1, hpcT1, h10T1, hokT1, hrT1, hmT1⟩ :=
    G.check l hl ans s1 hpc1 ((hr1 .x10 (by decide)).trans hx10) htab1
      ((hfarS _ (by left; decide)).trans hm0) ((hfarS _ (by left; decide)).trans hm1)
      ((hfarS _ (by left; decide)).trans hm2)
  rw [h1x1] at hpcT1
  replace hpcT1 : t1.pc = 0x2c78#64 := by rw [hpcT1]; decide
  have hT1x2 : t1.getReg .x2 = GcTable.TT_SP := (hrT1 .x2 (by decide)).trans h1x2
  have hT1x3 : t1.getReg .x3 = BitVec.ofNat 64 l := (hrT1 .x3 (by decide)).trans ((hr1 .x3 (by decide)).trans hx3)
  have hT1mem : ∀ a : Word, (a.toNat < 0xffedf0 ∨ 0xffedf8 ≤ a.toNat) → t1.getMem a = s.getMem a := fun a ha =>
    (hmT1 a).trans (hfarS a ha)
  have hT1ra : t1.getMem GcTable.TT_SP = s.getReg .x1 := by rw [hmT1, hra]
  -- block 1: `beqz a0, sdec_ret`
  have hst2 := symRun_sound sdSym1 sdCode1 t1 hpcT1 trivial
  set s2 := sdSym1.res.toState t1 with hs2
  have hr2 : RegsPreserved [] t1 s2 := SymState.regsPreserved sdPres1 t1 _
  have hm2' : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil sdMemNil1 t1 _
  have hpc2 : s2.pc = if hwX ans < hwCap l then 0x2c7c#64 else 0x2ca8#64 := by
    simp only [hs2, Result.toState_pc, sdSym1.res, E.eval, CmpOp.eval, h10T1]
    by_cases hok' : hwX ans < hwCap l <;> simp [hok']
  -- the facts every path ends with
  have hmem_s1 : MemEqOutside [(0x1300, 0x1318), (SEL_LO - 112, SEL_LO)] s t1 := fun a ha =>
    hT1mem a (by have := ha (SEL_LO - 112, SEL_LO) (by simp); unfold SEL_LO at this; omega)
  have hregs_t1 : RegsPreserved (.x2 :: sdecClob) s t1 := fun r hr =>
    (hrT1 r (not_mem_of_sub (fun h => hr (List.mem_cons_of_mem _ h)) (by decide))).trans
      (hr1 r (by
        intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> decide))
  -- the common return path (`sdec_ret` from `sp = TT_SP`)
  have hret : ∀ (u : MachineState) (k cy : Nat), Steps signImage s k cy u → u.pc = 0x2ca8#64 →
      u.getReg .x2 = GcTable.TT_SP → u.getMem GcTable.TT_SP = s.getReg .x1 →
      RegsPreserved (.x2 :: sdecClob) s u →
      MemEqOutside [(0x1300, 0x1318), (SEL_LO - 112, SEL_LO)] s u →
      Steps signImage s (k + 3) (cy + 3) (sdSymR.res.toState u) ∧
        (sdSymR.res.toState u).pc = s.getReg .x1 &&& ~~~1#64 ∧ (sdSymR.res.toState u).getReg .x2 = s.getReg .x2 ∧
        RegsPreserved sdecClob s (sdSymR.res.toState u) ∧
        MemEqOutside [(0x1300, 0x1318), (SEL_LO - 112, SEL_LO)] s (sdSymR.res.toState u) ∧
        (∀ r, r ≠ .x1 → r ≠ .x2 → (sdSymR.res.toState u).getReg r = u.getReg r) ∧
        (∀ a, (sdSymR.res.toState u).getMem a = u.getMem a) := by
    intro u k cy hsu hpcu hspu hrau hru hmu
    obtain ⟨hR, hRpc, hRx2, hRr, hRm⟩ := sdRet u hpcu hspu
    refine ⟨hsu.trans hR, by rw [hRpc, hrau], by rw [hRx2, hsp], ?_, fun a ha => (hRm a).trans (hmu a ha),
      fun r h1 h2 => hRr r (by simp [h1, h2]), hRm⟩
    intro r hr
    by_cases h2 : r = .x2
    · subst h2; rw [hRx2, hsp]
    · have h1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
      rw [hRr r (by simp [h1, h2]), hru r (by simp [h2, hr])]
  by_cases hok : hwX ans < hwCap l
  swap
  · -- rejected digest: `a0 = 0`, straight to `sdec_ret`
    have hdec := decodeTargetC_none_of l c ans hok
    rw [if_neg hok] at hpc2 hk1 hc1 h10T1
    have hsu : Steps signImage s (3 + k1 + 1) (3 + c1 + 1) s2 :=
      Steps.of_eq ((hst0.trans hst1).trans hst2) (by simp [sdSym0.res, sdSym1.res]) (by simp [sdSym0.res, sdSym1.res])
    obtain ⟨hS, hSpc, hSx2, hSr, hSm, hSregs, _⟩ := hret s2 _ _ hsu hpc2
      ((hr2 .x2 (by simp)).trans hT1x2) ((hm2' _).trans hT1ra)
      (fun r hr => (hr2 r (by simp)).trans (hregs_t1 r hr))
      (fun a ha => (hm2' a).trans (hmem_s1 a ha))
    refine ⟨_, _, _, hS, hSpc, hSx2, hSr, hSm, fun _ => ⟨by unfold SDEC_MISS_STEPS; omega,
      by unfold SDEC_MISS_CYCLES; omega, ?_⟩, fun v hv => by rw [hdec] at hv; cases hv⟩
    rw [hSregs .x10 (by decide) (by decide), hr2 .x10 (by simp), h10T1]
  -- accepted digest: compare the digit with `TGT[l]`
  rw [if_pos hok] at hpc2 hk1 hc1 h10T1
  obtain ⟨h11T1, h12T1, h13T1⟩ := hokT1 hok
  set rank := hwX ans % N_HTX l with hrank
  set d := hwX ans / N_HTX l % htDigitRadix l with hd
  have hdlt : d < 2 ^ 64 := lt_trans (Nat.mod_lt _ (htDigitRadix_pos l)) (htDigitRadix_lt64 l)
  have hadr : (BitVec.ofNat 64 l <<< 3) + 11872#64 = BitVec.ofNat 64 (0x2e60 + 8 * l) := by
    rw [bv_ofNat_shl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hob2 : sdSym2.res.obligs s2 := by
    simp only [Result.obligs, sdSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      (hr2 .x3 (by simp)).trans hT1x3, sh3, hadr]
    exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hst3 := symRun_sound sdSym2 sdCode2 s2 hpc2 hob2
  set s3 := sdSym2.res.toState s2 with hs3
  have hr3 : RegsPreserved [.x5, .x6, .x10] s2 s3 := SymState.regsPreserved sdPres2 s2 _
  have hm3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil sdMemNil2 s2 _
  have htg2 : s2.getMem (BitVec.ofNat 64 (0x2e60 + 8 * l)) = BitVec.ofNat 64 c := by
    rw [hm2', hT1mem _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), htgt]
  have hpc3 : s3.pc = if d = c then 0x2c94#64 else 0x2ca8#64 := by
    simp only [hs3, Result.toState_pc, sdSym2.res, E.eval, BinOp.eval, CmpOp.eval,
      (hr2 .x3 (by simp)).trans hT1x3, (hr2 .x12 (by simp)).trans h12T1, sh3, hadr, htg2]
    by_cases hdc : d = c
    · rw [if_pos hdc, hdc]; simp
    · rw [if_neg hdc]
      have : BitVec.ofNat 64 d ≠ BitVec.ofNat 64 c := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt hdlt, bv_ofNat_toNat_of_lt hc] at this; exact hdc this
      simp [this]
  have h3x10 : s3.getReg .x10 = 0#64 := by simp [hs3, sdSym2.res, RegFile.get, E.eval]
  have hT1x2' := hT1x2
  by_cases hdc : d = c
  swap
  · -- digit mismatch: `a0 = 0`, `sdec_ret`
    have hdec := decodeTargetC_none_of_ne l c ans hdc
    rw [if_neg hdc] at hpc3
    have hsu : Steps signImage s (3 + k1 + 1 + 6) (3 + c1 + 1 + 6) s3 :=
      Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) (by simp [sdSym0.res, sdSym1.res, sdSym2.res])
        (by simp [sdSym0.res, sdSym1.res, sdSym2.res])
    obtain ⟨hS, hSpc, hSx2, hSr, hSm, hSregs, _⟩ := hret s3 _ _ hsu hpc3
      ((hr3 .x2 (by simp)).trans ((hr2 .x2 (by simp)).trans hT1x2)) ((hm3 _).trans ((hm2' _).trans hT1ra))
      (fun r hr => (hr3 r (not_mem_of_sub hr (by decide))).trans ((hr2 r (by simp)).trans (hregs_t1 r hr)))
      (fun a ha => (hm3 a).trans ((hm2' a).trans (hmem_s1 a ha)))
    refine ⟨_, _, _, hS, hSpc, hSx2, hSr, hSm, fun _ => ⟨by unfold SDEC_MISS_STEPS; omega,
      by unfold SDEC_MISS_CYCLES; omega, ?_⟩, fun v hv => by rw [hdec] at hv; cases hv⟩
    rw [hSregs .x10 (by decide) (by decide), h3x10]
  -- hit: `wots_unrank`
  have hdec := decodeTargetC_eq_some l c ans hok hdc
  rw [if_pos hdc] at hpc3
  have hst4 := symRun_sound sdSym3 sdCode3 s3 hpc3 trivial
  set s4 := sdSym3.res.toState s3 with hs4
  have hr4 : RegsPreserved [.x1, .x10, .x12] s3 s4 := SymState.regsPreserved sdPres3 s3 _
  have hm4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil sdMemNil3 s3 _
  have hpc4 : s4.pc = AutoLayout.SG_PC_wots_unrank := by
    simp only [hs4, Result.toState_pc, sdSym3.res, E.eval] <;> rfl
  have h4x1 : s4.getReg .x1 = 0x2ca0#64 := by simp [hs4, sdSym3.res, RegFile.get, E.eval]
  have h4x10 : s4.getReg .x10 = BitVec.ofNat 64 l := by
    simp [hs4, sdSym3.res, RegFile.get, E.eval, (hr3 .x3 (by simp)), (hr2 .x3 (by simp)), hT1x3]
  have h4x11 : s4.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) := by
    rw [hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by simp), h11T1]
  have h4x12 : s4.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) := by
    simp [hs4, sdSym3.res, RegFile.get, E.eval, (hr3 .x13 (by simp)), (hr2 .x13 (by simp)), h13T1]
  have h4x2 : s4.getReg .x2 = GcTable.TT_SP :=
    (hr4 .x2 (by decide)).trans ((hr3 .x2 (by simp)).trans ((hr2 .x2 (by simp)).trans hT1x2))
  have hm4s : ∀ a : Word, (a.toNat < 0xffedf0 ∨ 0xffedf8 ≤ a.toNat) → s4.getMem a = s.getMem a := fun a ha =>
    (hm4 a).trans ((hm3 a).trans ((hm2' a).trans (hT1mem a ha)))
  have htab4 : G.Tab s4 := G.frame htab fun a ha => hm4s a (by unfold InGrp at ha; omega)
  have hrank : rank < N_HTX l := Nat.mod_lt _ (nHtx_pos l)
  obtain ⟨k5, c5, t5, hk5, hc5, hst5, hpc5, h5x10, hr5, hm5, hbytes⟩ :=
    G.unrank l rank hl hrank s4 hpc4 htab4 (by rw [h4x2]; decide) (by rw [h4x2]; decide) (by rw [h4x2]; decide)
      h4x10 h4x11 h4x12
  rw [h4x1] at hpc5
  replace hpc5 : t5.pc = 0x2ca0#64 := by rw [hpc5]; decide
  rw [h4x2, hTSn] at hm5
  have hst6 := symRun_sound sdSym4 sdCode4 t5 hpc5 trivial
  set s6 := sdSym4.res.toState t5 with hs6
  have hr6 : RegsPreserved [.x10, .x11] t5 s6 := SymState.regsPreserved sdPres4 t5 _
  have hm6 : ∀ a, s6.getMem a = t5.getMem a := SymState.memEq_of_nil sdMemNil4 t5 _
  have hpc6 : s6.pc = 0x2ca8#64 := by simp only [hs6, Result.toState_pc, sdSym4.res, E.eval] <;> rfl
  have h6x10 : s6.getReg .x10 = 1#64 := by simp [hs6, sdSym4.res, RegFile.get, E.eval]
  have h6x11 : s6.getReg .x11 = BitVec.ofNat 64 (step1Idx l (Carry1.unrankWots l rank)) := by
    simp [hs6, sdSym4.res, RegFile.get, E.eval, h5x10]
  have hm6s1 : ∀ a : Word, (a.toNat < 0x1300 ∨ 0x1318 ≤ a.toNat) →
      (a.toNat < 16772592 - 96 ∨ 16772592 ≤ a.toNat) → s6.getMem a = s1.getMem a := by
    intro a h1 h2
    rw [hm6, hm5 a (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h1
      · dsimp only; omega), hm4, hm3, hm2', hmT1]
  have hsu : Steps signImage s (3 + k1 + 1 + 6 + 3 + k5 + 2) (3 + c1 + 1 + 6 + 3 + c5 + 2) s6 :=
    Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5 |>.trans hst6)
      (by simp [sdSym0.res, sdSym1.res, sdSym2.res, sdSym3.res, sdSym4.res])
      (by simp [sdSym0.res, sdSym1.res, sdSym2.res, sdSym3.res, sdSym4.res])
  have hregs6 : RegsPreserved (.x2 :: sdecClob) s s6 := fun r hr =>
    (hr6 r (not_mem_of_sub (fun h => hr (List.mem_cons_of_mem _ h)) (by decide))).trans
      ((hr5 r (not_mem_of_sub (fun h => hr (List.mem_cons_of_mem _ h)) (by decide))).trans
      ((hr4 r (by
          intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;> exact hr (by decide))).trans
      ((hr3 r (not_mem_of_sub (fun h => hr (List.mem_cons_of_mem _ h)) (by decide))).trans
      ((hr2 r (by simp)).trans (hregs_t1 r hr)))))
  have hTSa : GcTable.TT_SP.toNat = 16772592 := rfl
  obtain ⟨hS, hSpc, hSx2, hSr, hSm, hSregs, hSmem⟩ := hret s6 _ _ hsu hpc6
    ((hr6 .x2 (by decide)).trans ((hr5 .x2 (by decide)).trans h4x2))
    (by rw [hm6s1 _ (by right; rw [hTSa]; decide) (by right; rw [hTSa]), hra])
    hregs6
    (fun a ha => by
      have h1 := ha (0x1300, 0x1318) (by simp)
      have h2 := ha (SEL_LO - 112, SEL_LO) (by simp)
      unfold SEL_LO at h2
      rw [hm6s1 a h1 (by omega), hfarS a (by omega)])
  refine ⟨_, _, _, hS, hSpc, hSx2, hSr, hSm, (fun h => by rw [hdec] at h; cases h), fun v hv => ?_⟩
  rw [hdec] at hv
  cases hv
  refine ⟨by unfold SDEC_HIT_STEPS; omega, by unfold SDEC_HIT_CYCLES; omega, ?_, ?_, ?_⟩
  · rw [hSregs .x10 (by decide) (by decide), h6x10]
  · rw [hSregs .x11 (by decide) (by decide), h6x11]
  · intro i hi
    have hi24 : i < 24 := lt_of_lt_of_le hi (htL_le_24 l)
    rw [show (sdSymR.res.toState s6).getByte (ADDR_DIGITS + BitVec.ofNat 64 i) =
        t5.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) by
      unfold MachineState.getByte; rw [hSmem, hm6], hbytes i hi]
    simp only [BitVec.toNat_ofNat, wotsNat, dif_pos hi24]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Fin.isLt _) (by norm_num))

/-! ### 8. The decoder group, discharged (worker M1's `UnrankWots.lean`, built) -/

/-- The group's read-only state: `HT_PARAMS`' rank fields and both WOTS DP tables (`cinit` writes them). -/
def grpTab (s : MachineState) : Prop :=
  UnrankWots.HtRankParamsAt s ∧ UnrankWots.WotsDpTableAt 0 s ∧ UnrankWots.WotsDpTableAt 1 s

theorem grpTab_frame {s t : MachineState} (h : grpTab s)
    (hm : ∀ a : Word, InGrp a.toNat → t.getMem a = s.getMem a) : grpTab t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.of_frame fun a ha1 ha2 => hm a (Or.inl ⟨ha1, ha2⟩),
    h2.of_getMem_eq fun a ha1 ha2 => hm a (Or.inr ?_), h3.of_getMem_eq fun a ha1 ha2 => hm a (Or.inr ?_)⟩
  · simp [UnrankWots.wotsGrpDpBase, UnrankWots.wotsGrpEnd] at ha1 ha2; omega
  · simp [UnrankWots.wotsGrpDpBase, UnrankWots.wotsGrpEnd] at ha1 ha2; omega

theorem divmodSpec : DivmodSpec := fun hi lo d hhi hd hlo s hpc ha0 ha1 ha2 =>
  UnrankWots.divmod128_64_spec codeAt_divmod128_64_sign hi lo d hhi hd hlo s hpc ha0 ha1 ha2

theorem checkSpec : CheckSpec grpTab := by
  intro l hl ans s hpc ha0 htab hm0 hm1 hm2
  obtain ⟨k, c, t, hk, hc, hst, hpcT, h10, hok, hregs, hmem⟩ :=
    UnrankWots.checkHwotsCarry_spec codeAt_checkHwotsCarry_sign l hl ans s hpc ha0 htab.1 hm0 hm1 hm2
  by_cases h : hwX ans < hwCap l
  · have h' : UnrankWots.hwotsCarryOk l ans := h
    rw [if_pos h'] at hk hc h10
    rw [if_pos h, if_pos h, if_pos h]
    exact ⟨k, c, t, hk, hc, hst, hpcT, h10, fun _ => hok h', hregs, hmem⟩
  · have h' : ¬ UnrankWots.hwotsCarryOk l ans := h
    rw [if_neg h'] at hk hc h10
    rw [if_neg h, if_neg h, if_neg h]
    exact ⟨k, c, t, hk, hc, hst, hpcT, h10, fun h2 => absurd h2 h, hregs, hmem⟩

theorem unrankSpec : UnrankSpec grpTab := by
  intro l rank hl hrank s hpc htab hsp1 hsp2 hsp3 ha0 ha1 ha2
  have hdp : UnrankWots.WotsDpTableAt (UnrankWots.wotsGrpOfLayer l) s := by
    unfold UnrankWots.wotsGrpOfLayer
    split_ifs
    · exact htab.2.1
    · exact htab.2.2
  have hN := htab.1 l hl
  simp only at hN
  obtain ⟨hNlo, hNhi, _⟩ := hN
  obtain ⟨k, c, t, hk, hc, hst, hpcT, h10, hregs, hmem, hbytes⟩ :=
    UnrankWots.wotsUnrank_spec_sign l rank hl hrank s hpc hdp ⟨hsp1, hsp2, hsp3⟩ hNlo hNhi ha0 ha1 ha2
  have hle : UnrankWots.wotsUnrankMaxCycles l ≤ UNRANK_MAX := by
    unfold UnrankWots.wotsUnrankMaxCycles UNRANK_MAX; split <;> omega
  exact ⟨k, c, t, hk.trans hle, hc.trans hle, hst, hpcT, h10, hregs, hmem, hbytes⟩

/-- **The decoder group** (M1's routines at their sign addresses, over `grpTab`). -/
def grpSpecs : GrpSpecs := ⟨grpTab, grpTab_frame, divmodSpec, checkSpec, unrankSpec⟩

#print axioms nodeSplit_spec
#print axioms htsel_spec
#print axioms tsetup_spec
#print axioms sdec_spec
#print axioms grpSpecs

end ShrincsGolfCandidate.Bgs4.Machine.SignTargets
