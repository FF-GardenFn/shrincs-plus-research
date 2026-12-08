import ShrincsGolfCandidate.Bgs4.Machine.SigMem

/-!
# `S = 2,874 B` codec bridges (`SigCodec.lean`, Carry1)

Derived from the accepted 2,881 B leader's `SigCodec.lean` (the organizer's repository, Apache License 2.0); Carry1
layout (`carry1/asm/LAYOUT.md`). Machine-independent glue between the RV64IM codec kernels (`SigMem.lean`) and
`decodeSig` / `encodeSig` (`SchemeCodec.lean`):
1. `SigBytesAt` / `SigBitsAt`: the signature at `SIG = 80` (byte view and the dword-bit view `get_bits` reads);
   `getBits_sigWin` turns a `get_bits` window into `sigWin sig pos n`.
2. Wire nodes in register form: `node121_regs`, `node122_regs`, `rNode_regs`, and `hiDigit_regs` (`pack_sig`).
3. `SMALL` radices: `smallRadices = htMaxCtr 0..3 ++ 13 × [150] ++ 165 × [69] ++ [64]` (the full counters, and the
   top node's quotient digit `sq` with radix `64` last), the digit formula `decode_getD`, prefix products
   (`smallRadices_take_lo` / `smallRadices_take_hi`: `CTRP · hiProd j`) and the chunked-division digits
   (`chunkDigit`): `4` counters, `3` chunks of `150⁴` (+ `1` digit), `33` chunks of `69⁵`, the digit `64`.
4. Limb vectors (`limbsOfNat`, `ofLimbs_getD`, `smallLimb_lo` / `smallLimb_37`: `SMALL` = `38` limbs,
   limb `37` = bits `[1184, 1189)`).
5. Horner suffixes (`encode_drop_succ`, `encode_drop_lt`) for `pack_sig`'s `muladd_limbs` chain.
6. Wire positions (`wirePos`, `wireW`, `hcount`) and `sigBit_wire`: bit `wirePos i + j` of `encodeSig p` is
   bit `j` of `NARR[i]` (node `179` = the top node's Merkle slot `40`: `42` raw bits, ending the stream at `22,991`,
   the pad bit).
7. Single-instruction / `jal` / frame helpers shared by `SigUnpack` and `SigPack`; `CtrRadixAt`, the one
   parameter-table field the codec reads (`HT_PARAMS[l] + 64 = htMaxCtr l`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Carry1
open ShrincsGolfCandidate.Bgs4.Security.WaveD

set_option linter.unusedSimpArgs false

/-! ### 1. The signature in memory -/

/-- Dword `k` of `SIG = 80`. -/
def sigDw (k : Nat) : Word := BitVec.ofNat 64 (80 + 8 * k)

/-- The signature bytes at `SIG = 80` (the loader's `writeBytesAsWords` view). -/
def SigBytesAt (s : MachineState) (sig : Bytes S_BYTES) : Prop :=
  ∀ j < S_BYTES, s.getByte (BitVec.ofNat 64 (80 + j)) = sig.extractLsb' (8 * j) 8

/-- The signature bits at `SIG = 80` in dword view (bit `i` = bit `i mod 64` of dword `⌊i/64⌋`). -/
def SigBitsAt (s : MachineState) (sig : Bytes S_BYTES) : Prop :=
  ∀ i < 8 * S_BYTES, (s.getMem (sigDw (i / 64))).getLsbD (i % 64) = sig.getLsbD i

/-- Bit window `[pos, pos + n)` of the signature. -/
def sigWin (sig : Bytes S_BYTES) (pos n : Nat) : Nat := (sig.toNat / 2 ^ pos) % 2 ^ n

theorem sigWin_lt (sig : Bytes S_BYTES) (pos n : Nat) : sigWin sig pos n < 2 ^ n :=
  Nat.mod_lt _ (by positivity)

theorem SigBitsAt.of_bytes {s : MachineState} {sig : Bytes S_BYTES} (h : SigBytesAt s sig) :
    SigBitsAt s sig := by
  intro i hi
  unfold S_BYTES at hi
  have hb := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) (by unfold S_BYTES; omega))
  simp only [MachineState.getByte, extractByte_getLsbD, BitVec.getLsbD_extractLsb'] at hb
  have hlt : (BitVec.ofNat 64 (80 + i / 8)).toNat = 80 + i / 8 := bv_ofNat_toNat_of_lt (by omega)
  have hal : alignToDword (BitVec.ofNat 64 (80 + i / 8)) = sigDw (i / 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, hlt]; unfold sigDw; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hbo : byteOffset (BitVec.ofNat 64 (80 + i / 8)) = (i / 8) % 8 := by rw [byteOffset_eq, hlt]; omega
  rw [hal, hbo] at hb
  simp only [show i % 8 < 8 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and] at hb
  rw [show (i / 8) % 8 * 8 + i % 8 = i % 64 by omega, show 8 * (i / 8) + i % 8 = i by omega] at hb
  exact hb

/-- `SigBitsAt` survives any memory frame that keeps the dwords `[80, 2968)` (`361` dwords). -/
theorem SigBitsAt.of_getMem {s t : MachineState} {sig : Bytes S_BYTES} (h : SigBitsAt s sig)
    (hm : ∀ a : Word, 80 ≤ a.toNat → a.toNat < 2968 → t.getMem a = s.getMem a) : SigBitsAt t sig := by
  intro i hi
  unfold S_BYTES at hi
  rw [hm _ (by unfold sigDw; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by unfold sigDw; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
  exact h i (by unfold S_BYTES; omega)

/-- A 32-bit `lwu` from `SIG + 4i` reads signature bits `[32i, 32i + 32)`. -/
theorem sig_word32 {s : MachineState} {sig : Bytes S_BYTES} (h : SigBitsAt s sig) {i : Nat} (hi : i ≤ 36) :
    (s.getWord32 (BitVec.ofNat 64 (80 + 4 * i))).toNat = (sig.toNat / 2 ^ (32 * i)) % 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [BitVec.testBit_toNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp only [MachineState.getWord32, extractWord32_getLsbD]
  have hlt : (BitVec.ofNat 64 (80 + 4 * i)).toNat = 80 + 4 * i := bv_ofNat_toNat_of_lt (by omega)
  have hal : alignToDword (BitVec.ofNat 64 (80 + 4 * i)) = sigDw (i / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, hlt]; unfold sigDw; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hbo : byteOffset (BitVec.ofNat 64 (80 + 4 * i)) / 4 = i % 2 := by rw [byteOffset_eq, hlt]; omega
  rw [hal, hbo]
  by_cases hj : j < 32
  · simp only [hj, decide_true, Bool.true_and]
    have := h (32 * i + j) (by unfold S_BYTES; omega)
    rw [show (32 * i + j) / 64 = i / 2 by omega, show (32 * i + j) % 64 = i % 2 * 32 + j by omega] at this
    rw [this, ← BitVec.testBit_toNat, show j + 32 * i = 32 * i + j by omega]
  · simp [hj]

/-- A `get_bits` window over a `SigBitsAt` signature is the signature bit window. -/
theorem getBits_sigWin {s : MachineState} {sig : Bytes S_BYTES} (h : SigBitsAt s sig) {pos n : Nat}
    (hn : n ≤ 64) (hpn : pos + n ≤ 8 * S_BYTES) :
    ((sigDwA s pos + 2 ^ 64 * sigDwB s pos) / 2 ^ (pos % 64)) % 2 ^ n = sigWin sig pos n := by
  unfold S_BYTES at hpn
  apply Nat.eq_of_testBit_eq; intro j
  unfold sigWin
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < n
  · simp only [hj, decide_true, Bool.true_and]
    rw [Nat.add_comm (sigDwA s pos),
      Nat.testBit_two_pow_mul_add (sigDwB s pos) (b := sigDwA s pos) (i := 64) (by unfold sigDwA; exact BitVec.isLt _)]
    unfold sigDwA sigDwB
    split_ifs with hlt
    · rw [BitVec.testBit_toNat]
      have := h (pos + j) (by unfold S_BYTES; omega)
      rw [show (pos + j) / 64 = pos / 64 by omega, show (pos + j) % 64 = j + pos % 64 by omega] at this
      unfold sigDw at this
      rw [this, ← BitVec.testBit_toNat, Nat.add_comm j pos]
    · rw [BitVec.testBit_toNat]
      have := h (pos + j) (by unfold S_BYTES; omega)
      rw [show (pos + j) / 64 = pos / 64 + 1 by omega, show (pos + j) % 64 = j + pos % 64 - 64 by omega] at this
      unfold sigDw at this
      rw [show 80 + 8 * (pos / 64 + 1) = 88 + 8 * (pos / 64) by omega] at this
      rw [this, ← BitVec.testBit_toNat, Nat.add_comm j pos]
  · simp [hj]

theorem extractLsb'_toNat_sigWin (sig : Bytes S_BYTES) (pos n : Nat) :
    (sig.extractLsb' pos n).toNat = sigWin sig pos n := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; rfl

theorem sigWin_split (sig : Bytes S_BYTES) (pos a b : Nat) :
    sigWin sig pos (a + b) % 2 ^ a = sigWin sig pos a ∧
      sigWin sig pos (a + b) / 2 ^ a = sigWin sig (pos + a) b := by
  unfold sigWin
  constructor
  · exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  · rw [pow_add, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]

/-! ### 2. Wire nodes in register form -/

/-- A slot / Merkle wire node `lo + d · 2^121` (`lo` = 121 signature bits at `pos`) in register form
    (`nb = 57`; any `d < 256`). -/
theorem node121_regs (sig : Bytes S_BYTES) (pos d : Nat) (hd : d < 256) :
    nodeLo0 (ofParts (sig.extractLsb' pos 121) d) = BitVec.ofNat 64 (sigWin sig pos 64) ∧
    nodeLo1 (ofParts (sig.extractLsb' pos 121) d) =
      BitVec.ofNat 64 (sigWin sig (pos + 64) 57) ||| (BitVec.ofNat 64 d <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (ofParts (sig.extractLsb' pos 121) d)) = BitVec.ofNat 64 d >>> 7 := by
  have hN := ofParts_toNat (H := 256) (by norm_num) (sig.extractLsb' pos 121) hd
  rw [extractLsb'_toNat_sigWin] at hN
  have s1 : sigWin sig pos 121 % 2 ^ 64 = sigWin sig pos 64 := (sigWin_split sig pos 64 57).1
  have s2 : sigWin sig pos 121 / 2 ^ 64 = sigWin sig (pos + 64) 57 := (sigWin_split sig pos 64 57).2
  have hw := sigWin_lt sig pos 121
  have hw57 := sigWin_lt sig (pos + 64) 57
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hN, bv_ofNat_toNat_of_lt (sigWin_lt _ _ _), ← s1]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hN, bv_or_shl_toNat _ _ 57 (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hw57),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), ← s2]
    omega
  · rw [bv_ofNat_shr (by omega), nodeHiBit_eq_div, hN]
    congr 1
    omega

/-- A chain wire node `lo + d · 2^122` (`lo` = 122 signature bits at `pos`) in register form
    (`nb = 58`; any `d < 128`). -/
theorem node122_regs (sig : Bytes S_BYTES) (pos d : Nat) (hd : d < 128) :
    nodeLo0 (ofParts (sig.extractLsb' pos 122) d) = BitVec.ofNat 64 (sigWin sig pos 64) ∧
    nodeLo1 (ofParts (sig.extractLsb' pos 122) d) =
      BitVec.ofNat 64 (sigWin sig (pos + 64) 58) ||| (BitVec.ofNat 64 d <<< 58) ∧
    BitVec.ofNat 64 (nodeHiBit (ofParts (sig.extractLsb' pos 122) d)) = BitVec.ofNat 64 d >>> 6 := by
  have hN := ofParts_toNat (H := 128) (by norm_num) (sig.extractLsb' pos 122) hd
  rw [extractLsb'_toNat_sigWin] at hN
  have s1 : sigWin sig pos 122 % 2 ^ 64 = sigWin sig pos 64 := (sigWin_split sig pos 64 58).1
  have s2 : sigWin sig pos 122 / 2 ^ 64 = sigWin sig (pos + 64) 58 := (sigWin_split sig pos 64 58).2
  have hw := sigWin_lt sig pos 122
  have hw58 := sigWin_lt sig (pos + 64) 58
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hN, bv_ofNat_toNat_of_lt (sigWin_lt _ _ _), ← s1]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hN, bv_or_shl_toNat _ _ 58 (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hw58),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), ← s2]
    omega
  · rw [bv_ofNat_shr (by omega), nodeHiBit_eq_div, hN]
    congr 1
    omega

/-- The raw `97`-bit `R` wire node (`NARR[13] = R.setWidth 129`) in register form. -/
theorem rNode_regs (sig : Bytes S_BYTES) (pos : Nat) :
    nodeLo0 ((sig.extractLsb' pos 97).setWidth 129) = BitVec.ofNat 64 (sigWin sig pos 64) ∧
    nodeLo1 ((sig.extractLsb' pos 97).setWidth 129) = BitVec.ofNat 64 (sigWin sig (pos + 64) 33) ∧
    BitVec.ofNat 64 (nodeHiBit ((sig.extractLsb' pos 97).setWidth 129)) = 0#64 := by
  have hN : ((sig.extractLsb' pos 97).setWidth 129).toNat = sigWin sig pos 97 := by
    rw [BitVec.toNat_setWidth, extractLsb'_toNat_sigWin,
      Nat.mod_eq_of_lt (lt_trans (sigWin_lt _ _ _) (by norm_num))]
  have s1 : sigWin sig pos 97 % 2 ^ 64 = sigWin sig pos 64 := (sigWin_split sig pos 64 33).1
  have s2 : sigWin sig pos 97 / 2 ^ 64 = sigWin sig (pos + 64) 33 := (sigWin_split sig pos 64 33).2
  have hw := sigWin_lt sig pos 97
  have hw33 := sigWin_lt sig (pos + 64) 33
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hN, bv_ofNat_toNat_of_lt (sigWin_lt _ _ _), s1]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hN, bv_ofNat_toNat_of_lt (by omega), s2]
    omega
  · rw [nodeHiBit_eq_div, hN, Nat.div_eq_of_lt (lt_trans hw (by norm_num))]

/-- `pack_sig`'s hi digit `(lo1 >> nb) | (hi << (64 - nb))` is `node / 2^(64 + nb)` (`nb ∈ {57, 58}`). -/
theorem hiDigit_regs (N : Node) (nb : Nat) (hnb : nb = 57 ∨ nb = 58) :
    (nodeLo1 N >>> nb) ||| (BitVec.ofNat 64 (nodeHiBit N) <<< (64 - nb)) =
      BitVec.ofNat 64 (N.toNat / 2 ^ (64 + nb)) := by
  have hN := N.isLt
  have hhi : nodeHiBit N < 2 := by rw [nodeHiBit_eq_div]; omega
  apply BitVec.eq_of_toNat_eq
  have hlo : (nodeLo1 N >>> nb).toNat < 2 ^ (64 - nb) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, nodeLo1_toNat]
    rcases hnb with rfl | rfl <;> omega
  rw [bv_or_shl_toNat _ _ (64 - nb) (by omega) hlo, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    nodeLo1_toNat, bv_ofNat_toNat_of_lt (by omega), nodeHiBit_eq_div]
  rw [bv_ofNat_toNat_of_lt (by rcases hnb with rfl | rfl <;> omega)]
  rcases hnb with rfl | rfl <;> omega

/-! ### 3. `SMALL` radices and chunked-division digits -/

/-- Product of the first `l` counter radices. -/
def ctrProd : Nat → Nat
  | 0 => 1
  | l + 1 => ctrProd l * htWireRadix l

/-- Product of all four counter radices. -/
def CTRP : Nat := ctrProd 4

theorem ctrProd_pos (l : Nat) : 0 < ctrProd l := by
  induction l with
  | zero => decide
  | succ l ih => exact Nat.mul_pos ih (htWireRadix_pos l)

/-- Radix of hi digit `j` (`SMALL` digit `4 + j`): `150` for the `13` slot digits, `69` for the next `165`, and
    `64` for the top node's quotient digit `sq` (`j = 178`, `SMALL` digit `182`). -/
def hiRad (j : Nat) : Nat := if j < 13 then 150 else if j < 178 then 69 else 64

/-- Product of the first `j` hi radices. -/
def hiProd (j : Nat) : Nat :=
  if j ≤ 13 then 150 ^ j else if j ≤ 178 then 150 ^ 13 * 69 ^ (j - 13) else 150 ^ 13 * 69 ^ 165 * 64 ^ (j - 178)

theorem hiRad_pos (j : Nat) : 0 < hiRad j := by unfold hiRad; split_ifs <;> norm_num

theorem hiProd_pos (j : Nat) : 0 < hiProd j := by unfold hiProd; split_ifs <;> positivity

theorem hiProd_succ (j : Nat) : hiProd (j + 1) = hiProd j * hiRad j := by
  unfold hiProd hiRad
  by_cases h1 : j < 13
  · rw [if_pos (show j + 1 ≤ 13 by omega), if_pos (show j ≤ 13 by omega), if_pos h1, pow_succ]
  · rw [if_neg (show ¬ j + 1 ≤ 13 by omega), if_neg h1]
    by_cases h2 : j < 178
    · rw [if_pos (show j + 1 ≤ 178 by omega), if_pos h2]
      by_cases h3 : j = 13
      · subst h3; rw [if_pos (show (13 : Nat) ≤ 13 from le_rfl), show (13 : Nat) + 1 - 13 = 1 from rfl, pow_one]
      · rw [if_neg (show ¬ j ≤ 13 by omega), if_pos (show j ≤ 178 by omega),
          show j + 1 - 13 = (j - 13) + 1 by omega, pow_succ 69 (j - 13), Nat.mul_assoc]
    · rw [if_neg (show ¬ j + 1 ≤ 178 by omega), if_neg h2, if_neg (show ¬ j ≤ 13 by omega)]
      by_cases h3 : j = 178
      · subst h3
        rw [if_pos (show (178 : Nat) ≤ 178 from le_rfl), show (178 : Nat) + 1 - 178 = 1 from rfl,
          show (178 : Nat) - 13 = 165 from rfl, pow_one]
      · rw [if_neg (show ¬ j ≤ 178 by omega), show j + 1 - 178 = (j - 178) + 1 by omega, pow_succ 64 (j - 178),
          Nat.mul_assoc (150 ^ 13 * 69 ^ 165)]

theorem smallRadices_length : smallRadices.length = 183 := by
  rw [smallRadices, List.length_ofFn]

theorem smallRadices_getD (i : Nat) (hi : i < 183) : smallRadices.getD i 0 = smallRadixAt i := by
  rw [smallRadices, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi]; rfl

theorem smallRadices_getD_lo {l : Nat} (hl : l < 4) : smallRadices.getD l 0 = htWireRadix l := by
  rw [smallRadices_getD l (by omega)]; unfold smallRadixAt; rw [if_pos (show l < D_LAYERS by unfold D_LAYERS; omega)]

theorem smallRadices_getD_hi {j : Nat} (hj : j < 179) : smallRadices.getD (4 + j) 0 = hiRad j := by
  rw [smallRadices_getD _ (by omega)]
  unfold smallRadixAt hiRad
  rw [if_neg (show ¬ 4 + j < D_LAYERS by unfold D_LAYERS; omega)]
  by_cases h13 : j < 13
  · rw [if_pos (show 4 + j < 17 by omega), if_pos h13]; rfl
  · rw [if_neg (show ¬ 4 + j < 17 by omega), if_neg h13]
    by_cases h178 : j < 178
    · rw [if_pos (show 4 + j < 182 by omega), if_pos h178]; rfl
    · rw [if_neg (show ¬ 4 + j < 182 by omega), if_neg h178]; rfl

/-- `(l.take (n + 1)).prod = (l.take n).prod * l[n]`. -/
theorem prod_take_succ_getD : ∀ (l : List Nat) (n : Nat), n < l.length →
    (l.take (n + 1)).prod = (l.take n).prod * l.getD n 0
  | [], n, h => by simp at h
  | a :: l, 0, _ => by simp
  | a :: l, n + 1, h => by
    simp only [List.take_succ_cons, List.prod_cons, List.getD_cons_succ]
    rw [prod_take_succ_getD l n (by simpa using h), Nat.mul_assoc]

theorem smallRadices_take_lo {l : Nat} (hl : l ≤ 4) : (smallRadices.take l).prod = ctrProd l := by
  induction l with
  | zero => simp [ctrProd]
  | succ l ih =>
    rw [prod_take_succ_getD _ _ (by rw [smallRadices_length]; omega), ih (by omega),
      smallRadices_getD_lo (by omega)]; rfl

theorem smallRadices_take_hi {j : Nat} (hj : j ≤ 179) : (smallRadices.take (4 + j)).prod = CTRP * hiProd j := by
  induction j with
  | zero => rw [smallRadices_take_lo le_rfl]; simp [CTRP, hiProd]
  | succ j ih =>
    rw [show 4 + (j + 1) = (4 + j) + 1 by omega, prod_take_succ_getD _ _ (by rw [smallRadices_length]; omega),
      ih (by omega), smallRadices_getD_hi (by omega), hiProd_succ, Nat.mul_assoc]

theorem smallRadices_prod : smallRadices.prod = CTRP * hiProd 179 := by
  rw [← smallRadices_take_hi (le_refl 179), List.take_of_length_le (by rw [smallRadices_length])]

/-- `FracCodec.Inst2899` bridge: the counter radices are `Inst2899.CTR_RADICES`, `smallRadices` is the contract list
    `Inst2899.smallRadices 69 150`, its product is `CTRP · 150^(4·3 + 1) · 69^(5·33 + 1)` (the `3` base-`150`
    chunks + `1` digit, and `33` base-`69` chunks + `1` digit `unpack_sig` divides by), and both chunk divisors
    fit a `32`-bit `divu`. -/
theorem smallRadices_inst2899 :
    [htWireRadix 0, htWireRadix 1, htWireRadix 2, htWireRadix 3] = FracCodec.Inst2899.CTR_RADICES ∧
    smallRadices = FracCodec.Inst2899.smallRadices 69 150 ∧
    smallRadices.prod = CTRP * (150 ^ (4 * 3 + 1) * 69 ^ (5 * 33) * 64) ∧
    (150 : Nat) ^ 4 = 506250000 ∧ (69 : Nat) ^ 5 = 1564031349 ∧ (150 : Nat) ^ 4 ≤ 2 ^ 32 ∧ (69 : Nat) ^ 5 ≤ 2 ^ 32 := by
  refine ⟨by decide, smallRadices_eq_inst, ?_, FracCodec.Inst2899.chunking.2.1, FracCodec.Inst2899.chunking.2.2,
    FracCodec.Inst2899.chunk_fits.2.2.2.1, FracCodec.Inst2899.chunk_fits.2.2.1⟩
  rw [smallRadices_prod]; unfold hiProd
  rw [if_neg (show ¬ (179 : Nat) ≤ 13 by decide), if_neg (show ¬ (179 : Nat) ≤ 178 by decide),
    show (179 : Nat) - 178 = 1 from rfl, pow_one, show (4 * 3 + 1 : Nat) = 13 from rfl,
    show (5 * 33 : Nat) = 165 from rfl]

/-- Digit `i` of a mixed-radix decode. -/
theorem decode_getD : ∀ (rs : List Nat) (v i : Nat), i < rs.length →
    (FracCodec.decode rs v).getD i 0 = (v / (rs.take i).prod) % rs.getD i 0
  | [], _, _, h => by simp at h
  | r :: rs, v, 0, _ => by simp
  | r :: rs, v, i + 1, h => by
    simp only [FracCodec.decode_cons, List.getD_cons_succ, List.take_succ_cons, List.prod_cons]
    rw [decode_getD rs (v / r) i (by simpa using h), Nat.div_div_eq_div_mul]

/-- Counter digit `l` of `decode smallRadices V`. -/
theorem decode_small_lo (V : Nat) {l : Nat} (hl : l < 4) :
    (FracCodec.decode smallRadices V).getD l 0 = (V / ctrProd l) % htWireRadix l := by
  rw [decode_getD _ _ _ (by rw [smallRadices_length]; omega), smallRadices_take_lo (by omega),
    smallRadices_getD_lo hl]

/-- Decoded hi digit `j` (`SMALL` digit `4 + j`) of `V`. -/
def hdig (V j : Nat) : Nat := (V / (CTRP * hiProd j)) % hiRad j

theorem hdig_lt (V j : Nat) : hdig V j < hiRad j := Nat.mod_lt _ (hiRad_pos j)

theorem hdig_lt150 (V j : Nat) : hdig V j < 150 :=
  lt_of_lt_of_le (hdig_lt V j) (by unfold hiRad; split_ifs <;> norm_num)

/-- Hi digit `j` (`SMALL` digit `4 + j`) of `decode smallRadices V`. -/
theorem decode_small_hi (V : Nat) {j : Nat} (hj : j < 179) :
    (FracCodec.decode smallRadices V).getD (4 + j) 0 = hdig V j := by
  rw [decode_getD _ _ _ (by rw [smallRadices_length]; omega), smallRadices_take_hi (by omega),
    smallRadices_getD_hi hj]; rfl

/-- Slot hi digits (`j < 13`, base `150`). -/
theorem hdig_g0 (V : Nat) {j : Nat} (hj : j < 13) : hdig V j = (V / (CTRP * 150 ^ j)) % 150 := by
  unfold hdig hiProd hiRad; rw [if_pos (by omega), if_pos hj]

/-- Chain / Merkle hi digits (`13 ≤ j < 178`, base `69`). -/
theorem hdig_g1 (V : Nat) {j : Nat} (hj : 13 ≤ j) (hj2 : j < 178) :
    hdig V j = (V / (CTRP * 150 ^ 13 * 69 ^ (j - 13))) % 69 := by
  unfold hdig hiProd hiRad
  rw [if_neg (show ¬ j < 13 by omega), if_pos hj2]
  by_cases h : j = 13
  · subst h; rw [if_pos (show (13 : Nat) ≤ 13 from le_rfl), Nat.sub_self, pow_zero, Nat.mul_one]
  · rw [if_neg (show ¬ j ≤ 13 by omega), if_pos (show j ≤ 178 by omega), Nat.mul_assoc]

/-- The top node's quotient digit `sq` (`j = 178`, `SMALL` digit `182`, base `64`). -/
theorem hdig_g2 (V : Nat) : hdig V 178 = (V / (CTRP * 150 ^ 13 * 69 ^ 165)) % 64 := by
  unfold hdig hiProd hiRad
  rw [if_neg (show ¬ (178 : Nat) < 13 by decide), if_neg (show ¬ (178 : Nat) < 178 by decide),
    if_neg (show ¬ (178 : Nat) ≤ 13 by decide), if_pos (show (178 : Nat) ≤ 178 from le_rfl),
    show (178 : Nat) - 13 = 165 from rfl, Nat.mul_assoc]

/-- Digit `m < w` of a base-`B` chunk `Q mod B^w`. -/
theorem chunkDigit (B w Q m : Nat) (hm : m < w) : ((Q % B ^ w) / B ^ m) % B = (Q / B ^ m) % B := by
  rw [show B ^ w = B ^ m * B ^ (w - m) by rw [← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega))

/-! ### 4. Limb vectors -/

/-- The `n` little-endian `UInt32` limbs of `V`. -/
def limbsOfNat : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, V => V % 2 ^ 32 :: limbsOfNat n (V / 2 ^ 32)

theorem limbsOfNat_length : ∀ n V, (limbsOfNat n V).length = n
  | 0, _ => rfl
  | n + 1, V => by simp [limbsOfNat, limbsOfNat_length n]

theorem limbsOfNat_ok : ∀ n V, FracCodec.LimbsOK (limbsOfNat n V)
  | 0, _ => fun _ h => by simp [limbsOfNat] at h
  | n + 1, V => by
    intro x hx
    simp only [limbsOfNat, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (by positivity)
    · exact limbsOfNat_ok n _ x hx

theorem limbsOfNat_ofLimbs : ∀ n V, FracCodec.ofLimbs (limbsOfNat n V) = V % 2 ^ (32 * n)
  | 0, V => by simp [limbsOfNat, Nat.mod_one]
  | n + 1, V => by
    rw [limbsOfNat, FracCodec.ofLimbs_cons, limbsOfNat_ofLimbs n, show 32 * (n + 1) = 32 + 32 * n by ring,
      pow_add, Nat.mod_mul]

theorem limbsOfNat_getD : ∀ n V i, i < n → (limbsOfNat n V).getD i 0 = (V / 2 ^ (32 * i)) % 2 ^ 32
  | 0, _, _, h => by omega
  | n + 1, V, 0, _ => by simp [limbsOfNat]
  | n + 1, V, i + 1, h => by
    simp only [limbsOfNat, List.getD_cons_succ]
    rw [limbsOfNat_getD n _ i (by omega), Nat.div_div_eq_div_mul, ← pow_add]
    congr 3; omega

/-- Limb `i` of a limb vector is the `i`-th `32`-bit field of its value. -/
theorem ofLimbs_getD : ∀ (ls : List Nat), FracCodec.LimbsOK ls → ∀ i,
    ls.getD i 0 = (FracCodec.ofLimbs ls / 2 ^ (32 * i)) % 2 ^ 32
  | [], _, i => by simp
  | l :: ls, h, 0 => by
    have hl : l < 2 ^ 32 := h l (by simp)
    simp only [List.getD_cons_zero, FracCodec.ofLimbs_cons, Nat.mul_zero, pow_zero, Nat.div_one]
    omega
  | l :: ls, h, i + 1 => by
    have hl : l < 2 ^ 32 := h l (by simp)
    simp only [List.getD_cons_succ, FracCodec.ofLimbs_cons]
    rw [ofLimbs_getD ls (fun x hx => h x (by simp [hx])) i, show 32 * (i + 1) = 32 + 32 * i by ring,
      pow_add, ← Nat.div_div_eq_div_mul]
    congr 2
    omega

theorem ofLimbs_eq_zero_iff : ∀ (ls : List Nat),
    FracCodec.ofLimbs ls = 0 ↔ ∀ i < ls.length, ls.getD i 0 = 0
  | [] => by simp
  | l :: ls => by
    rw [FracCodec.ofLimbs_cons]
    constructor
    · intro h i hi
      cases i with
      | zero => simp; omega
      | succ i =>
        simp only [List.getD_cons_succ]
        have h2 : FracCodec.ofLimbs ls = 0 := by omega
        exact (ofLimbs_eq_zero_iff ls).mp h2 i (by simpa using hi)
    · intro h
      have h0 := h 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      have hr : ∀ i < ls.length, ls.getD i 0 = 0 := fun i hi => by
        simpa using h (i + 1) (by simpa using hi)
      rw [h0, (ofLimbs_eq_zero_iff ls).mpr hr]; simp

/-- The initial `SMALL` limbs: `V = SIG bits [0, 1189)`; limbs `0..36` are `SIG` words, limb `37` is the
    `5`-bit field `[1184, 1189)`. -/
theorem smallLimb_lo (x : Nat) {i : Nat} (hi : i ≤ 36) :
    ((x % 2 ^ 1189) / 2 ^ (32 * i)) % 2 ^ 32 = (x / 2 ^ (32 * i)) % 2 ^ 32 := by
  rw [show (2 : Nat) ^ 1189 = 2 ^ (32 * i) * 2 ^ (1189 - 32 * i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

theorem smallLimb_37 (x : Nat) :
    ((x % 2 ^ 1189) / 2 ^ (32 * 37)) % 2 ^ 32 = (x / 2 ^ 1184) % 2 ^ 5 := by
  rw [show (2 : Nat) ^ 1189 = 2 ^ (32 * 37) * 2 ^ 5 by rw [← pow_add], Nat.mod_mul_right_div_self,
    show 32 * 37 = 1184 by norm_num]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))

/-! ### 5. Horner suffixes -/

theorem valid_drop : ∀ (rs xs : List Nat), FracCodec.valid rs xs = true → ∀ i,
    FracCodec.valid (rs.drop i) (xs.drop i) = true
  | [], [], _, i => by simp [FracCodec.valid]
  | [], _ :: _, h, _ => by simp [FracCodec.valid] at h
  | _ :: _, [], h, _ => by simp [FracCodec.valid] at h
  | r :: rs, x :: xs, h, 0 => h
  | r :: rs, x :: xs, h, i + 1 => by
    simp only [List.drop_succ_cons]
    exact valid_drop rs xs (FracCodec.valid_cons.mp h).2 i

theorem encode_drop_succ {rs xs : List Nat} {i : Nat} (hr : i < rs.length) (hx : i < xs.length) :
    FracCodec.encode (rs.drop i) (xs.drop i) =
      xs.getD i 0 + rs.getD i 0 * FracCodec.encode (rs.drop (i + 1)) (xs.drop (i + 1)) := by
  rw [getD_drop_cons hr, getD_drop_cons hx, FracCodec.encode_cons]

theorem encode_drop_lt {rs xs : List Nat} (hv : FracCodec.valid rs xs = true) (hpos : ∀ r ∈ rs, 0 < r) (i : Nat) :
    FracCodec.encode (rs.drop i) (xs.drop i) < rs.prod := by
  have h1 := FracCodec.encode_lt (valid_drop rs xs hv i)
  have h2 : (rs.drop i).prod ≤ rs.prod := by
    rw [← List.prod_take_mul_prod_drop rs i]
    exact Nat.le_mul_of_pos_left _ (FracCodec.prod_pos (fun r hr => hpos r (List.mem_of_mem_take hr)))
  omega

theorem smallDigits_length (p : ParsedSig) : (smallDigits p).length = 183 := by
  rw [smallDigits, List.length_ofFn]

theorem smallDigits_getD (p : ParsedSig) {i : Nat} (hi : i < 183) : (smallDigits p).getD i 0 = smallDigitAt p i := by
  rw [smallDigits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi]; rfl

theorem smallDigits_getD_lo (p : ParsedSig) {l : Nat} (hl : l < 4) :
    (smallDigits p).getD l 0 = p.ctrsHt ⟨l, by unfold D_LAYERS; omega⟩ := by
  rw [smallDigits_getD p (by omega)]
  unfold smallDigitAt
  rw [dif_pos (show l < D_LAYERS by unfold D_LAYERS; omega)]

/-! ### 6. Wire positions and `sigBit` -/

/-- First bit of wire node `i` (`NARR` order) in the raw stream: `13 × 121` slot `lo`, `R` (`97`),
    `125 × 122` chain `lo`, `40 × 121` Merkle `lo`, then the `42` raw bits of the top node's slot (node `179`); `wirePos 180`
    is the stream end `22,991`. -/
def wirePos (i : Nat) : Nat :=
  if i ≤ 13 then 1189 + 121 * i else if i < 139 then 2859 + 122 * (i - 14)
  else if i < 180 then 18109 + 121 * (i - 139) else 22991

/-- `lo` width beyond the first dword of a FRAC wire node: `57` slot / Merkle, `58` chain. -/
def wireNb (i : Nat) : Nat := if i < 13 then 57 else if i < 139 then 58 else 57

/-- Raw-stream width of wire node `i`: `97` for `R`, `42` for the top node `179`, `64 + wireNb i` otherwise. -/
def wireW (i : Nat) : Nat := if i = 13 then 97 else if i = 179 then 42 else 64 + wireNb i

/-- Number of hi digits among wire nodes `0..n-1` (`R` = node `13` has none). -/
def hcount (n : Nat) : Nat := if n ≤ 13 then n else n - 1

theorem wireNb_cases (i : Nat) : wireNb i = 57 ∨ wireNb i = 58 := by unfold wireNb; split_ifs <;> simp

theorem wirePos_succ {i : Nat} (hi : i < 180) : wirePos (i + 1) = wirePos i + wireW i := by
  unfold wirePos wireW wireNb; split_ifs <;> omega

/-- `wireW` away from `R` and the gate-carry node. -/
theorem wireW_of_ne {i : Nat} (hR : i ≠ 13) (h179 : i ≠ 179) : wireW i = 64 + wireNb i := by
  unfold wireW; rw [if_neg hR, if_neg h179]

theorem wireW_ge (i : Nat) : 42 ≤ wireW i := by unfold wireW wireNb; split_ifs <;> omega

theorem hcount_succ {i : Nat} (hR : i ≠ 13) : hcount (i + 1) = hcount i + 1 := by
  unfold hcount; split_ifs <;> omega

theorem wirePos_le {i : Nat} (hi : i ≤ 180) : wirePos i ≤ 22991 := by
  unfold wirePos; split_ifs <;> omega

theorem wirePos_180 : wirePos 180 = 22991 := by decide

theorem wirePos_179 : wirePos 179 = 22949 := by decide

theorem wirePos_ge {i : Nat} : 1189 ≤ wirePos i := by
  unfold wirePos; split_ifs <;> omega

theorem wirePos_0 : wirePos 0 = 1189 := rfl

theorem sigBit_small (p : ParsedSig) {b : Nat} (hb : b < 1189) : sigBit p b = (smallOf p).testBit b := by
  simp [sigBit, hb]

theorem sigBit_pad (p : ParsedSig) {b : Nat} (hb : 22991 ≤ b) : sigBit p b = false := by
  unfold sigBit
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- Bit `j` of wire node `i` (`j < wireW i`) is `sigBit p (wirePos i + j)`. -/
theorem sigBit_wire (p : ParsedSig) {i j : Nat} (hi : i < 180) (hj : j < wireW i) :
    sigBit p (wirePos i + j) = (narrNodeOf p i).getLsbD j := by
  unfold wireW wireNb at hj
  by_cases h13 : i < 13
  · have hw : wirePos i = 1189 + 121 * i := by unfold wirePos; rw [if_pos (by omega)]
    have e : narrNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by
      unfold narrNodeOf; rw [dif_pos h13]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hj
    rw [hw, e]
    have hk : (1189 + 121 * i + j - 1189) / 121 = i := by omega
    have hm : (1189 + 121 * i + j - 1189) % 121 = j := by omega
    simp only [sigBit, show ¬ (1189 + 121 * i + j < 1189) by omega, show 1189 + 121 * i + j < 2762 by omega,
      ↓reduceIte, hk, hm, show i < STEP1_SLOTS by unfold STEP1_SLOTS; omega, ↓reduceDIte]
  · by_cases hR : i = 13
    · subst hR
      rw [if_pos rfl] at hj
      rw [show narrNodeOf p 13 = p.r.setWidth 129 from narrNodeOf_R p, BitVec.getLsbD_setWidth,
        show wirePos 13 = 2762 from rfl]
      simp only [sigBit, show ¬ (2762 + j < 1189) by omega, show ¬ (2762 + j < 2762) by omega,
        show 2762 + j < 2859 by omega, ↓reduceIte, Nat.add_sub_cancel_left, show j < 129 by omega,
        decide_true, Bool.true_and]
    · by_cases h139 : i < 139
      · have hw : wirePos i = 2859 + 122 * (i - 14) := by unfold wirePos; rw [if_neg (by omega), if_pos h139]
        have e : narrNodeOf p i = p.chains ⟨i - 14, by unfold CHAIN_SLOTS; omega⟩ := by
          unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_pos h139]
        rw [if_neg hR, if_neg (by omega), if_neg (by omega), if_pos h139] at hj
        rw [hw, e]
        have hk : (2859 + 122 * (i - 14) + j - 2859) / 122 = i - 14 := by omega
        have hm : (2859 + 122 * (i - 14) + j - 2859) % 122 = j := by omega
        simp only [sigBit, show ¬ (2859 + 122 * (i - 14) + j < 1189) by omega,
          show ¬ (2859 + 122 * (i - 14) + j < 2762) by omega, show ¬ (2859 + 122 * (i - 14) + j < 2859) by omega,
          show 2859 + 122 * (i - 14) + j < 18109 by omega, ↓reduceIte, hk, hm,
          show i - 14 < CHAIN_SLOTS by unfold CHAIN_SLOTS; omega, ↓reduceDIte]
      · have hw : wirePos i = 18109 + 121 * (i - 139) := by
          unfold wirePos; rw [if_neg (by omega), if_neg h139, if_pos hi]
        have e : narrNodeOf p i = p.merkle ⟨i - 139, by unfold MERKLE_SLOTS; omega⟩ := by
          unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_neg h139, dif_pos hi]
        have hj' : j < 121 ∧ 18109 + 121 * (i - 139) + j < 22991 := by
          rw [if_neg hR] at hj
          by_cases h179 : i = 179
          · rw [if_pos h179] at hj; subst h179; omega
          · rw [if_neg h179, if_neg (by omega), if_neg h139] at hj; omega
        rw [hw, e]
        have hk : (18109 + 121 * (i - 139) + j - 18109) / 121 = i - 139 := by omega
        have hm : (18109 + 121 * (i - 139) + j - 18109) % 121 = j := by omega
        simp only [sigBit, show ¬ (18109 + 121 * (i - 139) + j < 1189) by omega,
          show ¬ (18109 + 121 * (i - 139) + j < 2762) by omega, show ¬ (18109 + 121 * (i - 139) + j < 2859) by omega,
          show ¬ (18109 + 121 * (i - 139) + j < 18109) by omega, hj'.2,
          ↓reduceIte, hk, hm, show i - 139 < MERKLE_SLOTS by unfold MERKLE_SLOTS; omega, ↓reduceDIte]

theorem nodeLo0_getLsbD (N : Node) {j : Nat} (hj : j < 64) : (nodeLo0 N).getLsbD j = N.getLsbD j := by
  simp [nodeLo0, BitVec.getLsbD_extractLsb', hj]

theorem nodeLo1_getLsbD (N : Node) {j : Nat} (hj : j < 64) : (nodeLo1 N).getLsbD j = N.getLsbD (64 + j) := by
  rw [← BitVec.testBit_toNat, nodeLo1_toNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    BitVec.testBit_toNat]
  simp [hj, Nat.add_comm]

theorem nodeHi_getLsbD (N : Node) : (BitVec.ofNat 64 (nodeHiBit N)).getLsbD 0 = N.getLsbD 128 := by
  have hN := N.isLt
  rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by rw [nodeHiBit_eq_div]; omega), nodeHiBit_eq_div,
    ← BitVec.testBit_toNat, Nat.testBit_div_two_pow, Nat.zero_add]

theorem sigWin_one (sig : Bytes S_BYTES) (pos : Nat) : sigWin sig pos 1 = (sig.getLsbD pos).toNat := by
  unfold sigWin
  have h := Nat.testBit_div_two_pow (n := pos) sig.toNat 0
  rw [Nat.zero_add, BitVec.testBit_toNat, Nat.testBit_zero] at h
  cases hb : sig.getLsbD pos <;> rw [hb] at h <;> simp at h <;> simp <;> omega

/-! ### 7. Machine step helpers (shared by `SigUnpack` / `SigPack`) -/

theorem and_not1_of_even {w : Word} (h : w.toNat % 2 = 0) : w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0
    have hw0 : w.getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]
      exact decide_eq_false (by omega)
    rw [hw0]; simp
  · simp [hi0]

theorem pc_next (base : Word) (i : Nat) :
    base + BitVec.ofNat 64 (4 * i) + 4#64 = base + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
    show 4 * i + 4 = 4 * (i + 1) by ring]

/-- One `jal ra, target` (`call`) instruction at code index `idx`. -/
theorem jal_call {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off))) (target : Word)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 off = target)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx)) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = target ∧ v.getReg .x1 = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1] u v ∧ (∀ a, v.getMem a = u.getMem a) :=
  ⟨_, Steps.of_jal_ra_code hcode idx w off hw hdec _ _ (pc_next base idx) htgt u hpc, rfl,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp),
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]⟩

theorem step_lwu {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) {rd rs : Reg} (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.LWU rd rs 0#12))) (hrd : rd ≠ .x0)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx)) (hv : accessValid (u.getReg rs) 4 = true) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      v.getReg rd = (u.getWord32 (u.getReg rs)).zeroExtend 64 ∧
      RegsPreserved [rd] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hse : u.getReg rs + signExtend12 0#12 = u.getReg rs := by
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hf : fetch image u = some (.base (.LWU rd rs 0#12)) := by rw [CodeAt.fetch_at hcode idx w hw u hpc, hdec]
  have hst := Steps.of_lwu hf (by rw [hse]; exact hv)
  refine ⟨_, hst, ?_, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [hpc, pc_next]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hse]
  · exact (setReg_regsPreserved (by simp) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem step_lbu {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) {rd rs : Reg} (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.LBU rd rs 0#12))) (hrd : rd ≠ .x0)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx)) (hv : accessValid (u.getReg rs) 1 = true) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      v.getReg rd = (u.getByte (u.getReg rs)).zeroExtend 64 ∧
      RegsPreserved [rd] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hse : u.getReg rs + signExtend12 0#12 = u.getReg rs := by
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hf : fetch image u = some (.base (.LBU rd rs 0#12)) := by rw [CodeAt.fetch_at hcode idx w hw u hpc, hdec]
  have hst := Steps.of_lbu hf (by rw [hse]; exact hv)
  refine ⟨_, hst, ?_, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [hpc, pc_next]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hse]
  · exact (setReg_regsPreserved (by simp) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem step_sw {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) {rs1 rs2 : Reg} (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.SW rs1 rs2 0#12)))
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx)) (hv : accessValid (u.getReg rs1) 4 = true) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      (∀ a, v.getMem a = (u.setWord32 (u.getReg rs1) ((u.getReg rs2).truncate 32)).getMem a) ∧
      RegsPreserved [] u v := by
  have hse : u.getReg rs1 + signExtend12 0#12 = u.getReg rs1 := by
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hf : fetch image u = some (.base (.SW rs1 rs2 0#12)) := by rw [CodeAt.fetch_at hcode idx w hw u hpc, hdec]
  have hst := Steps.of_sw hf (by rw [hse]; exact hv)
  refine ⟨_, hst, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [hpc, pc_next]
  · intro a; rw [MachineState.getMem_setPC, hse]
  · exact (setWord32_regsPreserved [] u _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

theorem step_sb {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) {rs1 rs2 : Reg} {off : BitVec 12} (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.SB rs1 rs2 off)))
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx))
    (hv : accessValid (u.getReg rs1 + signExtend12 off) 1 = true) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      (∀ a, v.getMem a = (u.setByte (u.getReg rs1 + signExtend12 off) ((u.getReg rs2).truncate 8)).getMem a) ∧
      RegsPreserved [] u v := by
  have hf : fetch image u = some (.base (.SB rs1 rs2 off)) := by rw [CodeAt.fetch_at hcode idx w hw u hpc, hdec]
  have hst := Steps.of_sb hf hv
  refine ⟨_, hst, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [hpc, pc_next]
  · intro a; rw [MachineState.getMem_setPC]
  · exact (setByte_regsPreserved [] u _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

theorem getWord32_congr {u v : MachineState} (h : ∀ a, v.getMem a = u.getMem a) (a : Word) :
    v.getWord32 a = u.getWord32 a := by unfold MachineState.getWord32; rw [h]

theorem getByte_congr {u v : MachineState} (h : ∀ a, v.getMem a = u.getMem a) (a : Word) :
    v.getByte a = u.getByte a := by unfold MachineState.getByte; rw [h]

/-- A 32-bit store inside the dword-aligned range `[lo, hi)` leaves every dword outside it unchanged. -/
theorem setWord32_frame (s : MachineState) (a : Word) (v : BitVec 32) {lo hi : Nat} (hlo : lo ≤ a.toNat)
    (hhi : a.toNat < hi) (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0) (wa : Word) (hwa : wa.toNat < lo ∨ hi ≤ wa.toNat) :
    (s.setWord32 a v).getMem wa = s.getMem wa :=
  getMem_setWord32_ne s a v wa (by intro h; rw [h, alignToDword_toNat] at hwa; omega)

/-- A byte store inside the dword-aligned range `[lo, hi)` leaves every dword outside it unchanged. -/
theorem setByte_frame (s : MachineState) (a : Word) (b : BitVec 8) {lo hi : Nat} (hlo : lo ≤ a.toNat)
    (hhi : a.toNat < hi) (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0) (wa : Word) (hwa : wa.toNat < lo ∨ hi ≤ wa.toNat) :
    (s.setByte a b).getMem wa = s.getMem wa :=
  getMem_setByte_ne s a b wa (by intro h; rw [h, alignToDword_toNat] at hwa; omega)

theorem trunc32_zext32 (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (lt_trans w.isLt (by norm_num)), Nat.mod_eq_of_lt w.isLt]

/-- The `+64` field (`HP_RADIX`) of `HT_PARAMS[l]` holds `htMaxCtr l`: the only parameter-table field the codec
    reads (`ctr_radix`). The leader's `HtParamsTableAt` gives it (its `+64` conjunct); Carry1's `cinit` rewrites
    `+32..+56` and `+112` only. -/
def CtrRadixAt (s : MachineState) : Prop :=
  ∀ l < 4, s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64) = BitVec.ofNat 64 (htMaxCtr l)

theorem htRadix_addr_toNat {l : Nat} (hl : l < 4) :
    (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64).toNat = 0x2c00 + 128 * l + 64 := by
  rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl,
    bv_ofNat_add, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]

/-- `CtrRadixAt` survives any frame that keeps `[0x2c00, 0x2e00)`. -/
theorem CtrRadixAt.of_getMem {s t : MachineState} (h : CtrRadixAt s)
    (hm : ∀ a : Word, 0x2c00 ≤ a.toNat → a.toNat < 0x2e00 → t.getMem a = s.getMem a) : CtrRadixAt t := by
  intro l hl
  rw [hm _ (by rw [htRadix_addr_toNat hl]; omega) (by rw [htRadix_addr_toNat hl]; omega)]
  exact h l hl

theorem _root_.ShrincsGolfCandidate.Bgs4.Machine.Base.RegsPreserved.sigCat {c₁ c₂ : List Reg}
    {s t u : MachineState} (h₁ : RegsPreserved c₁ s t) (h₂ : RegsPreserved c₂ t u) :
    RegsPreserved (c₁ ++ c₂) s u :=
  h₁.trans h₂ (fun r h => List.mem_append_left _ h) (fun r h => List.mem_append_right _ h)

/-! ### 8. Shared stack / counter / compare helpers -/

/-- Stack precondition (as `bgs_edge_guard`): `sp` dword-aligned, above `WBUF` (`0x6000`), inside RAM. -/
def SpOK (sp : Word) : Prop := sp.toNat % 8 = 0 ∧ 0x6000 ≤ sp.toNat ∧ sp.toNat ≤ MEMORY_BYTES

/-- `CTRS[1 + l]` (`ADDR_CTRS + 8 (l + 1)`): hypertree counter `l`. -/
def ctrW (l : Nat) : Word := BitVec.ofNat 64 (0x1358 + 8 * l)

theorem ctrW_toNat {l : Nat} (hl : l < 4) : (ctrW l).toNat = 0x1358 + 8 * l := by
  unfold ctrW; rw [bv_ofNat_toNat_of_lt (by omega)]

theorem ctrW_eq_addr (l : Nat) : ctrW l = ADDR_CTRS + BitVec.ofNat 64 (8 * (l + 1)) := by
  unfold ctrW; rw [show ADDR_CTRS = BitVec.ofNat 64 0x1350 from rfl, bv_ofNat_add]; congr 1; omega

theorem bv_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

/-- `sltiu t0, s1, 139; sltiu t1, s1, 13; addi t, t0, 57; sub t, t, t1` (`kind_nb`) computes `wireNb s1`. -/
theorem kindNb_eval (i : Nat) (hi : i < 2 ^ 63) :
    BinOp.eval .sub (BinOp.eval .add (BinOp.eval .sltu (BitVec.ofNat 64 i) 139#64) 57#64)
      (BinOp.eval .sltu (BitVec.ofNat 64 i) 13#64) = BitVec.ofNat 64 (wireNb i) := by
  simp only [BinOp.eval]
  rw [show (139#64 : Word) = BitVec.ofNat 64 139 from rfl, show (13#64 : Word) = BitVec.ofNat 64 13 from rfl,
    bv_ult_ofNat (by omega) (by norm_num), bv_ult_ofNat (by omega) (by norm_num)]
  unfold wireNb
  by_cases h13 : i < 13
  · simp only [h13, show i < 139 by omega, decide_true, ↓reduceIte]; decide
  · by_cases h139 : i < 139
    · simp only [h13, h139, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]; decide
    · simp only [h13, h139, decide_false, ↓reduceIte, Bool.false_eq_true]; decide

/-- `sltiu t1, s1, 13` is the slot flag (`1` iff `i < 13`). -/
theorem sltu13_eval (i : Nat) (hi : i < 2 ^ 63) :
    BinOp.eval .sltu (BitVec.ofNat 64 i) 13#64 = BitVec.ofNat 64 (if i < 13 then 1 else 0) := by
  simp only [BinOp.eval]
  rw [show (13#64 : Word) = BitVec.ofNat 64 13 from rfl, bv_ult_ofNat (by omega) (by norm_num)]
  by_cases h13 : i < 13
  · simp only [h13, decide_true, ↓reduceIte]; rfl
  · simp only [h13, decide_false, ↓reduceIte, Bool.false_eq_true]; rfl

/-- `LimbsAt` survives a state with identical memory. -/
theorem LimbsAt.of_getMem' {u v : MachineState} {ls : List Nat} (h : LimbsAt u ls)
    (hm : ∀ a, v.getMem a = u.getMem a) : LimbsAt v ls := fun i hi => by rw [getWord32_congr hm]; exact h i hi

theorem setWord32_congr {u v : MachineState} (h : ∀ a, v.getMem a = u.getMem a) (A : Word) (x : BitVec 32)
    (a : Word) : (v.setWord32 A x).getMem a = (u.setWord32 A x).getMem a := by
  simp only [MachineState.setWord32]
  by_cases ha : a = alignToDword A
  · subst ha; simp only [MachineState.getMem_setMem_eq, h]
  · simp only [MachineState.getMem_setMem_ne ha, h]

theorem setByte_congr {u v : MachineState} (h : ∀ a, v.getMem a = u.getMem a) (A : Word) (x : BitVec 8)
    (a : Word) : (v.setByte A x).getMem a = (u.setByte A x).getMem a := by
  simp only [MachineState.setByte]
  by_cases ha : a = alignToDword A
  · subst ha; simp only [MachineState.getMem_setMem_eq, h]
  · simp only [MachineState.getMem_setMem_ne ha, h]


/-! ### 9. `ctr_radix` (both images, `5` words): `a0 = HT_PARAMS[s1] + 64 = htMaxCtr s1` -/

/-- `slli a0, s1, 7; lui t0, 3; add a0, a0, t0; ld a0, -960(a0); ret` (sign word `1,753`, verify word `1,270`). -/
def crLit : List (BitVec 32) := [0x00749513#32, 0x000032b7#32, 0x00550533#32, 0xc4053503#32, 0x00008067#32]

set_option maxRecDepth 100000 in
theorem crCode_sign : AutoLayout.SG_CODE_ctr_radix = crLit := rfl

set_option maxRecDepth 100000 in
theorem crCode_verify : AutoLayout.VR_CODE_ctr_radix = crLit := rfl

theorem codeAt_cr_sign : CodeAt signImage AutoLayout.SG_PC_ctr_radix crLit :=
  crCode_sign ▸ AutoLayout.codeAt_SG_ctr_radix

theorem codeAt_cr_verify : CodeAt verifyImage AutoLayout.VR_PC_ctr_radix crLit :=
  crCode_verify ▸ AutoLayout.codeAt_VR_ctr_radix

def crBlk : List (BitVec 32) := crLit.take 4
shrincs_block crSym := symRun {} crBlk 0x1000#64 8
theorem crIndep : allPcIndep crBlk = true := rfl
theorem crPres : regFilePreserved [.x5, .x10] crSym.res.st.regs = true := rfl
theorem crMem : crSym.res.st.mem = [] := rfl

/-- `ctr_radix`'s load address: `(s1 << 7) + 0x3000 - 960 = HT_PARAMS[s1] + 64`. -/
theorem cr_addr (l : Nat) :
    (BitVec.ofNat 64 l <<< 7) + 11328#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64 := by
  rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add,
    show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add,
    show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  rw [show l * 2 ^ 7 + 11328 = 0x2c00 + 128 * l + 64 by omega]

/-- **`ctr_radix` spec**: with `s1 = l < 4` and `CtrRadixAt`, returns `a0 = htMaxCtr l` in `5` steps / cycles;
    clobbers `t0`, `a0` only, writes nothing. -/
theorem ctrRadix_spec {image : Image} {base : Word} (hcode : CodeAt image base crLit) (s : MachineState)
    (hpc : s.pc = base) {l : Nat} (hl : l < 4) (h9 : s.getReg .x9 = BitVec.ofNat 64 l) (ht : CtrRadixAt s) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (htMaxCtr l) ∧ RegsPreserved [.x5, .x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hobl : crSym.res.obligs s := by
    simp only [Result.obligs, crSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7]
    rw [cr_addr]
    exact accessValid_of_nat _ 8 (by rw [htRadix_addr_toNat hl]; unfold MEMORY_BYTES; omega)
      (by rw [htRadix_addr_toNat hl]; omega)
  have hsub : CodeAt image base crBlk := by
    have := CodeAt.sub hcode 0 4 (by decide); simpa [crBlk] using this
  have hst := symRun_reloc crSym crIndep hsub s hpc hobl
  set u := crSym.res.st.toState s (crSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hr : RegsPreserved [.x5, .x10] s u := SymState.regsPreserved crPres s _
  have hm : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil crMem s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 4) := by
    simp only [hu, SymState.toState_pc, crSym.res, E.eval]; exact bv_reloc_pc0 base 16#64
  have hret := Steps.of_ret hcode 4 rfl u hupc
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hr .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, crSym.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [cr_addr]; exact ht l hl
  · intro r hr'; rw [MachineState.getReg_setPC]; exact hr r hr'
  · intro a; rw [MachineState.getMem_setPC, hm]

/-! ### 10. `node_split` (sign, `26` words): the five digits of the quotient `x >> 58` of a node

`a4 = lo0`, `a5 = lo1` (the node's two low dwords), `a2 = out`: `q = (lo1 >> 58) · 2^64 + ((lo0 >> 58) | (lo1 << 6))`
is divided by `T0` (`divmod128_64`), then by `T1 = T0`, `T2`, `T3 = T2` (`divu` / `remu`); the four remainders and
the last quotient go to `out[0..4]`. Used by `hdig` (`pack_sig`'s digit `182`) and by `tsetup`. -/

def nsLit : List (BitVec 32) := [0xff010113#32, 0x00113023#32, 0x00060693#32, 0x03a75593#32, 0x00679293#32,
  0x0055e5b3#32, 0x03a7d513#32, 0x0000e637#32, 0x2f360613#32, 0x44c000ef#32, 0x00b6b023#32, 0x02c57333#32,
  0x0066b423#32, 0x02c55533#32, 0x0000d2b7#32, 0x58a28293#32, 0x02557333#32, 0x0066b823#32, 0x02555533#32,
  0x02557333#32, 0x0066bc23#32, 0x02555533#32, 0x02a6b023#32, 0x00013083#32, 0x01010113#32, 0x00008067#32]

set_option maxRecDepth 100000 in
theorem nsCode_eq : AutoLayout.SG_CODE_node_split = nsLit := rfl

theorem codeAt_ns : CodeAt signImage AutoLayout.SG_PC_node_split nsLit :=
  nsCode_eq ▸ AutoLayout.codeAt_SG_node_split

abbrev NSB : Word := AutoLayout.SG_PC_node_split
abbrev pcN (k : Nat) : Word := NSB + BitVec.ofNat 64 (4 * k)

def nsB0 : List (BitVec 32) := (nsLit.drop 0).take 9
shrincs_block nsS0 := symRun {} nsB0 0x1000#64 13
theorem nsI0 : allPcIndep nsB0 = true := rfl
theorem nsP0 : regFilePreserved [.x2, .x5, .x10, .x11, .x12, .x13] nsS0.res.st.regs = true := rfl
def nsB10 : List (BitVec 32) := (nsLit.drop 10).take 1
shrincs_block nsS10 := symRun {} nsB10 0x1000#64 5
theorem nsI10 : allPcIndep nsB10 = true := rfl
theorem nsP10 : regFilePreserved [] nsS10.res.st.regs = true := rfl
def nsB11 : List (BitVec 32) := (nsLit.drop 11).take 2
shrincs_block nsS11 := symRun {} nsB11 0x1000#64 6
theorem nsI11 : allPcIndep nsB11 = true := rfl
theorem nsP11 : regFilePreserved [.x6] nsS11.res.st.regs = true := rfl
def nsB13 : List (BitVec 32) := (nsLit.drop 13).take 5
shrincs_block nsS13 := symRun {} nsB13 0x1000#64 9
theorem nsI13 : allPcIndep nsB13 = true := rfl
theorem nsP13 : regFilePreserved [.x5, .x6, .x10] nsS13.res.st.regs = true := rfl
def nsB18 : List (BitVec 32) := (nsLit.drop 18).take 3
shrincs_block nsS18 := symRun {} nsB18 0x1000#64 7
theorem nsI18 : allPcIndep nsB18 = true := rfl
theorem nsP18 : regFilePreserved [.x6, .x10] nsS18.res.st.regs = true := rfl
def nsB21 : List (BitVec 32) := (nsLit.drop 21).take 2
shrincs_block nsS21 := symRun {} nsB21 0x1000#64 6
theorem nsI21 : allPcIndep nsB21 = true := rfl
theorem nsP21 : regFilePreserved [.x10] nsS21.res.st.regs = true := rfl
def nsB23 : List (BitVec 32) := (nsLit.drop 23).take 2
shrincs_block nsS23 := symRun {} nsB23 0x1000#64 6
theorem nsI23 : allPcIndep nsB23 = true := rfl
theorem nsP23 : regFilePreserved [.x1, .x2] nsS23.res.st.regs = true := rfl
theorem nsM23 : nsS23.res.st.mem = [] := rfl

/-- The `128`-bit dividend `node_split` hands to `divmod128_64`: `(lo1 >> 58) · 2^64 + ((lo0 >> 58) | (lo1 << 6))`. -/
def nsQ (lo0 lo1 : Nat) : Nat := lo1 / 2 ^ 58 * 2 ^ 64 + (lo0 / 2 ^ 58 + lo1 * 2 ^ 6 % 2 ^ 64)

/-- `node_split`'s outputs on the dividend `X`: the remainders by `T0, T1 = T0, T2, T3 = T2`, then the quotient. -/
def nsOut (X : Nat) : Nat → Nat
  | 0 => X % 58099
  | 1 => X / 58099 % 58099
  | 2 => X / 58099 / 58099 % 54666
  | 3 => X / 58099 / 58099 / 54666 % 54666
  | _ => X / 58099 / 58099 / 54666 / 54666

/-- Exact steps of `node_split` (cycles: `+ 18`, its three `divu` and three `remu`). -/
def nsCost (lo0 lo1 : Nat) : Nat := 543 + 2 * dmOnes (nsQ lo0 lo1 / 58099) 64

def nodeSplitClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13]

theorem nsQ_eq {lo0 lo1 : Nat} (h0 : lo0 < 2 ^ 64) (h1 : lo1 < 2 ^ 64) :
    nsQ lo0 lo1 = (lo0 + 2 ^ 64 * lo1) / 2 ^ 58 := by
  unfold nsQ; omega

theorem nsQ_lo_bv {lo0 lo1 : Nat} (h0 : lo0 < 2 ^ 64) (h1 : lo1 < 2 ^ 64) :
    (BitVec.ofNat 64 lo0 >>> 58) ||| (BitVec.ofNat 64 lo1 <<< 6) =
      BitVec.ofNat 64 (lo0 / 2 ^ 58 + lo1 * 2 ^ 6 % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have hx : (BitVec.ofNat 64 lo0 >>> 58).toNat = lo0 / 2 ^ 58 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt h0]
  rw [bv_or_shl_toNat _ _ 6 (by norm_num) (by rw [hx]; omega), hx, bv_ofNat_toNat_of_lt h1,
    bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem ns_valid {out k : Nat} (hal : out % 8 = 0) (hhi : out + 40 ≤ 0x5000) (hk : k ≤ 32) (hk8 : k % 8 = 0) :
    accessValid (BitVec.ofNat 64 (out + k)) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

theorem ns_valid0 {out : Nat} (hal : out % 8 = 0) (hhi : out + 40 ≤ 0x5000) :
    accessValid (BitVec.ofNat 64 out) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

/-- A store of one `node_split` output: the earlier outputs stay, the new one is written. -/
theorem ns_store {u v : MachineState} {out m : Nat} (vals : Nat → Nat) (val : Word) (hout : out + 40 < 2 ^ 64)
    (hm5 : m < 5) (hm : ∀ a, v.getMem a = if a = BitVec.ofNat 64 (out + 8 * m) then val else u.getMem a)
    (hprev : ∀ j < m, u.getMem (BitVec.ofNat 64 (out + 8 * j)) = BitVec.ofNat 64 (vals j))
    (hval : val = BitVec.ofNat 64 (vals m)) :
    (∀ j < m + 1, v.getMem (BitVec.ofNat 64 (out + 8 * j)) = BitVec.ofNat 64 (vals j)) ∧
    (∀ a : Word, (a.toNat < out ∨ out + 40 ≤ a.toNat) → v.getMem a = u.getMem a) := by
  refine ⟨fun j hj => ?_, fun a ha => ?_⟩
  · rw [hm]
    by_cases hjm : j = m
    · subst hjm; rw [if_pos rfl, hval]
    · rw [if_neg (fun he => hjm (by
        have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega))]
      exact hprev j (by omega)
  · rw [hm, if_neg (fun he => by rw [he, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]


theorem sp16_toNat {sp : Word} (hl : 16 ≤ sp.toNat) : (sp + 0xfffffffffffffff0#64).toNat = sp.toNat - 16 := by
  have hc : (0xfffffffffffffff0#64 : Word).toNat = 18446744073709551600 := rfl
  rw [BitVec.toNat_add, hc]; have := sp.isLt; omega

/-- `node_split`'s stack precondition: `sp` dword-aligned, its slot `sp - 16` above `WBUF` (`[0x5000, …)`), in RAM. -/
def NsSpOK (sp : Word) : Prop := sp.toNat % 8 = 0 ∧ 0x5010 ≤ sp.toNat ∧ sp.toNat ≤ MEMORY_BYTES

theorem NsSpOK.of_spOK {sp : Word} (h : SpOK sp) : NsSpOK sp := ⟨h.1, by have := h.2.1; omega, h.2.2⟩

set_option maxHeartbeats 1000000 in
/-- `node_split` words `0..9` and the `divmod128_64` call: back at word `10` with `a0 = X / T0`, `a1 = X mod T0`. -/
theorem ns_head (s : MachineState) (hpc : s.pc = pcN 0) (lo0 lo1 : Nat)
    (h0 : lo0 < 2 ^ 64) (h1 : lo1 < 2 ^ 64) (ha4 : s.getReg .x14 = BitVec.ofNat 64 lo0)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 lo1) (out : Nat) (hout : s.getReg .x12 = BitVec.ofNat 64 out)
    (hsp : NsSpOK (s.getReg .x2)) :
    ∃ u, Steps signImage s (10 + (517 + 2 * dmOnes (nsQ lo0 lo1 / 58099) 64))
        (10 + (517 + 2 * dmOnes (nsQ lo0 lo1 / 58099) 64)) u ∧ u.pc = pcN 10 ∧
      u.getReg .x10 = BitVec.ofNat 64 (nsQ lo0 lo1 / 58099) ∧
      u.getReg .x11 = BitVec.ofNat 64 (nsQ lo0 lo1 % 58099) ∧
      u.getReg .x12 = BitVec.ofNat 64 58099 ∧ u.getReg .x13 = BitVec.ofNat 64 out ∧
      u.getReg .x2 = s.getReg .x2 + 0xfffffffffffffff0#64 ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x10, .x11, .x12, .x13] s u ∧
      (∀ a, u.getMem a = if a = s.getReg .x2 + 0xfffffffffffffff0#64 then s.getReg .x1 else s.getMem a) := by
  obtain ⟨hspa, hspl, hsph⟩ := hsp
  have hsp16 := sp16_toNat (show 16 ≤ (s.getReg .x2).toNat by omega)
  have h58 : (58#64 : Word).toNat % 64 = 58 := rfl
  have h6 : (6#64 : Word).toNat % 64 = 6 := rfl
  have hhi64 : lo1 / 2 ^ 58 < 58099 := by omega
  have hobl0 : nsS0.res.obligs s := by
    simp only [Result.obligs, nsS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact accessValid_of_nat _ 8 (by rw [hsp16]; omega) (by rw [hsp16]; omega)
  have hst0 := symRun_reloc nsS0 nsI0 (CodeAt.sub codeAt_ns 0 9 (by decide)) s hpc hobl0
  set u0 := nsS0.res.st.toState s (nsS0.res.pc.eval s + (pcN 0 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcN 9 := by simp only [hu0, SymState.toState_pc, nsS0.res, E.eval]; decide
  have hr0 : RegsPreserved [.x2, .x5, .x10, .x11, .x12, .x13] s u0 := SymState.regsPreserved nsP0 s _
  have hm0 : ∀ a, u0.getMem a = if a = s.getReg .x2 + 0xfffffffffffffff0#64 then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu0, SymState.toState_getMem, nsS0.res, memEval, Addr.eval, E.eval] <;> try rfl
  have hu0x2 : u0.getReg .x2 = s.getReg .x2 + 0xfffffffffffffff0#64 := by
    simp only [hu0, SymState.toState_getReg, nsS0.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu0x13 : u0.getReg .x13 = BitVec.ofNat 64 out := by
    simp only [hu0, SymState.toState_getReg, nsS0.res, RegFile.get, E.eval, BinOp.eval, hout] <;> try rfl
  have hu0x10 : u0.getReg .x10 = BitVec.ofNat 64 (lo1 / 2 ^ 58) := by
    simp only [hu0, SymState.toState_getReg, nsS0.res, RegFile.get, E.eval, BinOp.eval, ha5, h58]
    exact bv_ofNat_shr h1
  have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 (lo0 / 2 ^ 58 + lo1 * 2 ^ 6 % 2 ^ 64) := by
    simp only [hu0, SymState.toState_getReg, nsS0.res, RegFile.get, E.eval, BinOp.eval, ha4, ha5, h58, h6]
    exact nsQ_lo_bv h0 h1
  have hu0x12 : u0.getReg .x12 = BitVec.ofNat 64 58099 := by
    simp only [hu0, SymState.toState_getReg, nsS0.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, hra1, hr1, hm1⟩ := jal_call codeAt_ns 9 0x44c000ef#32 0x44c#21 rfl rfl _
    (show pcN 9 + signExtend21 0x44c#21 = AutoLayout.SG_PC_divmod128_64 by decide) u0 hu0pc
  obtain ⟨u2, hs2, hpc2, hq2, hrm2, hr2, hm2⟩ := dm128_spec codeAt_divmod128_64_sign (lo1 / 2 ^ 58)
    (lo0 / 2 ^ 58 + lo1 * 2 ^ 6 % 2 ^ 64) 58099 hhi64 (by norm_num) (by omega) u1 hpc1
    (by rw [hr1 .x10 (by decide), hu0x10]) (by rw [hr1 .x11 (by decide), hu0x11])
    (by rw [hr1 .x12 (by decide), hu0x12])
  have hr02 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11] u0 u2 := hr1.trans hr2 (by decide) (by decide)
  refine ⟨u2, Steps.of_eq ((Steps.of_eq hst0 rfl rfl : Steps signImage s 9 9 u0).trans (hs1.trans hs2))
      (by unfold nsQ; omega) (by unfold nsQ; omega), ?_, hq2, hrm2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc2, hra1]; exact and_not1_of_even (by decide)
  · rw [hr02 .x12 (by decide), hu0x12]
  · rw [hr02 .x13 (by decide), hu0x13]
  · rw [hr02 .x2 (by decide), hu0x2]
  · exact (hr0.trans hr02 (by decide) (by decide))
  · intro a; rw [hm2, hm1, hm0]

set_option maxHeartbeats 1000000 in
/-- `node_split` words `10..22`: the five stores. -/
theorem ns_body (u : MachineState) (hpc : u.pc = pcN 10) (X out : Nat) (hX : X < 58099 * 2 ^ 64)
    (hal : out % 8 = 0) (hhi : out + 40 ≤ 0x5000)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 (X / 58099)) (h11 : u.getReg .x11 = BitVec.ofNat 64 (X % 58099))
    (h12 : u.getReg .x12 = BitVec.ofNat 64 58099) (h13 : u.getReg .x13 = BitVec.ofNat 64 out) :
    ∃ v, Steps signImage u 13 31 v ∧ v.pc = pcN 23 ∧
      (∀ k < 5, v.getMem (BitVec.ofNat 64 (out + 8 * k)) = BitVec.ofNat 64 (nsOut X k)) ∧
      RegsPreserved [.x5, .x6, .x10] u v ∧
      (∀ a : Word, (a.toNat < out ∨ out + 40 ≤ a.toNat) → v.getMem a = u.getMem a) := by
  have hQ0 : X / 58099 < 2 ^ 64 := by omega
  -- word 10: `sd a1, 0(a3)` (`d0`)
  have hst3 := symRun_reloc nsS10 nsI10 (CodeAt.sub codeAt_ns 10 1 (by decide)) u hpc (by
    simp only [Result.obligs, nsS10.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h13,
      BitVec.add_zero]
    first | exact ns_valid0 hal hhi | exact ns_valid (k := 0) hal hhi (by norm_num) (by norm_num))
  set u3 := nsS10.res.st.toState u (nsS10.res.pc.eval u + (pcN 10 - 0x1000#64)) with hu3
  have hu3pc : u3.pc = pcN 11 := by simp only [hu3, SymState.toState_pc, nsS10.res, E.eval]; decide
  have hr3 : RegsPreserved [] u u3 := SymState.regsPreserved nsP10 u _
  have hm3 : ∀ a, u3.getMem a = if a = BitVec.ofNat 64 (out + 8 * 0) then BitVec.ofNat 64 (nsOut X 0)
      else u.getMem a := by
    intro a; simp only [hu3, SymState.toState_getMem, nsS10.res, memEval, Addr.eval, E.eval, BinOp.eval, h13,
      h11, BitVec.add_zero] <;> try rfl
  obtain ⟨hv3, hf3⟩ := ns_store (out := out) (m := 0) (nsOut X) _ (by omega) (by norm_num) hm3
    (fun j hj => by omega) rfl
  have hu3x13 : u3.getReg .x13 = BitVec.ofNat 64 out := by rw [hr3 .x13 (by simp), h13]
  -- words 11..12: `remu t1, a0, a2; sd t1, 8(a3)` (`d1`)
  have hu3x10 : u3.getReg .x10 = BitVec.ofNat 64 (X / 58099) := by rw [hr3 .x10 (by simp), h10]
  have hu3x12 : u3.getReg .x12 = BitVec.ofNat 64 58099 := by rw [hr3 .x12 (by simp), h12]
  have hst4 := symRun_reloc nsS11 nsI11 (CodeAt.sub codeAt_ns 11 2 (by decide)) u3 hu3pc (by
    simp only [Result.obligs, nsS11.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu3x13, bv_ofNat_add]
    exact ns_valid hal hhi (by norm_num) (by norm_num))
  set u4 := nsS11.res.st.toState u3 (nsS11.res.pc.eval u3 + (pcN 11 - 0x1000#64)) with hu4
  have hu4pc : u4.pc = pcN 13 := by simp only [hu4, SymState.toState_pc, nsS11.res, E.eval]; decide
  have hr4 : RegsPreserved [.x6] u3 u4 := SymState.regsPreserved nsP11 u3 _
  have hrem1 : rv64_remu (BitVec.ofNat 64 (X / 58099)) (BitVec.ofNat 64 58099) =
      BitVec.ofNat 64 (X / 58099 % 58099) := rv64_remu_ofNat' _ _ hQ0 (by norm_num) (by norm_num)
  have hm4 : ∀ a, u4.getMem a = if a = BitVec.ofNat 64 (out + 8 * 1) then BitVec.ofNat 64 (nsOut X 1)
      else u3.getMem a := by
    intro a; simp only [hu4, SymState.toState_getMem, nsS11.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu3x13, hu3x10, hu3x12, bv_ofNat_add, hrem1] <;> try rfl
  obtain ⟨hv4, hf4⟩ := ns_store (out := out) (m := 1) (nsOut X) _ (by omega) (by norm_num) hm4 hv3 rfl
  have hu4x13 : u4.getReg .x13 = BitVec.ofNat 64 out := by rw [hr4 .x13 (by decide), hu3x13]
  have hu4x10 : u4.getReg .x10 = BitVec.ofNat 64 (X / 58099) := by rw [hr4 .x10 (by decide), hu3x10]
  have hu4x12 : u4.getReg .x12 = BitVec.ofNat 64 58099 := by rw [hr4 .x12 (by decide), hu3x12]
  -- words 13..17: `divu a0, a0, a2; li t0, T2; remu t1, a0, t0; sd t1, 16(a3)` (`d2`)
  have hst5 := symRun_reloc nsS13 nsI13 (CodeAt.sub codeAt_ns 13 5 (by decide)) u4 hu4pc (by
    simp only [Result.obligs, nsS13.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu4x13, bv_ofNat_add]
    exact ns_valid hal hhi (by norm_num) (by norm_num))
  set u5 := nsS13.res.st.toState u4 (nsS13.res.pc.eval u4 + (pcN 13 - 0x1000#64)) with hu5
  have hu5pc : u5.pc = pcN 18 := by simp only [hu5, SymState.toState_pc, nsS13.res, E.eval]; decide
  have hr5 : RegsPreserved [.x5, .x6, .x10] u4 u5 := SymState.regsPreserved nsP13 u4 _
  have hdiv1 : rv64_divu (BitVec.ofNat 64 (X / 58099)) (BitVec.ofNat 64 58099) =
      BitVec.ofNat 64 (X / 58099 / 58099) := rv64_divu_ofNat' _ _ hQ0 (by norm_num) (by norm_num)
  have hrem2 : rv64_remu (BitVec.ofNat 64 (X / 58099 / 58099)) (BitVec.ofNat 64 54666) =
      BitVec.ofNat 64 (X / 58099 / 58099 % 54666) := rv64_remu_ofNat' _ _ (by omega) (by norm_num) (by norm_num)
  have hm5 : ∀ a, u5.getMem a = if a = BitVec.ofNat 64 (out + 8 * 2) then BitVec.ofNat 64 (nsOut X 2)
      else u4.getMem a := by
    intro a; simp only [hu5, SymState.toState_getMem, nsS13.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu4x13, hu4x10, hu4x12, bv_ofNat_add, hdiv1]
    first | (rw [hrem2]; rfl) | rfl | (simp only [show (54666#64 : Word) = BitVec.ofNat 64 54666 from rfl, hrem2]; rfl)
  obtain ⟨hv5, hf5⟩ := ns_store (out := out) (m := 2) (nsOut X) _ (by omega) (by norm_num) hm5 hv4 rfl
  have hu5x10 : u5.getReg .x10 = BitVec.ofNat 64 (X / 58099 / 58099) := by
    simp only [hu5, SymState.toState_getReg, nsS13.res, RegFile.get, E.eval, BinOp.eval, hu4x10, hu4x12, hdiv1]
  have hu5x5 : u5.getReg .x5 = BitVec.ofNat 64 54666 := by
    simp only [hu5, SymState.toState_getReg, nsS13.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu5x13 : u5.getReg .x13 = BitVec.ofNat 64 out := by rw [hr5 .x13 (by decide), hu4x13]
  -- words 18..20: `divu a0, a0, t0; remu t1, a0, t0; sd t1, 24(a3)` (`d3`)
  have hst6 := symRun_reloc nsS18 nsI18 (CodeAt.sub codeAt_ns 18 3 (by decide)) u5 hu5pc (by
    simp only [Result.obligs, nsS18.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu5x13, bv_ofNat_add]
    exact ns_valid hal hhi (by norm_num) (by norm_num))
  set u6 := nsS18.res.st.toState u5 (nsS18.res.pc.eval u5 + (pcN 18 - 0x1000#64)) with hu6
  have hu6pc : u6.pc = pcN 21 := by simp only [hu6, SymState.toState_pc, nsS18.res, E.eval]; decide
  have hr6 : RegsPreserved [.x6, .x10] u5 u6 := SymState.regsPreserved nsP18 u5 _
  have hdiv2 : rv64_divu (BitVec.ofNat 64 (X / 58099 / 58099)) (BitVec.ofNat 64 54666) =
      BitVec.ofNat 64 (X / 58099 / 58099 / 54666) := rv64_divu_ofNat' _ _ (by omega) (by norm_num) (by norm_num)
  have hrem3 : rv64_remu (BitVec.ofNat 64 (X / 58099 / 58099 / 54666)) (BitVec.ofNat 64 54666) =
      BitVec.ofNat 64 (X / 58099 / 58099 / 54666 % 54666) :=
    rv64_remu_ofNat' _ _ (by omega) (by norm_num) (by norm_num)
  have hm6 : ∀ a, u6.getMem a = if a = BitVec.ofNat 64 (out + 8 * 3) then BitVec.ofNat 64 (nsOut X 3)
      else u5.getMem a := by
    intro a; simp only [hu6, SymState.toState_getMem, nsS18.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu5x13, hu5x10, hu5x5, bv_ofNat_add, hdiv2, hrem3] <;> try rfl
  obtain ⟨hv6, hf6⟩ := ns_store (out := out) (m := 3) (nsOut X) _ (by omega) (by norm_num) hm6 hv5 rfl
  have hu6x10 : u6.getReg .x10 = BitVec.ofNat 64 (X / 58099 / 58099 / 54666) := by
    simp only [hu6, SymState.toState_getReg, nsS18.res, RegFile.get, E.eval, BinOp.eval, hu5x10, hu5x5, hdiv2]
  have hu6x5 : u6.getReg .x5 = BitVec.ofNat 64 54666 := by rw [hr6 .x5 (by decide), hu5x5]
  have hu6x13 : u6.getReg .x13 = BitVec.ofNat 64 out := by rw [hr6 .x13 (by decide), hu5x13]
  -- words 21..22: `divu a0, a0, t0; sd a0, 32(a3)` (`sq`)
  have hst7 := symRun_reloc nsS21 nsI21 (CodeAt.sub codeAt_ns 21 2 (by decide)) u6 hu6pc (by
    simp only [Result.obligs, nsS21.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu6x13, bv_ofNat_add]
    exact ns_valid hal hhi (by norm_num) (by norm_num))
  set u7 := nsS21.res.st.toState u6 (nsS21.res.pc.eval u6 + (pcN 21 - 0x1000#64)) with hu7
  have hu7pc : u7.pc = pcN 23 := by simp only [hu7, SymState.toState_pc, nsS21.res, E.eval]; decide
  have hr7 : RegsPreserved [.x10] u6 u7 := SymState.regsPreserved nsP21 u6 _
  have hdiv3 : rv64_divu (BitVec.ofNat 64 (X / 58099 / 58099 / 54666)) (BitVec.ofNat 64 54666) =
      BitVec.ofNat 64 (X / 58099 / 58099 / 54666 / 54666) :=
    rv64_divu_ofNat' _ _ (by omega) (by norm_num) (by norm_num)
  have hm7 : ∀ a, u7.getMem a = if a = BitVec.ofNat 64 (out + 8 * 4) then BitVec.ofNat 64 (nsOut X 4)
      else u6.getMem a := by
    intro a; simp only [hu7, SymState.toState_getMem, nsS21.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu6x13, hu6x10, hu6x5, bv_ofNat_add, hdiv3] <;> try rfl
  obtain ⟨hv7, hf7⟩ := ns_store (out := out) (m := 4) (nsOut X) _ (by omega) (by norm_num) hm7 hv6 rfl
  refine ⟨u7, Steps.of_eq ((((hst3.trans hst4).trans hst5).trans hst6).trans hst7) rfl rfl, hu7pc, hv7,
    ((((hr3.trans hr4 (c := [.x6]) (by simp) (fun _ h => h)).trans hr5 (c := [.x5, .x6, .x10]) (by decide)
      (fun _ h => h)).trans hr6 (c := [.x5, .x6, .x10]) (fun _ h => h) (by decide)).trans hr7
      (c := [.x5, .x6, .x10]) (fun _ h => h) (by decide)), fun a ha => ?_⟩
  rw [hf7 a ha, hf6 a ha, hf5 a ha, hf4 a ha, hf3 a ha]

/-- `node_split` words `23..25`: `ld ra, 0(sp); addi sp, sp, 16; ret`. -/
theorem ns_tail (u : MachineState) (hpc : u.pc = pcN 23) (hsp : 0x5000 ≤ (u.getReg .x2).toNat + 16)
    (hsp8 : (u.getReg .x2).toNat % 8 = 0) (hsph : (u.getReg .x2).toNat + 8 ≤ MEMORY_BYTES) :
    ∃ v, Steps signImage u 3 3 v ∧ v.pc = u.getMem (u.getReg .x2) &&& ~~~1#64 ∧
      v.getReg .x1 = u.getMem (u.getReg .x2) ∧ v.getReg .x2 = u.getReg .x2 + 16#64 ∧
      RegsPreserved [.x1, .x2] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst8 := symRun_reloc nsS23 nsI23 (CodeAt.sub codeAt_ns 23 2 (by decide)) u hpc (by
    simp only [Result.obligs, nsS23.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    exact accessValid_of_nat _ 8 hsph hsp8)
  set u8 := nsS23.res.st.toState u (nsS23.res.pc.eval u + (pcN 23 - 0x1000#64)) with hu8
  have hu8pc : u8.pc = NSB + BitVec.ofNat 64 (4 * 25) := by
    simp only [hu8, SymState.toState_pc, nsS23.res, E.eval]; decide
  have hr8 : RegsPreserved [.x1, .x2] u u8 := SymState.regsPreserved nsP23 u _
  have hm8 : ∀ a, u8.getMem a = u.getMem a := SymState.memEq_of_nil nsM23 u _
  have hu8x1 : u8.getReg .x1 = u.getMem (u.getReg .x2) := by
    simp only [hu8, SymState.toState_getReg, nsS23.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
  have hu8x2 : u8.getReg .x2 = u.getReg .x2 + 16#64 := by
    simp only [hu8, SymState.toState_getReg, nsS23.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hret := Steps.of_ret codeAt_ns 25 rfl u8 hu8pc
  refine ⟨_, Steps.of_eq (hst8.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change u8.getReg .x1 &&& ~~~1#64 = _; rw [hu8x1]
  · rw [MachineState.getReg_setPC, hu8x1]
  · rw [MachineState.getReg_setPC, hu8x2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hr8 r hr
  · intro a; rw [MachineState.getMem_setPC, hm8]

/-- **`node_split` spec** (sign image, called with `ra`, an `NsSpOK` stack, `a4 = lo0`, `a5 = lo1`, `a2 = out` with
    `out` dword-aligned in `[0x2000, 0x5000 - 40]`): writes `nsOut (nsQ lo0 lo1) k` at `out + 8k` (`k < 5`), returns
    to `ra` with `a3 = out`, in exactly `nsCost lo0 lo1` steps (`+ 18` cycles). Writes only `[out, out + 40)` and
    the dword `sp - 16`; clobbers `nodeSplitClob` only (`ra`, `sp` restored). For `x < 2^128`,
    `nsQ (x mod 2^64) (x / 2^64 mod 2^64) = x >> 58` (`nsQ_eq`). -/
theorem nodeSplit_spec (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_node_split) (lo0 lo1 : Nat)
    (h0 : lo0 < 2 ^ 64) (h1 : lo1 < 2 ^ 64) (ha4 : s.getReg .x14 = BitVec.ofNat 64 lo0)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 lo1) (out : Nat) (hout : s.getReg .x12 = BitVec.ofNat 64 out)
    (hal : out % 8 = 0) (hlo : 0x2000 ≤ out) (hhi : out + 40 ≤ 0x5000) (hsp : NsSpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s (nsCost lo0 lo1) (nsCost lo0 lo1 + 18) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ k < 5, t.getMem (BitVec.ofNat 64 (out + 8 * k)) = BitVec.ofNat 64 (nsOut (nsQ lo0 lo1) k)) ∧
      t.getReg .x13 = BitVec.ofNat 64 out ∧ RegsPreserved nodeSplitClob s t ∧
      (∀ a : Word, (a.toNat < out ∨ out + 40 ≤ a.toNat) → a.toNat + 16 ≠ (s.getReg .x2).toNat →
        t.getMem a = s.getMem a) := by
  obtain ⟨hspa, hspl, hsph⟩ := hsp
  have hsp16 := sp16_toNat (show 16 ≤ (s.getReg .x2).toNat by omega)
  obtain ⟨u, hs1, hpc1, h10, h11, h12, h13, h2, hr1, hm1⟩ :=
    ns_head s (by rw [hpc]; rfl) lo0 lo1 h0 h1 ha4 ha5 out hout ⟨hspa, hspl, hsph⟩
  obtain ⟨v, hs2, hpc2, hv, hr2, hf2⟩ := ns_body u hpc1 (nsQ lo0 lo1) out (by unfold nsQ; omega) hal hhi h10 h11 h12 h13
  have hv2 : v.getReg .x2 = s.getReg .x2 + 0xfffffffffffffff0#64 := by rw [hr2 .x2 (by decide), h2]
  have hsave : v.getMem (v.getReg .x2) = s.getReg .x1 := by
    rw [hv2, hf2 _ (Or.inr (by rw [hsp16]; omega)), hm1, if_pos rfl]
  obtain ⟨t, hs3, hpc3, ht1, ht2, hr3, hm3⟩ := ns_tail v hpc2 (by rw [hv2, hsp16]; omega)
    (by rw [hv2, hsp16]; omega) (by rw [hv2, hsp16]; omega)
  refine ⟨t, Steps.of_eq ((hs1.trans hs2).trans hs3) (by unfold nsCost; omega) (by unfold nsCost; omega),
    by rw [hpc3, hsave], fun k hk => by rw [hm3]; exact hv k hk,
    by rw [hr3 .x13 (by decide), hr2 .x13 (by decide), h13], fun r hr => ?_, fun a ha hne => ?_⟩
  · by_cases e1 : r = .x1
    · subst e1; rw [ht1, hsave]
    · by_cases e2 : r = .x2
      · subst e2; rw [ht2, hv2, BitVec.add_assoc]; simp
      · have hsub2 : ∀ q ∈ ([.x5, .x6, .x10] : List Reg), q ∈ nodeSplitClob := by decide
        have hn1 : r ∉ ([.x1, .x2, .x5, .x6, .x7, .x10, .x11, .x12, .x13] : List Reg) := by
          intro h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          simp only [nodeSplitClob, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases h with h | h | h | h | h | h | h | h | h <;> simp_all
        have hn3 : r ∉ ([.x1, .x2] : List Reg) := by
          intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> simp_all
        rw [hr3 r hn3, hr2 r (fun h => hr (hsub2 r h)), hr1 r hn1]
  · rw [hm3, hf2 a ha, hm1, if_neg (fun he => hne (by rw [he, hsp16]; omega))]

end ShrincsGolfCandidate.Bgs4.Machine.SigCodec
