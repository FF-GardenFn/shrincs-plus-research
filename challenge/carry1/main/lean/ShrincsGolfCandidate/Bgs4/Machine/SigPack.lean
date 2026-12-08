import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# `S = 2,874 B` `pack_sig` ↔ `encodeSig` (`SigPack.lean`, Carry1)

Derived from the accepted 2,881 B leader's `SigPack.lean` (the organizer's repository, Apache License 2.0); Carry1
layout (`carry1/asm/LAYOUT.md`). `packSig_spec`: sign's `pack_sig` (`93` insns at `SG_PC_pack_sig`) zeroes
`[LIMBS, WBUF_END)`, Horner-encodes `SMALL` over `38` limbs: first the top node's quotient digit `sq` (`hdig` calls
`node_split` on the FULL node `x` in `NARR[179]`, `SMALL` digit `182`, radix `64`), then the hi digits of wire nodes
`178..0` (`R` = node `13` skipped; `150` for slots, `69` otherwise), then the `4` full counters by `htMaxCtr l`
(`ctr_radix`); copies the `38` limbs into `WBUF` (`SMALL` = bits `[0, 1189)`), ORs the wire nodes `0..178` into the raw
stream with `put_bits` from bit `1189`, then `gcpk2` writes the top node's slot as the `42` bits `(x >> 16) mod 2^42`
at bit `22,949` (bit `22,991`, the pad, stays zero), and copies `2,874` bytes `WBUF → SIG`. Result:
`readBuffer t 80 2874 = encodeSig p` (wire view `p`, `topStrip x = narrNodeOf p 179`) in exactly `psSteps x` steps /
`psCycles x` cycles (`node_split`'s division costs `2` more per `1` bit of its quotient); `packSig_spec_top`: with the
signer's full view `P` in `NARR`, the output is `encodeSig (topStripSig P)`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigPack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Carry1
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Security.WaveD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 10000

/-! ### Code slices and symbolic blocks -/

def psLit : List (BitVec 32) := [0xff010113#32, 0x00113023#32, 0x000052b7#32, 0x80028293#32, 0x27000313#32,
  0x0002b023#32, 0x00828293#32, 0xfff30313#32, 0xfe031ae3#32, 0x0b300493#32, 0x00d00293#32, 0x04548263#32,
  0x00048513#32, 0xf40ff0ef#32, 0x08b4b293#32, 0x00d4b313#32, 0x03928393#32, 0x406383b3#32, 0x0077d5b3#32,
  0x04000e13#32, 0x407e0e33#32, 0x01c81e33#32, 0x01c5e5b3#32, 0x04500513#32, 0x05100e13#32, 0x026e0e33#32,
  0x01c50533#32, 0x718000ef#32, 0xfff48493#32, 0xfa04dae3#32, 0x00300493#32, 0x5b8000ef#32, 0x00000013#32,
  0x00349293#32, 0x00001337#32, 0x006282b3#32, 0x3582b583#32, 0xeedff0ef#32, 0xfff48493#32, 0xfe04d0e3#32,
  0x000052b7#32, 0x80028293#32, 0x00005337#32, 0x02500393#32, 0x0002ee03#32, 0x01c32023#32, 0x00428293#32,
  0x00430313#32, 0xfff38393#32, 0xfe0396e3#32, 0x0002ee03#32, 0x01c32023#32, 0x00000493#32, 0x4a500913#32,
  0x0b300993#32, 0x00048513#32, 0xe94ff0ef#32, 0x00090513#32, 0x04000593#32, 0x00070613#32, 0xec1ff0ef#32,
  0x00d00293#32, 0x02548663#32, 0x08b4b293#32, 0x00d4b313#32, 0x03928593#32, 0x406585b3#32, 0x04090513#32,
  0x00078613#32, 0xe9dff0ef#32, 0x00b90933#32, 0x04090913#32, 0x0180006f#32, 0x04090513#32, 0x02100593#32,
  0x00078613#32, 0xe81ff0ef#32, 0x06190913#32, 0x00148493#32, 0xfb34c0e3#32, 0x66c0006f#32, 0x05000313#32,
  0x000013b7#32, 0xb3a38393#32, 0x0002ce03#32, 0x01c30023#32, 0x00128293#32, 0x00130313#32, 0xfff38393#32,
  0xfe0396e3#32, 0x00013083#32, 0x01010113#32, 0x00008067#32]

def psB0 : List (BitVec 32) := (psLit.drop 0).take 5
shrincs_block psS0 := symRun {} psB0 0x1000#64 9
theorem psI0 : allPcIndep psB0 = true := rfl
theorem psP0 : regFilePreserved [.x2, .x5, .x6] psS0.res.st.regs = true := rfl
def psB5 : List (BitVec 32) := (psLit.drop 5).take 4
shrincs_block psS5 := symRun {} psB5 0x1000#64 8
theorem psI5 : allPcIndep psB5 = true := rfl
theorem psP5 : regFilePreserved [.x5, .x6] psS5.res.st.regs = true := rfl
def psB9 : List (BitVec 32) := (psLit.drop 9).take 1
shrincs_block psS9 := symRun {} psB9 0x1000#64 5
theorem psI9 : allPcIndep psB9 = true := rfl
theorem psP9 : regFilePreserved [.x9] psS9.res.st.regs = true := rfl
theorem psM9 : psS9.res.st.mem = [] := rfl
def psB10 : List (BitVec 32) := (psLit.drop 10).take 2
shrincs_block psS10 := symRun {} psB10 0x1000#64 6
theorem psI10 : allPcIndep psB10 = true := rfl
theorem psP10 : regFilePreserved [.x5] psS10.res.st.regs = true := rfl
theorem psM10 : psS10.res.st.mem = [] := rfl
def psB12 : List (BitVec 32) := (psLit.drop 12).take 1
shrincs_block psS12 := symRun {} psB12 0x1000#64 5
theorem psI12 : allPcIndep psB12 = true := rfl
theorem psP12 : regFilePreserved [.x10] psS12.res.st.regs = true := rfl
theorem psM12 : psS12.res.st.mem = [] := rfl
def psB14 : List (BitVec 32) := (psLit.drop 14).take 13
shrincs_block psS14 := symRun {} psB14 0x1000#64 17
theorem psI14 : allPcIndep psB14 = true := rfl
theorem psP14 : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x28] psS14.res.st.regs = true := rfl
theorem psM14 : psS14.res.st.mem = [] := rfl
def psB28 : List (BitVec 32) := (psLit.drop 28).take 2
shrincs_block psS28 := symRun {} psB28 0x1000#64 6
theorem psI28 : allPcIndep psB28 = true := rfl
theorem psP28 : regFilePreserved [.x9] psS28.res.st.regs = true := rfl
theorem psM28 : psS28.res.st.mem = [] := rfl
def psB30 : List (BitVec 32) := (psLit.drop 30).take 1
shrincs_block psS30 := symRun {} psB30 0x1000#64 5
theorem psI30 : allPcIndep psB30 = true := rfl
theorem psP30 : regFilePreserved [.x9] psS30.res.st.regs = true := rfl
theorem psM30 : psS30.res.st.mem = [] := rfl
def psB32 : List (BitVec 32) := (psLit.drop 32).take 5
shrincs_block psS32 := symRun {} psB32 0x1000#64 9
theorem psI32 : allPcIndep psB32 = true := rfl
theorem psP32 : regFilePreserved [.x5, .x6, .x11] psS32.res.st.regs = true := rfl
theorem psM32 : psS32.res.st.mem = [] := rfl
def psB38 : List (BitVec 32) := (psLit.drop 38).take 2
shrincs_block psS38 := symRun {} psB38 0x1000#64 6
theorem psI38 : allPcIndep psB38 = true := rfl
theorem psP38 : regFilePreserved [.x9] psS38.res.st.regs = true := rfl
theorem psM38 : psS38.res.st.mem = [] := rfl
def psB40 : List (BitVec 32) := (psLit.drop 40).take 4
shrincs_block psS40 := symRun {} psB40 0x1000#64 8
theorem psI40 : allPcIndep psB40 = true := rfl
theorem psP40 : regFilePreserved [.x5, .x6, .x7] psS40.res.st.regs = true := rfl
theorem psM40 : psS40.res.st.mem = [] := rfl
def psB46 : List (BitVec 32) := (psLit.drop 46).take 4
shrincs_block psS46 := symRun {} psB46 0x1000#64 8
theorem psI46 : allPcIndep psB46 = true := rfl
theorem psP46 : regFilePreserved [.x5, .x6, .x7] psS46.res.st.regs = true := rfl
theorem psM46 : psS46.res.st.mem = [] := rfl
def psB52 : List (BitVec 32) := (psLit.drop 52).take 3
shrincs_block psS52 := symRun {} psB52 0x1000#64 7
theorem psI52 : allPcIndep psB52 = true := rfl
theorem psP52 : regFilePreserved [.x9, .x18, .x19] psS52.res.st.regs = true := rfl
theorem psM52 : psS52.res.st.mem = [] := rfl
def psB55 : List (BitVec 32) := (psLit.drop 55).take 1
shrincs_block psS55 := symRun {} psB55 0x1000#64 5
theorem psI55 : allPcIndep psB55 = true := rfl
theorem psP55 : regFilePreserved [.x10] psS55.res.st.regs = true := rfl
theorem psM55 : psS55.res.st.mem = [] := rfl
def psB57 : List (BitVec 32) := (psLit.drop 57).take 3
shrincs_block psS57 := symRun {} psB57 0x1000#64 7
theorem psI57 : allPcIndep psB57 = true := rfl
theorem psP57 : regFilePreserved [.x10, .x11, .x12] psS57.res.st.regs = true := rfl
theorem psM57 : psS57.res.st.mem = [] := rfl
def psB61 : List (BitVec 32) := (psLit.drop 61).take 2
shrincs_block psS61 := symRun {} psB61 0x1000#64 6
theorem psI61 : allPcIndep psB61 = true := rfl
theorem psP61 : regFilePreserved [.x5] psS61.res.st.regs = true := rfl
theorem psM61 : psS61.res.st.mem = [] := rfl
def psB63 : List (BitVec 32) := (psLit.drop 63).take 6
shrincs_block psS63 := symRun {} psB63 0x1000#64 10
theorem psI63 : allPcIndep psB63 = true := rfl
theorem psP63 : regFilePreserved [.x5, .x6, .x10, .x11, .x12] psS63.res.st.regs = true := rfl
theorem psM63 : psS63.res.st.mem = [] := rfl
def psB70 : List (BitVec 32) := (psLit.drop 70).take 3
shrincs_block psS70 := symRun {} psB70 0x1000#64 7
theorem psI70 : allPcIndep psB70 = true := rfl
theorem psP70 : regFilePreserved [.x18] psS70.res.st.regs = true := rfl
theorem psM70 : psS70.res.st.mem = [] := rfl
def psB73 : List (BitVec 32) := (psLit.drop 73).take 3
shrincs_block psS73 := symRun {} psB73 0x1000#64 7
theorem psI73 : allPcIndep psB73 = true := rfl
theorem psP73 : regFilePreserved [.x10, .x11, .x12] psS73.res.st.regs = true := rfl
theorem psM73 : psS73.res.st.mem = [] := rfl
def psB77 : List (BitVec 32) := (psLit.drop 77).take 1
shrincs_block psS77 := symRun {} psB77 0x1000#64 5
theorem psI77 : allPcIndep psB77 = true := rfl
theorem psP77 : regFilePreserved [.x18] psS77.res.st.regs = true := rfl
theorem psM77 : psS77.res.st.mem = [] := rfl
def psB78 : List (BitVec 32) := (psLit.drop 78).take 2
shrincs_block psS78 := symRun {} psB78 0x1000#64 6
theorem psI78 : allPcIndep psB78 = true := rfl
theorem psP78 : regFilePreserved [.x9] psS78.res.st.regs = true := rfl
theorem psM78 : psS78.res.st.mem = [] := rfl
def psB80 : List (BitVec 32) := (psLit.drop 80).take 1
shrincs_block psS80 := symRun {} psB80 0x1000#64 5
theorem psI80 : allPcIndep psB80 = true := rfl
theorem psP80 : regFilePreserved [] psS80.res.st.regs = true := rfl
theorem psM80 : psS80.res.st.mem = [] := rfl
def psB81 : List (BitVec 32) := (psLit.drop 81).take 3
shrincs_block psS81 := symRun {} psB81 0x1000#64 7
theorem psI81 : allPcIndep psB81 = true := rfl
theorem psP81 : regFilePreserved [.x6, .x7] psS81.res.st.regs = true := rfl
theorem psM81 : psS81.res.st.mem = [] := rfl
def psB86 : List (BitVec 32) := (psLit.drop 86).take 4
shrincs_block psS86 := symRun {} psB86 0x1000#64 8
theorem psI86 : allPcIndep psB86 = true := rfl
theorem psP86 : regFilePreserved [.x5, .x6, .x7] psS86.res.st.regs = true := rfl
theorem psM86 : psS86.res.st.mem = [] := rfl
def psB90 : List (BitVec 32) := (psLit.drop 90).take 2
shrincs_block psS90 := symRun {} psB90 0x1000#64 6
theorem psI90 : allPcIndep psB90 = true := rfl
theorem psP90 : regFilePreserved [.x1, .x2] psS90.res.st.regs = true := rfl
theorem psM90 : psS90.res.st.mem = [] := rfl


set_option maxRecDepth 100000 in
theorem psCode_eq : packSigCode = psLit := rfl

abbrev PS : Word := AutoLayout.SG_PC_pack_sig
abbrev pcP (k : Nat) : Word := PS + BitVec.ofNat 64 (4 * k)

theorem codeAt_ps : CodeAt signImage PS psLit := psCode_eq ▸ codeAt_packSig_sign

theorem pcP_toNat {k : Nat} (hk : k < 1000) : (pcP k).toNat = 0x2530 + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (PS : Word).toNat = 0x2530 from rfl]; omega

theorem pcP_even {k : Nat} (hk : k < 1000) : pcP k &&& ~~~1#64 = pcP k :=
  and_not1_of_even (by rw [pcP_toNat hk]; omega)

/-! ### Frame invariant -/

/-- Registers `pack_sig` may change inside its body (`ra`, `sp` are restored on return; `a3`, `a7` by `hdig` and
    `node_split`). -/
def psClob : List Reg :=
  [.x1, .x2, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x28, .x29]

/-- Memory `pack_sig` writes (besides the stack): `SIG` dwords `[80, 2968)`, `NSBUF` `[0x2e80, 0x2ea8)` (`node_split`'s
    digits of node `179`) and `[LIMBS, WBUF_END)`. -/
def psRegions : List (Nat × Nat) := [(80, 2968), (0x2e80, 0x2ea8), (0x4800, 0x5b80)]

/-- All memory `pack_sig` may write: `psRegions`, its `16`-byte slot and `node_split`'s `16` bytes below it. -/
def psMem (sp : Word) : List (Nat × Nat) := psRegions ++ [(sp.toNat - 32, sp.toNat)]

def spP (s0 : MachineState) : Word := s0.getReg .x2 + 0xfffffffffffffff0#64

theorem spP_toNat {s0 : MachineState} (h : SpOK (s0.getReg .x2)) :
    (spP s0).toNat = (s0.getReg .x2).toNat - 16 := by
  obtain ⟨_, hlo, _⟩ := h
  unfold spP
  have hc : (0xfffffffffffffff0#64 : Word).toNat = 18446744073709551600 := rfl
  rw [BitVec.toNat_add, hc]; have := (s0.getReg .x2).isLt; omega

structure PsFrame (s0 u : MachineState) : Prop where
  sp : u.getReg .x2 = spP s0
  ra : u.getMem (spP s0) = s0.getReg .x1
  regs : RegsPreserved psClob s0 u
  mem : MemEqOutside (psMem (s0.getReg .x2)) s0 u

theorem PsFrame.step {s0 u v : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u) {c : List Reg}
    (hc : ∀ r ∈ c, r ∈ psClob) (hx2 : Reg.x2 ∉ c) (hr : RegsPreserved c u v)
    (hm : ∀ a : Word, (∀ rng ∈ psRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → v.getMem a = u.getMem a) :
    PsFrame s0 v where
  sp := (hr .x2 hx2).trans h.sp
  ra := by
    have h16 := spP_toNat hsp
    have := hsp.2.1
    rw [hm _ (by
      intro rng hrng; simp only [psRegions, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> dsimp only <;> omega), h.ra]
  regs := h.regs.trans hr (fun _ h => h) hc
  mem := fun a ha => (hm a (fun rng hrng => ha rng (List.mem_append_left _ hrng))).trans (h.mem a ha)

/-- As `PsFrame.step`, for a step that may also write `node_split`'s stack dword `sp - 32`. -/
theorem PsFrame.stepNs {s0 u v : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u) {c : List Reg}
    (hc : ∀ r ∈ c, r ∈ psClob) (hx2 : Reg.x2 ∉ c) (hr : RegsPreserved c u v)
    (hm : ∀ a : Word, (∀ rng ∈ psRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) →
      a.toNat + 32 ≠ (s0.getReg .x2).toNat → v.getMem a = u.getMem a) :
    PsFrame s0 v where
  sp := (hr .x2 hx2).trans h.sp
  ra := by
    have h16 := spP_toNat hsp
    have := hsp.2.1
    rw [hm _ (by
      intro rng hrng; simp only [psRegions, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> dsimp only <;> omega) (by rw [h16]; omega), h.ra]
  regs := h.regs.trans hr (fun _ h => h) hc
  mem := fun a ha => by
    have hne : a.toNat + 32 ≠ (s0.getReg .x2).toNat := by
      have := ha ((s0.getReg .x2).toNat - 32, (s0.getReg .x2).toNat) (by simp [psMem])
      have := hsp.2.1
      omega
    rw [hm a (fun rng hrng => ha rng (List.mem_append_left _ hrng)) hne]
    exact h.mem a ha

/-- Dwords in `[2968, 0x4800)` but `NSBUF` (`CTRS`, `HT_PARAMS`, `NARR`) and below `80` are never written. -/
theorem PsFrame.keep {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u) {a : Word}
    (ha : (2968 ≤ a.toNat ∧ a.toNat < 0x2e80) ∨ (0x2ea8 ≤ a.toNat ∧ a.toNat < 0x4800) ∨ a.toNat < 80) :
    u.getMem a = s0.getMem a :=
  h.mem a (by
    intro rng hr; simp only [psMem, psRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    have := hsp.2.1
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)

theorem PsFrame.narr {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u) {i : Nat} {nd : Node}
    (hi : i < N_NARR) (hn : NarrAt s0 i nd) : NarrAt u i nd := by
  obtain ⟨e0, e8, e16⟩ := hn
  exact ⟨by rw [h.keep hsp (Or.inr (Or.inl (by rw [narrW_toNat hi (by norm_num)]; unfold N_NARR at hi; omega))), e0],
    by rw [h.keep hsp (Or.inr (Or.inl (by rw [narrW_toNat hi (by norm_num)]; unfold N_NARR at hi; omega))), e8],
    by rw [h.keep hsp (Or.inr (Or.inl (by rw [narrW_toNat hi (by norm_num)]; unfold N_NARR at hi; omega))), e16]⟩

theorem PsFrame.ctrRadix {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u)
    (ht : CtrRadixAt s0) : CtrRadixAt u :=
  CtrRadixAt.of_getMem ht (fun a h1 h2 => h.keep hsp (Or.inl ⟨by omega, by omega⟩))

/-! ### Call helpers -/

theorem ps_call_rsn (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : psLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_read_sig_node) (hidx : idx < 93)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (nd : Node) (hn : NarrAt u i nd) :
    ∃ v, Steps signImage u 8 8 v ∧ v.pc = pcP (idx + 1) ∧ v.getReg .x14 = nodeLo0 nd ∧
      v.getReg .x15 = nodeLo1 nd ∧ v.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved (.x1 :: readSigNodeClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨e0, e8, e16⟩ := hn
  obtain ⟨v, hs1, hpc1, h14, h15, h16, hm1, hr1⟩ := readSigNode_narr codeAt_readSigNode_sign v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0]) nd ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcP_even (by omega)], h14, h15, h16,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := readSigNodeClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem ps_call_muladd (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : psLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_muladd_limbs) (hidx : idx < 93)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (D c : Nat) (hD : D ≤ 2 ^ 32) (hc : c < 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) (ha1 : u.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ v, Steps signImage u 309 423 v ∧ v.pc = pcP (idx + 1) ∧ LimbsAt v (FracCodec.mulAddLimbs32 D ls c).1 ∧
      RegsPreserved (.x1 :: mulAddLimbsClob) u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hl1, _, hr1, hm1⟩ := mulAddLimbs_spec codeAt_mulAddLimbs_sign v0 hpc0 D c hD hc ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hl i hi) (by rw [hr0 .x10 (by decide), ha0])
    (by rw [hr0 .x11 (by decide), ha1])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcP_even (by omega)], hl1,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  exact hfr0.step hsp (c := mulAddLimbsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
    have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; omega))

theorem ps_call_putbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : psLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_put_bits) (hidx : idx < 93)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (pos n : Nat) (v : Word) (hpos : pos ≤ 23400)
    (hn1 : 1 ≤ n) (hn : n ≤ 64) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n)
    (ha2 : u.getReg .x12 = v) :
    ∃ t, Steps signImage u 21 21 t ∧ t.pc = pcP (idx + 1) ∧
      (∀ b, b < 2 ^ 20 → WbufBit t b =
        (WbufBit u b || (decide (pos ≤ b) && decide (b < pos + n) && v.getLsbD (b - pos)))) ∧
      RegsPreserved (.x1 :: putBitsClob) u t ∧ PsFrame s0 t := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨t, hs1, hpc1, hbits, hm1, hr1⟩ := putBits_spec codeAt_putBits_sign v0 hpc0 pos n v (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1]) (by rw [hr0 .x12 (by decide), ha2])
  refine ⟨t, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcP_even (by omega)], ?_,
    RegsPreserved.sigCat hr0 hr1, ?_⟩
  · intro b hb; rw [hbits b hb]; unfold WbufBit; rw [hm0]
  · exact hfr0.step hsp (c := putBitsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
      have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; omega))

/-! ### `hdig` (sign, `10` words), `pack_sig`'s Horner digit routine (word `27` calls it) -/

def hdLit : List (BitVec 32) := [0x0b300293#32, 0xfe549c63#32, 0x00008893#32, 0x00003637#32, 0xe8060613#32,
  0xeb1ff0ef#32, 0x04500513#32, 0x0206b583#32, 0x00088093#32, 0xfd8ff06f#32]

set_option maxRecDepth 100000 in
theorem hdCode_eq : AutoLayout.SG_CODE_hdig = hdLit := rfl

theorem codeAt_hd : CodeAt signImage AutoLayout.SG_PC_hdig hdLit := hdCode_eq ▸ AutoLayout.codeAt_SG_hdig

abbrev HD : Word := AutoLayout.SG_PC_hdig
abbrev pcH (k : Nat) : Word := HD + BitVec.ofNat 64 (4 * k)

def hdB0 : List (BitVec 32) := (hdLit.drop 0).take 2
shrincs_block hdS0 := symRun {} hdB0 0x1000#64 6
theorem hdI0 : allPcIndep hdB0 = true := rfl
theorem hdP0 : regFilePreserved [.x5] hdS0.res.st.regs = true := rfl
theorem hdM0 : hdS0.res.st.mem = [] := rfl
def hdB2 : List (BitVec 32) := (hdLit.drop 2).take 3
shrincs_block hdS2 := symRun {} hdB2 0x1000#64 7
theorem hdI2 : allPcIndep hdB2 = true := rfl
theorem hdP2 : regFilePreserved [.x12, .x17] hdS2.res.st.regs = true := rfl
theorem hdM2 : hdS2.res.st.mem = [] := rfl
def hdB6 : List (BitVec 32) := (hdLit.drop 6).take 4
shrincs_block hdS6 := symRun {} hdB6 0x1000#64 8
theorem hdI6 : allPcIndep hdB6 = true := rfl
theorem hdP6 : regFilePreserved [.x1, .x10, .x11] hdS6.res.st.regs = true := rfl
theorem hdM6 : hdS6.res.st.mem = [] := rfl

theorem bv_ofNat_self (w : Word) : BitVec.ofNat 64 w.toNat = w := by
  apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt w.isLt]

/-- `jal hdig` (word `27`) for a node `i ≠ 179`: `hdig` branches straight to `muladd_limbs`, which returns to word
    `28`. -/
theorem ps_call_hdig (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcP 27)
    (hfr : PsFrame s0 u) {i : Nat} (hi : i < 2 ^ 63) (h179 : i ≠ 179) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (D c : Nat) (hD : D ≤ 2 ^ 32) (hc : c < 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) (ha1 : u.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ v, Steps signImage u 311 425 v ∧ v.pc = pcP 28 ∧ LimbsAt v (FracCodec.mulAddLimbs32 D ls c).1 ∧
      RegsPreserved (.x1 :: .x5 :: mulAddLimbsClob) u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps 27 0x718000ef#32 0x718#21 rfl rfl _
    (show pcP 27 + signExtend21 0x718#21 = pcH 0 by decide) u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hst1 := symRun_reloc hdS0 hdI0 (CodeAt.sub codeAt_hd 0 2 (by decide)) v0 hpc0 trivial
  set v1 := hdS0.res.st.toState v0 (hdS0.res.pc.eval v0 + (pcH 0 - 0x1000#64)) with hv1
  have hr1 : RegsPreserved [.x5] v0 v1 := SymState.regsPreserved hdP0 v0 _
  have hm1 : ∀ a, v1.getMem a = v0.getMem a := SymState.memEq_of_nil hdM0 v0 _
  have hv0x9 : v0.getReg .x9 = BitVec.ofNat 64 i := by rw [hr0 .x9 (by decide), h9]
  have hne : BitVec.ofNat 64 i ≠ 179#64 := by
    intro he; have := congrArg BitVec.toNat he
    rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h179 this
  have hv1pc : v1.pc = AutoLayout.SG_PC_muladd_limbs := by
    simp only [hv1, SymState.toState_pc, hdS0.res, E.eval, CmpOp.eval, hv0x9]
    simp only [bne_iff_ne.mpr hne, ↓reduceIte]; decide
  have hv1x1 : v1.getReg .x1 = pcP 28 := by rw [hr1 .x1 (by decide), hra0]
  obtain ⟨v, hs2, hpc2, hl2, _, hr2, hm2⟩ := mulAddLimbs_spec codeAt_mulAddLimbs_sign v1 hv1pc D c hD hc ls hlen hok
    (fun j hj => by rw [getWord32_congr hm1, getWord32_congr hm0]; exact hl j hj)
    (by rw [hr1 .x10 (by decide), hr0 .x10 (by decide), ha0]) (by rw [hr1 .x11 (by decide), hr0 .x11 (by decide), ha1])
  have hfr1 := hfr0.step hsp (c := [.x5]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  refine ⟨v, Steps.of_eq ((hs0.trans hst1).trans hs2) rfl rfl, by rw [hpc2, hv1x1, pcP_even (by omega)], hl2,
    ((hr0.trans hr1 (c := [.x1, .x5]) (by decide) (by decide)).trans hr2 (by decide) (by decide)),
    fun a ha => by rw [hm2 a ha, hm1, hm0], ?_⟩
  exact hfr1.step hsp (c := mulAddLimbsClob) (by decide) (by decide) hr2 (fun a ha => hm2 a (by
    have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; omega))

theorem nsQ_lt (lo0 lo1 : Nat) (h0 : lo0 < 2 ^ 64) (h1 : lo1 < 2 ^ 64) : nsQ lo0 lo1 < 58099 * 2 ^ 64 := by
  unfold nsQ; omega

theorem nsOut_four_eq_div (X : Nat) : nsOut X 4 = X / (58099 * 58099 * 54666 * 54666) := by
  show X / 58099 / 58099 / 54666 / 54666 = _
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

theorem nsOut_four_lt32 (lo0 lo1 : Nat) (h0 : lo0 < 2 ^ 64) (h1 : lo1 < 2 ^ 64) : nsOut (nsQ lo0 lo1) 4 < 2 ^ 32 := by
  rw [nsOut_four_eq_div]
  have hX := nsQ_lt lo0 lo1 h0 h1
  calc nsQ lo0 lo1 / (58099 * 58099 * 54666 * 54666) ≤ nsQ lo0 lo1 / (58099 * 2 ^ 32) :=
        Nat.div_le_div_left (by norm_num) (by norm_num)
    _ < 2 ^ 32 := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num), show (2 : Nat) ^ 32 * (58099 * 2 ^ 32) = 58099 * 2 ^ 64 by norm_num]
        exact hX

set_option maxHeartbeats 1000000 in
/-- `jal hdig` (word `27`) for node `179`: `hdig` calls `node_split` on `NARR[179]`'s two low dwords (`a4`, `a5` from
    the loop's `read_sig_node`), then `muladd_limbs` with `a0 = 69`, `a1 = NSBUF[4]` (`sq`), returning to word `28`. -/
theorem ps_hdig_179 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcP 27)
    (hfr : PsFrame s0 u) (h9 : u.getReg .x9 = BitVec.ofNat 64 179) (lo0 lo1 : Nat) (h0 : lo0 < 2 ^ 64)
    (h1 : lo1 < 2 ^ 64) (h14 : u.getReg .x14 = BitVec.ofNat 64 lo0) (h15 : u.getReg .x15 = BitVec.ofNat 64 lo1)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls) :
    ∃ v, Steps signImage u (319 + nsCost lo0 lo1) (451 + nsCost lo0 lo1) v ∧ v.pc = pcP 28 ∧
      LimbsAt v (FracCodec.mulAddLimbs32 69 ls (nsOut (nsQ lo0 lo1) 4)).1 ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x17, .x28] u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → (a.toNat < 0x2e80 ∨ 0x2ea8 ≤ a.toNat) →
        a.toNat + 32 ≠ (s0.getReg .x2).toNat → v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  have h16 := spP_toNat hsp
  obtain ⟨hspa, hspl, hsph⟩ := hsp
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps 27 0x718000ef#32 0x718#21 rfl rfl _
    (show pcP 27 + signExtend21 0x718#21 = pcH 0 by decide) u hpc
  have hfr0 := hfr.step ⟨hspa, hspl, hsph⟩ (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  -- hdig 0..1: `li t0, 179; bne s1, t0, muladd_limbs` (not taken)
  have hst1 := symRun_reloc hdS0 hdI0 (CodeAt.sub codeAt_hd 0 2 (by decide)) v0 hpc0 trivial
  set v1 := hdS0.res.st.toState v0 (hdS0.res.pc.eval v0 + (pcH 0 - 0x1000#64)) with hv1
  have hr1 : RegsPreserved [.x5] v0 v1 := SymState.regsPreserved hdP0 v0 _
  have hm1 : ∀ a, v1.getMem a = v0.getMem a := SymState.memEq_of_nil hdM0 v0 _
  have hv0x9 : v0.getReg .x9 = BitVec.ofNat 64 179 := by rw [hr0 .x9 (by decide), h9]
  have hv1pc : v1.pc = pcH 2 := by
    simp only [hv1, SymState.toState_pc, hdS0.res, E.eval, CmpOp.eval, hv0x9]; decide
  -- hdig 2..4: `mv a7, ra; a2 = NSBUF`
  have hst2 := symRun_reloc hdS2 hdI2 (CodeAt.sub codeAt_hd 2 3 (by decide)) v1 hv1pc trivial
  set v2 := hdS2.res.st.toState v1 (hdS2.res.pc.eval v1 + (pcH 2 - 0x1000#64)) with hv2
  have hr2 : RegsPreserved [.x12, .x17] v1 v2 := SymState.regsPreserved hdP2 v1 _
  have hm2 : ∀ a, v2.getMem a = v1.getMem a := SymState.memEq_of_nil hdM2 v1 _
  have hv2pc : v2.pc = pcH 5 := by simp only [hv2, SymState.toState_pc, hdS2.res, E.eval]; decide
  have hv2x12 : v2.getReg .x12 = BitVec.ofNat 64 0x2e80 := by
    simp only [hv2, SymState.toState_getReg, hdS2.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hv1x1 : v1.getReg .x1 = pcP 28 := by rw [hr1 .x1 (by decide), hra0]
  have hv2x17 : v2.getReg .x17 = pcP 28 := by
    simp only [hv2, SymState.toState_getReg, hdS2.res, RegFile.get, E.eval, BinOp.eval, hv1x1, BitVec.add_zero]
  -- hdig 5: `jal node_split`
  obtain ⟨v3, hs3, hpc3, hra3, hr3, hm3⟩ := jal_call codeAt_hd 5 0xeb1ff0ef#32 0x1ffeb0#21 rfl rfl _
    (show pcH 5 + signExtend21 0x1ffeb0#21 = AutoLayout.SG_PC_node_split by decide) v2 hv2pc
  have hv3x2 : v3.getReg .x2 = spP s0 := by
    rw [hr3 .x2 (by decide), hr2 .x2 (by decide), hr1 .x2 (by decide), hr0 .x2 (by decide), hfr.sp]
  have hv3sp : NsSpOK (v3.getReg .x2) := by
    rw [hv3x2]; exact ⟨by rw [h16]; omega, by rw [h16]; omega, by rw [h16]; omega⟩
  obtain ⟨v4, hs4, hpc4, hout4, hx13, hr4, hm4⟩ := nodeSplit_spec v3 hpc3 lo0 lo1 h0 h1
    (by rw [hr3 .x14 (by decide), hr2 .x14 (by decide), hr1 .x14 (by decide), hr0 .x14 (by decide), h14])
    (by rw [hr3 .x15 (by decide), hr2 .x15 (by decide), hr1 .x15 (by decide), hr0 .x15 (by decide), h15])
    0x2e80 (by rw [hr3 .x12 (by decide), hv2x12]) (by norm_num) (by norm_num) (by norm_num) hv3sp
  have hv4pc : v4.pc = pcH 6 := by rw [hpc4, hra3]; exact and_not1_of_even (by decide)
  -- hdig 6..9: `li a0, 69; ld a1, 32(a3); mv ra, a7; j muladd_limbs`
  have hst5 := symRun_reloc hdS6 hdI6 (CodeAt.sub codeAt_hd 6 4 (by decide)) v4 hv4pc (by
    simp only [Result.obligs, hdS6.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx13, bv_ofNat_add]
    exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by norm_num)]; unfold MEMORY_BYTES; norm_num)
      (by rw [bv_ofNat_toNat_of_lt (by norm_num)] <;> norm_num))
  set v5 := hdS6.res.st.toState v4 (hdS6.res.pc.eval v4 + (pcH 6 - 0x1000#64)) with hv5
  have hr5 : RegsPreserved [.x1, .x10, .x11] v4 v5 := SymState.regsPreserved hdP6 v4 _
  have hm5 : ∀ a, v5.getMem a = v4.getMem a := SymState.memEq_of_nil hdM6 v4 _
  have hv5pc : v5.pc = AutoLayout.SG_PC_muladd_limbs := by
    simp only [hv5, SymState.toState_pc, hdS6.res, E.eval]; decide
  have hv5x10 : v5.getReg .x10 = BitVec.ofNat 64 69 := by
    simp only [hv5, SymState.toState_getReg, hdS6.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hv5x11 : v5.getReg .x11 = BitVec.ofNat 64 (nsOut (nsQ lo0 lo1) 4) := by
    simp only [hv5, SymState.toState_getReg, hdS6.res, RegFile.get, E.eval, BinOp.eval, hx13, bv_ofNat_add]
    exact hout4 4 (by norm_num)
  have hv4x17 : v4.getReg .x17 = pcP 28 := by rw [hr4 .x17 (by decide), hr3 .x17 (by decide), hv2x17]
  have hv5x1 : v5.getReg .x1 = pcP 28 := by
    simp only [hv5, SymState.toState_getReg, hdS6.res, RegFile.get, E.eval, BinOp.eval, hv4x17, BitVec.add_zero]
  have hframe4 : ∀ a : Word, (a.toNat < 0x2e80 ∨ 0x2ea8 ≤ a.toNat) → a.toNat + 32 ≠ (s0.getReg .x2).toNat →
      v5.getMem a = u.getMem a := by
    intro a h1' h2'
    rw [hm5, hm4 a h1' (by rw [hv3x2, h16]; omega), hm3, hm2, hm1, hm0]
  have hlimbs : LimbsAt v5 ls := fun j hj => by
    have hj' : j < 38 := by unfold N_LIMBS at hj; exact hj
    have e : v5.getWord32 (limbA j) = u.getWord32 (limbA j) := by
      unfold MachineState.getWord32
      rw [hframe4 _ (Or.inr (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega))
        (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
    rw [e]; exact hl j hj
  obtain ⟨v, hs6, hpc6, hl6, _, hr6, hm6⟩ := mulAddLimbs_spec codeAt_mulAddLimbs_sign v5 hv5pc 69
    (nsOut (nsQ lo0 lo1) 4) (by norm_num) (nsOut_four_lt32 lo0 lo1 h0 h1) ls hlen hok hlimbs hv5x10 hv5x11
  have hregs : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x17, .x28] u v :=
    ((((((hr0.trans hr1 (c := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x17, .x28]) (by decide)
      (by decide)).trans hr2 (c := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x17, .x28]) (fun _ h => h)
      (by decide)).trans hr3 (c := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x17, .x28]) (fun _ h => h)
      (by decide)).trans hr4 (c := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x17, .x28]) (fun _ h => h)
      (by decide)).trans hr5 (c := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x17, .x28]) (fun _ h => h)
      (by decide)).trans hr6 (c := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x17, .x28]) (fun _ h => h)
      (by decide))
  have hframe : ∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → (a.toNat < 0x2e80 ∨ 0x2ea8 ≤ a.toNat) →
      a.toNat + 32 ≠ (s0.getReg .x2).toNat → v.getMem a = u.getMem a := fun a h1' h2' h3' => by
    rw [hm6 a h1', hframe4 a h2' h3']
  have hst1' : Steps signImage v0 2 2 v1 := Steps.of_eq hst1 rfl rfl
  have hst2' : Steps signImage v1 3 3 v2 := Steps.of_eq hst2 rfl rfl
  have hst5' : Steps signImage v4 4 4 v5 := Steps.of_eq hst5 rfl rfl
  refine ⟨v, Steps.of_eq ((((((hs0.trans hst1').trans hst2').trans hs3).trans hs4).trans hst5').trans hs6)
      (by omega) (by omega), by rw [hpc6, hv5x1, pcP_even (by omega)], hl6, hregs, hframe, ?_⟩
  exact hfr.stepNs ⟨hspa, hspl, hsph⟩ (c := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x17, .x28])
    (by decide) (by decide) hregs (fun a ha hne => hframe a
      (by have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; omega)
      (by have := ha (0x2e80, 0x2ea8) (by simp [psRegions]); dsimp only at this; omega) hne)

/-- `jal ctr_radix` at word `31` (`a0 = htMaxCtr l` for `s1 = l`). -/
theorem ps_call_ctr (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : CtrRadixAt s0) (u : MachineState)
    (hpc : u.pc = pcP 31) (hfr : PsFrame s0 u) {l : Nat} (hl : l < 4) (h9 : u.getReg .x9 = BitVec.ofNat 64 l) :
    ∃ v, Steps signImage u 6 6 v ∧ v.pc = pcP 32 ∧ v.getReg .x10 = BitVec.ofNat 64 (htMaxCtr l) ∧
      RegsPreserved [.x1, .x5, .x10] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps 31 0x5b8000ef#32 0x5b8#21 rfl rfl _
    (show pcP 31 + signExtend21 0x5b8#21 = AutoLayout.SG_PC_ctr_radix by decide) u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, ha0, hr1, hm1⟩ := ctrRadix_spec codeAt_cr_sign v0 hpc0 hl
    (by rw [hr0 .x9 (by decide), h9]) (hfr0.ctrRadix hsp ht)
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcP_even (by omega)], ha0,
    (RegsPreserved.sigCat hr0 hr1).mono (by decide), fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := [.x5, .x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

/-! ### Phase 0: prologue and zeroing `[LIMBS, WBUF_END)` (`2,501` steps) -/

def ZeroInv (s0 : MachineState) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 8 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (624 - k) ∧
  (∀ j < k, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) ∧ PsFrame s0 u

theorem ps_zero_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (k : Nat) (hk : k < 624) (u : MachineState)
    (hpc : u.pc = pcP 5) (hinv : ZeroInv s0 k u) :
    ∃ v, Steps signImage u 4 4 v ∧ v.pc = (if k + 1 = 624 then pcP 9 else pcP 5) ∧ ZeroInv s0 (k + 1) v := by
  obtain ⟨h5, h6, hz, hfr⟩ := hinv
  have hA : (BitVec.ofNat 64 (0x4800 + 8 * k)).toNat = 0x4800 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
  have hobl : psS5.res.obligs u := by
    simp only [Result.obligs, psS5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
    exact accessValid_of_nat _ 8 (by rw [hA]; unfold MEMORY_BYTES; omega) (by rw [hA]; omega)
  have hst := symRun_reloc psS5 psI5 (CodeAt.sub codeAt_ps 5 4 (by decide)) u hpc hobl
  set v := psS5.res.st.toState u (psS5.res.pc.eval u + (pcP 5 - 0x1000#64)) with hv
  have hr : RegsPreserved [.x5, .x6] u v := SymState.regsPreserved psP5 u _
  have hm : ∀ a, v.getMem a = if a = BitVec.ofNat 64 (0x4800 + 8 * k) then 0#64 else u.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, psS5.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero]
  have hk1bv : BitVec.ofNat 64 (624 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (624 - (k + 1)) := by
    rw [show 624 - k = (624 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS5.res, E.eval, CmpOp.eval, BinOp.eval, h6, hk1bv]
    by_cases h0 : k + 1 = 624
    · rw [if_pos h0, show 624 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (624 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS5.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show 0x4800 + 8 * k + 8 = 0x4800 + 8 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, psS5.res, RegFile.get, E.eval, BinOp.eval, h6, hk1bv]
  · intro j hj
    rw [hm]
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl]
    · rw [if_neg (fun h => hjk (by have := congrArg BitVec.toNat h; rw [hA, bv_ofNat_toNat_of_lt (by omega)] at this; omega))]
      exact hz j (by omega)
  · exact hfr.step hsp (c := [.x5, .x6]) (by decide) (by decide) hr (fun a ha => by
      rw [hm, if_neg]; intro he; rw [he] at ha
      have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; rw [hA] at this; omega)

theorem ps_zero_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) :
    ∀ m k, k + m = 624 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 5 → ZeroInv s0 k u →
      ∃ v, Steps signImage u (4 * m) (4 * m) v ∧ v.pc = pcP 9 ∧ ZeroInv s0 624 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_zero_iter s0 hsp k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 624 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem ps_q0 (s : MachineState) (hpc : s.pc = pcP 0) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s 2501 2501 t ∧ t.pc = pcP 9 ∧
      (∀ j < 624, t.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) ∧ PsFrame s t := by
  have h16 := spP_toNat hsp
  have hspl := hsp.2.1
  have hsph := hsp.2.2
  have hspa := hsp.1
  have hobl : psS0.res.obligs s := by
    simp only [Result.obligs, psS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    unfold spP at h16
    exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst0 := symRun_reloc psS0 psI0 (CodeAt.sub codeAt_ps 0 5 (by decide)) s hpc hobl
  set u0 := psS0.res.st.toState s (psS0.res.pc.eval s + (pcP 0 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcP 5 := by simp only [hu0, SymState.toState_pc, psS0.res, E.eval]; decide
  have hu0r : RegsPreserved [.x2, .x5, .x6] s u0 := SymState.regsPreserved psP0 s _
  have hu0m : ∀ a, u0.getMem a = if a = spP s then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu0, SymState.toState_getMem, psS0.res, memEval, Addr.eval, E.eval] <;> try rfl
  have hfr0 : PsFrame s u0 := by
    refine ⟨by simp only [hu0, SymState.toState_getReg, psS0.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl,
      by rw [hu0m, if_pos rfl], hu0r.mono (by decide), fun a ha => ?_⟩
    rw [hu0m, if_neg]; intro he; rw [he] at ha
    have := ha ((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat) (by simp [psMem])
    rw [h16] at this; omega
  have hinv0 : ZeroInv s 0 u0 := by
    refine ⟨?_, ?_, fun j hj => by omega, hfr0⟩
    · simp only [hu0, SymState.toState_getReg, psS0.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS0.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, ⟨_, _, hz, hfr1⟩⟩ := ps_zero_loop s hsp 624 0 rfl (by norm_num) u0 hu0pc hinv0
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hz, hfr1⟩

/-! ### Phase 1: Horner over the `179` hi digits: node `179` first (`345 + nsCost` steps), then `178 × 337 + 4`

Node `179` (the top node's slot, `SMALL` digit `182`, radix `64`) is the most significant digit: `hdig` calls
`node_split` on the FULL node `x` in `NARR[179]` and multiplies the zero accumulator by `69` before adding
`sq = nodeDigit 4 x` (the radix of the most significant digit never matters). Every other node goes through `hdig`'s
branch straight to `muladd_limbs`. -/

/-- `WBUF` dwords `0..367` are zero. -/
def WbufZero (u : MachineState) : Prop := ∀ k < 368, u.getMem (wbufW k) = 0#64

theorem hcount_lt {i : Nat} (hi : i < 180) (hR : i ≠ 13) : hcount i < 179 := by
  unfold hcount; split_ifs <;> omega

/-- The `SMALL` hi digit of wire node `i ≠ 13, 179` (`SMALL` digit `4 + hcount i`) is `NARR[i] / 2^(64 + wireNb i)`. -/
theorem smallDigit_node (p : ParsedSig) {i : Nat} (hi : i < 180) (hR : i ≠ 13) (h179 : i ≠ 179) :
    (smallDigits p).getD (4 + hcount i) 0 = (narrNodeOf p i).toNat / 2 ^ (64 + wireNb i) := by
  have hhc := hcount_lt hi hR
  rw [smallDigits_getD p (by omega)]
  unfold smallDigitAt
  rw [dif_neg (show ¬ (4 + hcount i < D_LAYERS) by unfold D_LAYERS; omega)]
  by_cases h13 : i < 13
  · have hc : hcount i = i := by unfold hcount; rw [if_pos (by omega)]
    rw [dif_pos (show 4 + hcount i < 17 by omega)]
    have e : narrNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by
      unfold narrNodeOf; rw [dif_pos h13]
    have hk : 4 + hcount i - 4 = i := by omega
    simp only [hk]
    rw [e, show 64 + wireNb i = 121 by unfold wireNb; split_ifs <;> omega]
  · have hc : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
    rw [dif_neg (show ¬ (4 + hcount i < 17) by omega)]
    by_cases h139 : i < 139
    · rw [dif_pos (show 4 + hcount i < 142 by omega)]
      have e : narrNodeOf p i = p.chains ⟨i - 14, by unfold CHAIN_SLOTS; omega⟩ := by
        unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_pos h139]
      have hk : 4 + hcount i - 17 = i - 14 := by omega
      simp only [hk]
      rw [e, show 64 + wireNb i = 122 by unfold wireNb; split_ifs <;> omega]
    · rw [dif_neg (show ¬ (4 + hcount i < 142) by omega), dif_pos (show 4 + hcount i < 183 by omega)]
      have e : narrNodeOf p i = p.merkle ⟨i - 139, by unfold MERKLE_SLOTS; omega⟩ := by
        unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_neg h139, dif_pos hi]
      have hk : 4 + hcount i - 142 = i - 139 := by omega
      simp only [hk]
      rw [e, merkleLoBits_of_ne (by unfold GC_SLOT; omega), show 64 + wireNb i = 121 by unfold wireNb; split_ifs <;> omega]

theorem narrNodeOf_merkle (p : ParsedSig) {i k : Nat} (hi : i < 180) (h139 : 139 ≤ i) (hk : i - 139 = k)
    (hkm : k < MERKLE_SLOTS) : narrNodeOf p i = p.merkle ⟨k, hkm⟩ := by
  subst hk; unfold narrNodeOf; rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos hi]

theorem smallDigitAt_merkle (p : ParsedSig) {j k : Nat} (hj : j < 183) (h142 : 142 ≤ j) (hk : j - 142 = k)
    (hkm : k < MERKLE_SLOTS) : smallDigitAt p j = (p.merkle ⟨k, hkm⟩).toNat / 2 ^ merkleLoBits k := by
  subst hk; unfold smallDigitAt
  rw [dif_neg (by unfold D_LAYERS; omega), dif_neg (by omega), dif_neg (by omega), dif_pos hj]

/-- `node_split`'s last output on a top node (`InMerkle x`) is its quotient digit `nodeDigit 4 x`. -/
theorem nsOut_four_eq {x : Node} (hx : InMerkle x) :
    nsOut (nsQ (nodeLo0 x).toNat (nodeLo1 x).toNat) 4 = nodeDigit 4 x := by
  have hxt : InTop x := (inTop_iff_inMerkle x).mpr hx
  have hxl : x.toNat < 69 * 2 ^ 121 := hxt
  have hq : nsQ (nodeLo0 x).toNat (nodeLo1 x).toNat = topQ x := by
    rw [nsQ_eq (BitVec.isLt _) (BitVec.isLt _), nodeLo0_toNat, nodeLo1_toNat]; unfold topQ; omega
  have hqlt := topQ_lt hxt
  have hP := topQLimit_lt_prod
  rw [topRadices_prod] at hP
  unfold TOP_Q_LIMIT at hqlt hP
  rw [hq]
  unfold nodeDigit
  rw [decode_getD topRadices (topQ x) 4 (by decide), topRadices_getD_four,
    show (topRadices.take 4).prod = 58099 * 58099 * 54666 * 54666 by decide]
  show topQ x / 58099 / 58099 / 54666 / 54666 = topQ x / (58099 * 58099 * 54666 * 54666) % TOP_SQ_RADIX
  unfold TOP_SQ_RADIX
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hlt : topQ x / (58099 * 58099 * 54666 * 54666) < 64 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
  rw [Nat.mod_eq_of_lt hlt]

/-- The `SMALL` digit of wire node `179` (the top node's slot, `SMALL` digit `182`) of the stripped view `p` is
    `node_split`'s `sq` of the FULL node `x` in `NARR[179]` (`topStrip x = narrNodeOf p 179`). -/
theorem smallDigit_179 (p : ParsedSig) {x : Node} (hxm : InMerkle x) (hx : topStrip x = narrNodeOf p 179) :
    (smallDigits p).getD 182 0 = nsOut (nsQ (nodeLo0 x).toNat (nodeLo1 x).toNat) 4 := by
  have hm : GC_SLOT < MERKLE_SLOTS := by decide
  rw [smallDigits_getD p (by decide), smallDigitAt_merkle p (k := GC_SLOT) (by decide) (by decide) (by decide) hm,
    merkleLoBits_gc, ← narrNodeOf_merkle p (i := 179) (by decide) (by decide) (by decide) hm, ← hx, topStrip_hi,
    nsOut_four_eq hxm]

/-- The radix of `SMALL` digit `4 + hcount i` (`i ≠ 13`, `i < 179`): `150` for slots (`i < 13`), `69` otherwise. -/
theorem smallRadix_node {i : Nat} (hi : i < 179) (hR : i ≠ 13) :
    smallRadices.getD (4 + hcount i) 0 = if i < 13 then 150 else 69 := by
  rw [smallRadices_getD_hi (hcount_lt (by omega) hR)]
  unfold hiRad hcount
  split_ifs <;> omega

theorem smallRadices_getD_le {d : Nat} (hd : d < 183) : smallRadices.getD d 0 ≤ 2 ^ 23 := by
  by_cases h4 : d < 4
  · rw [smallRadices_getD_lo h4]; exact le_trans (htWireRadix_le d) (htMaxCtr_le d)
  · rw [show d = 4 + (d - 4) by omega, smallRadices_getD_hi (by omega)]
    unfold hiRad; split_ifs <;> norm_num

/-- One Horner step `acc ← acc · r_d + x_d` keeps the limb vector exact (no carry out). -/
theorem horner_step (p : ParsedSig) (hp : Encodable p) {d : Nat} (hd : d < 183) {ls : List Nat}
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls)
    (hval : FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (d + 1)) ((smallDigits p).drop (d + 1))) :
    (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1.length = N_LIMBS ∧
    FracCodec.LimbsOK (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1 ∧
    FracCodec.ofLimbs (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1 =
      FracCodec.encode (smallRadices.drop d) ((smallDigits p).drop d) := by
  have hv := valid_smallDigits hp
  obtain ⟨_, hlt⟩ := (valid_iff_getD _ _).mp hv
  have hxr : (smallDigits p).getD d 0 < smallRadices.getD d 0 := hlt d (by rw [smallDigits_length]; omega)
  have hr := smallRadices_getD_le hd
  have hrD : smallRadices.getD d 0 ≤ 2 ^ 32 := le_trans hr (by norm_num)
  have hxc : (smallDigits p).getD d 0 < 2 ^ 32 := by omega
  obtain ⟨hok', _⟩ := FracCodec.mulAddLimbs32_ok hrD hok hxc
  have hspec := FracCodec.mulAddLimbs32_spec (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)
  have henc := encode_drop_succ (rs := smallRadices) (xs := smallDigits p) (i := d)
    (by rw [smallRadices_length]; omega) (by rw [smallDigits_length]; omega)
  have hbound := encode_drop_lt hv smallRadices_pos d
  have hP : smallRadices.prod < 2 ^ (32 * ls.length) := by
    rw [hlen]; unfold N_LIMBS
    exact lt_trans smallRadices_prod_lt (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have hE : FracCodec.ofLimbs ls * smallRadices.getD d 0 + (smallDigits p).getD d 0 =
      FracCodec.encode (smallRadices.drop d) ((smallDigits p).drop d) := by rw [henc, hval]; ring
  rw [hE] at hspec
  have hc0 : (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).2 = 0 := by
    rcases Nat.eq_zero_or_pos (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).2
      with h | h
    · exact h
    · exfalso
      have h1 := Nat.le_mul_of_pos_right (2 ^ (32 * ls.length)) h
      omega
  refine ⟨by rw [FracCodec.length_mulAddLimbs32, hlen], hok', ?_⟩
  rw [hc0, Nat.mul_zero, Nat.add_zero] at hspec
  exact hspec

/-- The first Horner step (digit `182`, `sq`): the zero accumulator times `69` (`hdig`'s `a0`), plus `sq`, is the
    encoding of digit `182` alone. -/
theorem horner_first (p : ParsedSig) (hp : Encodable p) {ls : List Nat} (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hval : FracCodec.ofLimbs ls = 0) :
    (FracCodec.mulAddLimbs32 69 ls ((smallDigits p).getD 182 0)).1.length = N_LIMBS ∧
    FracCodec.LimbsOK (FracCodec.mulAddLimbs32 69 ls ((smallDigits p).getD 182 0)).1 ∧
    FracCodec.ofLimbs (FracCodec.mulAddLimbs32 69 ls ((smallDigits p).getD 182 0)).1 =
      FracCodec.encode (smallRadices.drop 182) ((smallDigits p).drop 182) := by
  have hv := valid_smallDigits hp
  obtain ⟨_, hlt⟩ := (valid_iff_getD _ _).mp hv
  have hxr : (smallDigits p).getD 182 0 < smallRadices.getD 182 0 := hlt 182 (by rw [smallDigits_length]; omega)
  have h64 : smallRadices.getD 182 0 = 64 := by
    rw [show (182 : Nat) = 4 + 178 from rfl, smallRadices_getD_hi (by norm_num)]; rfl
  rw [h64] at hxr
  have hxc : (smallDigits p).getD 182 0 < 2 ^ 32 := by omega
  obtain ⟨hok', _⟩ := FracCodec.mulAddLimbs32_ok (by norm_num : (69 : Nat) ≤ 2 ^ 32) hok hxc
  have hspec := FracCodec.mulAddLimbs32_spec 69 ls ((smallDigits p).getD 182 0)
  have henc := encode_drop_succ (rs := smallRadices) (xs := smallDigits p) (i := 182)
    (by rw [smallRadices_length]; omega) (by rw [smallDigits_length]; omega)
  have hnil : FracCodec.encode (smallRadices.drop (182 + 1)) ((smallDigits p).drop (182 + 1)) = 0 := by
    rw [List.drop_eq_nil_of_le (by rw [smallRadices_length]), FracCodec.encode_nil_left]
  rw [hnil, Nat.mul_zero, Nat.add_zero] at henc
  rw [hval, Nat.zero_mul, Nat.zero_add] at hspec
  have hP : (smallDigits p).getD 182 0 < 2 ^ (32 * ls.length) := by
    rw [hlen]; unfold N_LIMBS; omega
  have hc0 : (FracCodec.mulAddLimbs32 69 ls ((smallDigits p).getD 182 0)).2 = 0 := by
    rcases Nat.eq_zero_or_pos (FracCodec.mulAddLimbs32 69 ls ((smallDigits p).getD 182 0)).2 with h | h
    · exact h
    · exfalso
      have h1 := Nat.le_mul_of_pos_right (2 ^ (32 * ls.length)) h
      omega
  refine ⟨by rw [FracCodec.length_mulAddLimbs32, hlen], hok', ?_⟩
  rw [hc0, Nat.mul_zero, Nat.add_zero] at hspec
  rw [hspec, henc]

/-- Horner invariant at the loop head (`pcP 10`, `s1 = i`): the limbs hold the encoding of the digits after
    node `i`'s. -/
def HorInv (s0 : MachineState) (p : ParsedSig) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (4 + hcount (i + 1)))
      ((smallDigits p).drop (4 + hcount (i + 1)))) ∧
  WbufZero u ∧ PsFrame s0 u

/-- Steps / cycles of Horner iteration `i ≤ 178` (`R` = node `13` only decrements). -/
def hcost (i : Nat) : Nat := if i = 13 then 4 else 337
def hcostc (i : Nat) : Nat := if i = 13 then 4 else 454

theorem ps_hor_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : ∀ i < 179, NarrAt s0 i (narrNodeOf p i)) (i : Nat) (hi : i ≤ 178) (u : MachineState)
    (hpc : u.pc = pcP 10) (hinv : HorInv s0 p i u) :
    ∃ v, Steps signImage u (hcost i) (hcostc i) v ∧ v.pc = (if 1 ≤ i then pcP 10 else pcP 30) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (4 + hcount i)) ((smallDigits p).drop (4 + hcount i))) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr⟩ := hinv
  have hst0 := symRun_reloc psS10 psI10 (CodeAt.sub codeAt_ps 10 2 (by decide)) u hpc trivial
  set u0 := psS10.res.st.toState u (psS10.res.pc.eval u + (pcP 10 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP10 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM10 u _
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0pc : u0.pc = (if i = 13 then pcP 28 else pcP 12) := by
    simp only [hu0, SymState.toState_pc, psS10.res, E.eval, CmpOp.eval, h9]
    by_cases h : i = 13
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 13#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := by rw [hr0 .x9 (by decide), h9]
  -- the common tail `addi s1, s1, -1; bgez s1, ps_hor`
  have htail : ∀ w : MachineState, w.pc = pcP 28 → w.getReg .x9 = BitVec.ofNat 64 i → PsFrame s0 w →
      ∃ v, Steps signImage w 2 2 v ∧ v.pc = (if 1 ≤ i then pcP 10 else pcP 30) ∧
        v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧ (∀ a, v.getMem a = w.getMem a) ∧
        PsFrame s0 v := by
    intro w hwpc hw9 hwfr
    have hst := symRun_reloc psS28 psI28 (CodeAt.sub codeAt_ps 28 2 (by decide)) w hwpc trivial
    set v := psS28.res.st.toState w (psS28.res.pc.eval w + (pcP 28 - 0x1000#64)) with hv
    have hr : RegsPreserved [.x9] w v := SymState.regsPreserved psP28 w _
    have hm : ∀ a, v.getMem a = w.getMem a := SymState.memEq_of_nil psM28 w _
    refine ⟨v, hst, ?_, ?_, hm, hwfr.step hsp (c := [.x9]) (by decide) (by decide) hr (fun a _ => hm a)⟩
    · simp only [hv, SymState.toState_pc, psS28.res, E.eval, CmpOp.eval, BinOp.eval, hw9]
      by_cases h1 : 1 ≤ i
      · rw [if_pos h1, show i = (i - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
          show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
        simp only [show ¬ (i - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
      · rw [if_neg h1, show i = 0 by omega]; decide
    · simp only [hv, SymState.toState_getReg, psS28.res, RegFile.get, E.eval, BinOp.eval, hw9]
  by_cases hR : i = 13
  · rw [if_pos hR] at hu0pc
    obtain ⟨v, hs1, hpc1, hx9, hm1, hfr1⟩ := htail u0 hu0pc hu0x9 hfr0
    refine ⟨v, Steps.of_eq (hst0.trans hs1) (by rw [hR]; try rfl) (by rw [hR]; try rfl), hpc1, hx9,
      ⟨ls, hlen, hok, LimbsAt.of_getMem' (LimbsAt.of_getMem' hla hm0) hm1, ?_⟩,
      fun k hk => by rw [hm1, hm0]; exact hwz k hk, hfr1⟩
    rw [hval, hR]; try rfl
  · rw [if_neg hR] at hu0pc
    have hi' : i < 179 := by omega
    have hst1 := symRun_reloc psS12 psI12 (CodeAt.sub codeAt_ps 12 1 (by decide)) u0 hu0pc trivial
    set u1 := psS12.res.st.toState u0 (psS12.res.pc.eval u0 + (pcP 12 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved psP12 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM12 u0 _
    have hu1pc : u1.pc = pcP 13 := by simp only [hu1, SymState.toState_pc, psS12.res, E.eval]; decide
    have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hdg := smallDigit_node p (i := i) (by omega) hR (by omega)
    obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := ps_call_rsn s0 hsp 13 0xf40ff0ef#32 0x1ff740#21 rfl rfl
      (by decide) (by norm_num) u1 hu1pc hfr1 i (by unfold N_NARR; omega)
      (by simp only [hu1, SymState.toState_getReg, psS12.res, RegFile.get, E.eval, hu0x9]) (narrNodeOf p i)
      (hfr1.narr hsp (by unfold N_NARR; omega) (hnarr i hi'))
    have hst3 := symRun_reloc psS14 psI14 (CodeAt.sub codeAt_ps 14 13 (by decide)) u2 hpc2 trivial
    set u3 := psS14.res.st.toState u2 (psS14.res.pc.eval u2 + (pcP 14 - 0x1000#64)) with hu3
    have hr3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u2 u3 := SymState.regsPreserved psP14 u2 _
    have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM14 u2 _
    have hu3pc : u3.pc = pcP 27 := by simp only [hu3, SymState.toState_pc, psS14.res, E.eval]; decide
    have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hu0x9]
    have hnb := wireNb_cases i
    have hsh1 : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
      rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
    have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hdig : u3.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (4 + hcount i) 0) := by
      simp only [hu3, SymState.toState_getReg, psS14.res, RegFile.get, E.eval, hu2x9]
      rw [kindNb_eval i (by omega), h15, h16]
      simp only [BinOp.eval, hsh1, hsub, hsh2]
      rw [hiDigit_regs _ _ hnb, hdg]
    have hrad : u3.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (4 + hcount i) 0) := by
      rw [smallRadix_node hi' hR]
      simp only [hu3, SymState.toState_getReg, psS14.res, RegFile.get, E.eval, hu2x9]
      rw [sltu13_eval i (by omega)]
      by_cases h13 : i < 13
      · simp only [h13, ↓reduceIte]; decide
      · simp only [h13, ↓reduceIte]; decide
    have hfr3 := hfr2.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
    have hsx := (valid_iff_getD _ _).mp (valid_smallDigits hp)
    have hhc := hcount_lt (show i < 180 by omega) hR
    have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := by rw [hr3 .x9 (by decide), hu2x9]
    obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_call_hdig s0 hsp u3 hu3pc hfr3 (i := i) (by omega) (by omega)
      hu3x9 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
      (lt_of_lt_of_le (hsx.2 (4 + hcount i) (by rw [smallDigits_length]; omega))
        (le_trans (smallRadices_getD_le (by omega)) (by norm_num))) ls hlen hok
      (fun j hj => by rw [getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]
                      exact hla j hj) hrad hdig
    have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := by rw [hr4 .x9 (by decide), hu3x9]
    obtain ⟨v, hs5, hpc5, hx9, hm5, hfr5⟩ := htail u4 hpc4 hu4x9 hfr4
    obtain ⟨hlen', hok', hval'⟩ := horner_step p hp (d := 4 + hcount i) (by omega) hlen hok
      (by rw [hval, hcount_succ hR, Nat.add_assoc])
    refine ⟨v, Steps.of_eq ((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hs5))
      (by rw [show hcost i = 337 by simp [hcost, hR]]; try rfl)
      (by rw [show hcostc i = 454 by simp [hcostc, hR]]; try rfl), hpc5, hx9,
      ⟨_, hlen', hok', LimbsAt.of_getMem' hla4 hm5, hval'⟩, ?_, hfr5⟩
    intro k hk
    rw [hm5, hm4 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm2, hm1, hm0]; exact hwz k hk

set_option maxHeartbeats 1000000 in
/-- Horner iteration `179`, the top node's quotient digit `sq` (`345 + nsCost` steps). -/
theorem ps_hor_179 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (x : Node) (hxm : InMerkle x) (hx : topStrip x = narrNodeOf p 179) (hxn : NarrAt s0 179 x)
    (u : MachineState) (hpc : u.pc = pcP 10) (hinv : HorInv s0 p 179 u) :
    ∃ v, Steps signImage u (345 + nsCost (nodeLo0 x).toNat (nodeLo1 x).toNat)
        (480 + nsCost (nodeLo0 x).toNat (nodeLo1 x).toNat) v ∧ v.pc = pcP 10 ∧ HorInv s0 p 178 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr⟩ := hinv
  have hst0 := symRun_reloc psS10 psI10 (CodeAt.sub codeAt_ps 10 2 (by decide)) u hpc trivial
  set u0 := psS10.res.st.toState u (psS10.res.pc.eval u + (pcP 10 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP10 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM10 u _
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0pc : u0.pc = pcP 12 := by
    simp only [hu0, SymState.toState_pc, psS10.res, E.eval, CmpOp.eval, h9]; decide
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 179 := by rw [hr0 .x9 (by decide), h9]
  have hst1 := symRun_reloc psS12 psI12 (CodeAt.sub codeAt_ps 12 1 (by decide)) u0 hu0pc trivial
  set u1 := psS12.res.st.toState u0 (psS12.res.pc.eval u0 + (pcP 12 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved psP12 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM12 u0 _
  have hu1pc : u1.pc = pcP 13 := by simp only [hu1, SymState.toState_pc, psS12.res, E.eval]; decide
  have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := ps_call_rsn s0 hsp 13 0xf40ff0ef#32 0x1ff740#21 rfl rfl
    (by decide) (by norm_num) u1 hu1pc hfr1 179 (by unfold N_NARR; omega)
    (by simp only [hu1, SymState.toState_getReg, psS12.res, RegFile.get, E.eval, hu0x9]) x
    (hfr1.narr hsp (by unfold N_NARR; omega) hxn)
  have hst3 := symRun_reloc psS14 psI14 (CodeAt.sub codeAt_ps 14 13 (by decide)) u2 hpc2 trivial
  set u3 := psS14.res.st.toState u2 (psS14.res.pc.eval u2 + (pcP 14 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u2 u3 := SymState.regsPreserved psP14 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM14 u2 _
  have hu3pc : u3.pc = pcP 27 := by simp only [hu3, SymState.toState_pc, psS14.res, E.eval]; decide
  have hfr3 := hfr2.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 179 := by
    rw [hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hu0x9]
  have hu3x14 : u3.getReg .x14 = BitVec.ofNat 64 (nodeLo0 x).toNat := by
    rw [hr3 .x14 (by decide), h14, bv_ofNat_self]
  have hu3x15 : u3.getReg .x15 = BitVec.ofNat 64 (nodeLo1 x).toNat := by
    rw [hr3 .x15 (by decide), h15, bv_ofNat_self]
  obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_hdig_179 s0 hsp u3 hu3pc hfr3 hu3x9 (nodeLo0 x).toNat
    (nodeLo1 x).toNat (BitVec.isLt _) (BitVec.isLt _) hu3x14 hu3x15 ls hlen hok
    (fun j hj => by rw [getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]
                    exact hla j hj)
  have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 179 := by rw [hr4 .x9 (by decide), hu3x9]
  -- the tail `addi s1, s1, -1; bgez s1, ps_hor`
  have hst5 := symRun_reloc psS28 psI28 (CodeAt.sub codeAt_ps 28 2 (by decide)) u4 hpc4 trivial
  set v := psS28.res.st.toState u4 (psS28.res.pc.eval u4 + (pcP 28 - 0x1000#64)) with hv
  have hr5 : RegsPreserved [.x9] u4 v := SymState.regsPreserved psP28 u4 _
  have hm5 : ∀ a, v.getMem a = u4.getMem a := SymState.memEq_of_nil psM28 u4 _
  have hvpc : v.pc = pcP 10 := by
    simp only [hv, SymState.toState_pc, psS28.res, E.eval, CmpOp.eval, BinOp.eval, hu4x9]; decide
  have hvx9 : v.getReg .x9 = BitVec.ofNat 64 178 := by
    simp only [hv, SymState.toState_getReg, psS28.res, RegFile.get, E.eval, BinOp.eval, hu4x9] <;> try rfl
  have hval0 : FracCodec.ofLimbs ls = 0 := by
    rw [hval, show 4 + hcount (179 + 1) = 183 from rfl, List.drop_eq_nil_of_le (by rw [smallRadices_length]),
      FracCodec.encode_nil_left]
  obtain ⟨hlen', hok', hval'⟩ := horner_first p hp hlen hok hval0
  rw [smallDigit_179 p hxm hx] at hlen' hok' hval'
  have hst0' : Steps signImage u 2 2 u0 := Steps.of_eq hst0 rfl rfl
  have hst1' : Steps signImage u0 1 1 u1 := Steps.of_eq hst1 rfl rfl
  have hst3' : Steps signImage u2 13 16 u3 := Steps.of_eq hst3 rfl rfl
  have hst5' : Steps signImage u4 2 2 v := Steps.of_eq hst5 rfl rfl
  refine ⟨v, Steps.of_eq (((((hst0'.trans hst1').trans hs2).trans hst3').trans hs4).trans hst5') (by omega)
    (by omega), hvpc, hvx9, ⟨_, hlen', hok', LimbsAt.of_getMem' hla4 hm5, ?_⟩, fun k hk => ?_,
    hfr4.step hsp (c := [.x9]) (by decide) (by decide) hr5 (fun a _ => hm5 a)⟩
  · rw [hval']; rfl
  · have hk' : (wbufW k).toNat = 0x5000 + 8 * k := wbufW_toNat (by omega)
    rw [hm5, hm4 _ (Or.inr (by rw [hk']; omega)) (Or.inr (by rw [hk']; omega))
      (by rw [hk']; have := hsp.2.1; omega), hm3, hm2, hm1, hm0]
    exact hwz k hk

/-- Total steps / cycles of Horner iterations `i, i - 1, …, 0` (`i ≤ 178`). -/
def hsum : Nat → Nat
  | 0 => hcost 0
  | i + 1 => hcost (i + 1) + hsum i

def hsumc : Nat → Nat
  | 0 => hcostc 0
  | i + 1 => hcostc (i + 1) + hsumc i

theorem ps_hor_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : ∀ i < 179, NarrAt s0 i (narrNodeOf p i)) :
    ∀ i, i ≤ 178 → ∀ u : MachineState, u.pc = pcP 10 → HorInv s0 p i u →
      ∃ v, Steps signImage u (hsum i) (hsumc i) v ∧ v.pc = pcP 30 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
          FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 4) ((smallDigits p).drop 4)) ∧
        WbufZero v ∧ PsFrame s0 v := by
  intro i
  induction i with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, hls, hwz, hfr⟩ := ps_hor_iter s0 hsp p hp hnarr 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, hs, hpc1, hls, hwz, hfr⟩
  | succ i ih =>
    intro hi u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_hor_iter s0 hsp p hp hnarr (i + 1) hi u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, hs.trans hs2, hpc2, hres⟩

set_option maxRecDepth 100000 in
theorem hsum_178 : hsum 178 = 59990 ∧ hsumc 178 = 80816 := by decide +kernel

theorem limbsAt_zero {u : MachineState} (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) :
    LimbsAt u (List.replicate 38 0) := by
  intro i hi
  unfold N_LIMBS at hi
  have hal : alignToDword (limbA i) = BitVec.ofNat 64 (0x4800 + 8 * (i / 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, limbA_toNat (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have hx : ∀ q, extractWord32 0#64 q = 0#32 := by
    intro q; apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [extractWord32_getLsbD]; simp
  have hg : (List.replicate 38 0).getD i 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  rw [hg]
  simp only [MachineState.getWord32, hal, hz (i / 2) (by omega), hx]
  rfl

theorem ps_q1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : ∀ i < 179, NarrAt s0 i (narrNodeOf p i)) (x : Node) (hxm : InMerkle x)
    (hx : topStrip x = narrNodeOf p 179) (hxn : NarrAt s0 179 x) (u : MachineState) (hpc : u.pc = pcP 9)
    (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u (60336 + nsCost (nodeLo0 x).toNat (nodeLo1 x).toNat)
        (81297 + nsCost (nodeLo0 x).toNat (nodeLo1 x).toNat) v ∧ v.pc = pcP 30 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 4) ((smallDigits p).drop 4)) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS9 psI9 (CodeAt.sub codeAt_ps 9 1 (by decide)) u hpc trivial
  set u0 := psS9.res.st.toState u (psS9.res.pc.eval u + (pcP 9 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP9 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM9 u _
  have hu0pc : u0.pc = pcP 10 := by simp only [hu0, SymState.toState_pc, psS9.res, E.eval]; decide
  have hinv : HorInv s0 p 179 u0 := by
    refine ⟨?_, ⟨List.replicate 38 0, by simp [N_LIMBS], fun l hl => ?_,
      LimbsAt.of_getMem' (limbsAt_zero hz) hm0, ?_⟩, fun k hk => ?_,
      hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS9.res, RegFile.get, E.eval] <;> try rfl
    · rw [List.eq_of_mem_replicate hl]; norm_num
    · rw [show 4 + hcount (179 + 1) = 183 from rfl, List.drop_eq_nil_of_le (by rw [smallRadices_length]),
        FracCodec.encode_nil_left]
      simp [FracCodec.ofLimbs]
    · rw [hm0, show wbufW k = BitVec.ofNat 64 (0x4800 + 8 * (256 + k)) by unfold wbufW; congr 1; omega]
      exact hz (256 + k) (by omega)
  obtain ⟨u1, hs1, hpc1, hinv1⟩ := ps_hor_179 s0 hsp p hp x hxm hx hxn u0 hu0pc hinv
  obtain ⟨v, hs2, hpc2, hres⟩ := ps_hor_loop s0 hsp p hp hnarr 178 le_rfl u1 hpc1 hinv1
  rw [hsum_178.1, hsum_178.2] at hs2
  exact ⟨v, Steps.of_eq ((Steps.of_eq hst0 rfl rfl : Steps signImage u 1 1 u0).trans (hs1.trans hs2))
    (by omega) (by omega), hpc2, hres⟩

/-! ### Phase 2: Horner over the four counters (`1 + 4 × 322` steps)

The counter radix is `htMaxCtr l = HT_PARAMS[l] + 64`, loaded by `ctr_radix` (word `31`; word `32` is a `nop`); the
counter is loaded by `ld a1, 856(t0)` with `t0 = (s1 << 3) + 0x1000`. -/

theorem ctr_addr (l : Nat) : (BitVec.ofNat 64 l <<< 3) + 4952#64 = ctrW l := by
  rw [bv_ofNat_shl, show (4952#64 : Word) = BitVec.ofNat 64 4952 from rfl, bv_ofNat_add]; unfold ctrW
  rw [show l * 2 ^ 3 + 4952 = 0x1358 + 8 * l by omega]

def CtrInvP (s0 : MachineState) (p : ParsedSig) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (l + 1)) ((smallDigits p).drop (l + 1))) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_ctr_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : CtrRadixAt s0)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 31) (hinv : CtrInvP s0 p l u) :
    ∃ v, Steps signImage u 322 436 v ∧ v.pc = (if 1 ≤ l then pcP 31 else pcP 40) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop l) ((smallDigits p).drop l)) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr⟩ := hinv
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  -- word 31: `jal ctr_radix`
  obtain ⟨ua, hsa, hpca, ha0a, hra, hma, hfra⟩ := ps_call_ctr s0 hsp ht u hpc hfr hl h9
  have hua9 : ua.getReg .x9 = BitVec.ofNat 64 l := by rw [hra .x9 (by decide), h9]
  -- words 32..36: `nop; slli t0, s1, 3; lui t1, 1; add t0, t0, t1; ld a1, 856(t0)`
  have hobl : psS32.res.obligs ua := by
    simp only [Result.obligs, psS32.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hua9, h3]
    rw [ctr_addr]
    exact accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega)
  have hst0 := symRun_reloc psS32 psI32 (CodeAt.sub codeAt_ps 32 5 (by decide)) ua hpca hobl
  set u0 := psS32.res.st.toState ua (psS32.res.pc.eval ua + (pcP 32 - 0x1000#64)) with hu0
  have hr0' : RegsPreserved [.x5, .x6, .x11] ua u0 := SymState.regsPreserved psP32 ua _
  have hm0' : ∀ a, u0.getMem a = ua.getMem a := SymState.memEq_of_nil psM32 ua _
  have hr0 : RegsPreserved [.x1, .x5, .x6, .x10, .x11] u u0 := hra.trans hr0' (by decide) (by decide)
  have hm0 : ∀ a, u0.getMem a = u.getMem a := fun a => (hm0' a).trans (hma a)
  have hu0pc : u0.pc = pcP 37 := by simp only [hu0, SymState.toState_pc, psS32.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD l 0) := by
    rw [hr0' .x10 (by decide), ha0a, smallRadices_getD_lo hl, htWireRadix_eq]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS32.res, RegFile.get, E.eval, BinOp.eval, hua9, h3]
    rw [ctr_addr, hma, hfr.keep hsp (Or.inl (by rw [ctrW_toNat hl]; omega)), hctrs ⟨l, by unfold D_LAYERS; omega⟩,
      smallDigits_getD_lo p hl]
  have hfr0 := hfra.step hsp (c := [.x5, .x6, .x11]) (by decide) (by decide) hr0' (fun a _ => hm0' a)
  have hsx := (valid_iff_getD _ _).mp (valid_smallDigits hp)
  obtain ⟨u1, hs1, hpc1, hla1, hr1, hm1, hfr1⟩ := ps_call_muladd s0 hsp 37 0xeedff0ef#32 0x1ffeec#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (lt_of_lt_of_le (hsx.2 l (by rw [smallDigits_length]; omega))
      (le_trans (smallRadices_getD_le (by omega)) (by norm_num))) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm0]; exact hla j hj) hu0a0 hu0a1
  have hst2 := symRun_reloc psS38 psI38 (CodeAt.sub codeAt_ps 38 2 (by decide)) u1 hpc1 trivial
  set v := psS38.res.st.toState u1 (psS38.res.pc.eval u1 + (pcP 38 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved psP38 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM38 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  obtain ⟨hlen', hok', hval'⟩ := horner_step p hp (d := l) (by omega) hlen hok hval
  refine ⟨v, Steps.of_eq (((hsa.trans hst0).trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla1 hm2, hval'⟩, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS38.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    by_cases h1 : 1 ≤ l
    · rw [if_pos h1, show l = (l - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
        show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [show ¬ (l - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
    · rw [if_neg h1, show l = 0 by omega]; decide
  · simp only [hv, SymState.toState_getReg, psS38.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
  · intro k hk
    rw [hm2, hm1 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm0]; exact hwz k hk
  · exact hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem ps_ctr_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : CtrRadixAt s0) :
    ∀ l, l < 4 → ∀ u : MachineState, u.pc = pcP 31 → CtrInvP s0 p l u →
      ∃ v, Steps signImage u (322 * (l + 1)) (436 * (l + 1)) v ∧ v.pc = pcP 40 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
          FracCodec.ofLimbs ls = smallOf p) ∧ WbufZero v ∧ PsFrame s0 v := by
  intro l
  induction l with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, ⟨ls, hl1, hl2, hl3, hl4⟩, hwz, hfr⟩ := ps_ctr_iter s0 hsp p hp hctrs ht 0 (by norm_num) u
      hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, by simpa using hs, hpc1, ⟨ls, hl1, hl2, hl3, by rw [hl4]; rfl⟩, hwz, hfr⟩
  | succ l ih =>
    intro hl u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_ctr_iter s0 hsp p hp hctrs ht (l + 1) hl u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, Steps.of_eq (hs.trans hs2) (by ring) (by ring), hpc2, hres⟩

theorem ps_q2 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : CtrRadixAt s0)
    (u : MachineState) (hpc : u.pc = pcP 30)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
      FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 4) ((smallDigits p).drop 4))
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1289 1745 v ∧ v.pc = pcP 40 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = smallOf p) ∧ WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS30 psI30 (CodeAt.sub codeAt_ps 30 1 (by decide)) u hpc trivial
  set u0 := psS30.res.st.toState u (psS30.res.pc.eval u + (pcP 30 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP30 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM30 u _
  have hu0pc : u0.pc = pcP 31 := by simp only [hu0, SymState.toState_pc, psS30.res, E.eval]; decide
  obtain ⟨ls, hl1, hl2, hl3, hl4⟩ := hls
  have hinv0 : CtrInvP s0 p 3 u0 := by
    refine ⟨?_, ⟨ls, hl1, hl2, LimbsAt.of_getMem' hl3 hm0, by rw [hl4]⟩, fun k hk => by rw [hm0]; exact hwz k hk,
      hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    simp only [hu0, SymState.toState_getReg, psS30.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_ctr_loop s0 hsp p hp hctrs ht 3 (by norm_num) u0 hu0pc hinv0
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

/-! ### `WBUF` bit-level store lemmas -/

theorem wbuf_align32 {j : Nat} (hj : j < 736) :
    alignToDword (BitVec.ofNat 64 (0x5000 + 4 * j)) = wbufW (j / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), wbufW_toNat (by omega)]; omega

theorem wbuf_bo32 {j : Nat} (hj : j < 736) : byteOffset (BitVec.ofNat 64 (0x5000 + 4 * j)) / 4 = j % 2 := by
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem wbuf_align8 {k : Nat} (hk : k < 2944) : alignToDword (BitVec.ofNat 64 (0x5000 + k)) = wbufW (k / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), wbufW_toNat (by omega)]; omega

theorem wbuf_bo8 {k : Nat} (hk : k < 2944) : byteOffset (BitVec.ofNat 64 (0x5000 + k)) = k % 8 := by
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem wbufBit_setWord32 (s : MachineState) {j : Nat} (hj : j < 736) (v : BitVec 32) {b : Nat} (hb : b < 23552) :
    WbufBit (s.setWord32 (BitVec.ofNat 64 (0x5000 + 4 * j)) v) b =
      if b / 32 = j then v.getLsbD (b % 32) else WbufBit s b := by
  unfold WbufBit
  simp only [MachineState.setWord32, wbuf_align32 hj, wbuf_bo32 hj]
  by_cases hd : b / 64 = j / 2
  · rw [hd, MachineState.getMem_setMem_eq, replaceWord32_getLsbD _ _ _ (by omega) _ (by omega)]
    by_cases hbj : b / 32 = j
    · rw [if_pos hbj, if_pos (by omega)]; congr 1; omega
    · rw [if_neg hbj, if_neg (by omega)]
  · rw [MachineState.getMem_setMem_ne (fun h => hd (wbufW_inj (by omega) (by omega) h)), if_neg (by omega)]

theorem wbuf_getByte_bit (s : MachineState) {k r : Nat} (hk : k < 2944) (hr : r < 8) :
    (s.getByte (BitVec.ofNat 64 (0x5000 + k))).getLsbD r = WbufBit s (8 * k + r) := by
  unfold WbufBit
  simp only [MachineState.getByte, extractByte_getLsbD, wbuf_align8 hk, wbuf_bo8 hk, hr, decide_true,
    Bool.true_and]
  rw [show (8 * k + r) / 64 = k / 8 by omega, show (8 * k + r) % 64 = k % 8 * 8 + r by omega]

/-! ### Phase 3: `LIMBS → WBUF` (`231` steps) -/

def LcpInvP (s0 : MachineState) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (0x5000 + 4 * k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (37 - k) ∧ LimbsAt u ls ∧
  (∀ b < 23552, WbufBit u b = (if b < 32 * k then (FracCodec.ofLimbs ls).testBit b else false)) ∧ PsFrame s0 u

theorem limb_bit {ls : List Nat} (hok : FracCodec.LimbsOK ls) {u : MachineState} (hla : LimbsAt u ls) {k : Nat}
    (hk : k < 38) (r : Nat) (hr : r < 32) :
    (u.getWord32 (limbA k)).getLsbD r = (FracCodec.ofLimbs ls).testBit (32 * k + r) := by
  rw [← BitVec.testBit_toNat, hla k (by unfold N_LIMBS; omega), ofLimbs_getD ls hok k, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  simp [hr, Nat.add_comm]

/-- One limb copy `lwu t3, 0(t0); sw t3, 0(t1)` from `LIMBS[k]` to `WBUF + 4k` (code index `idx`). -/
theorem ps_limb_copy (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hok : FracCodec.LimbsOK ls)
    (k : Nat) (hk : k < 38) (idx : Nat) (hidx1 : psLit[idx]? = some 0x0002ee03#32)
    (hidx2 : psLit[idx + 1]? = some 0x01c32023#32) (u : MachineState) (hpc : u.pc = pcP idx)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k)) (h6 : u.getReg .x6 = BitVec.ofNat 64 (0x5000 + 4 * k))
    (hla : LimbsAt u ls)
    (hwb : ∀ b < 23552, WbufBit u b = (if b < 32 * k then (FracCodec.ofLimbs ls).testBit b else false))
    (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 2 2 v ∧ v.pc = pcP (idx + 2) ∧ RegsPreserved [.x28] u v ∧ LimbsAt v ls ∧
      (∀ b < 23552, WbufBit v b = (if b < 32 * (k + 1) then (FracCodec.ofLimbs ls).testBit b else false)) ∧
      PsFrame s0 v := by
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_ps idx 0x0002ee03#32 (rd := .x28) (rs := .x5) hidx1 rfl
    (by decide) u hpc (by rw [h5]; exact limbA_valid (i := k) (by omega))
  have hA : (BitVec.ofNat 64 (0x5000 + 4 * k)).toNat = 0x5000 + 4 * k := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_ps (idx + 1) 0x01c32023#32 (rs1 := .x6) (rs2 := .x28) hidx2 rfl
    u1 hpc1 (by rw [hr1 .x6 (by decide), h6]
                exact accessValid_of_nat _ 4 (by rw [hA]; unfold MEMORY_BYTES; omega) (by rw [hA]; omega))
  have hu1x6 : u1.getReg .x6 = BitVec.ofNat 64 (0x5000 + 4 * k) := by rw [hr1 .x6 (by decide), h6]
  have hword : (u1.getReg .x28).truncate 32 = u.getWord32 (limbA k) := by rw [hx28, trunc32_zext32, h5]; rfl
  have hfar : ∀ a : Word, (a.toNat < 0x5000 + 4 * k - (0x5000 + 4 * k) % 8 ∨
      0x5000 + 4 * k - (0x5000 + 4 * k) % 8 + 8 ≤ a.toNat) → u2.getMem a = u.getMem a := by
    intro a ha
    rw [hm2, hu1x6, getMem_setWord32_ne _ _ _ _ (by intro h; rw [h, alignToDword_toNat, hA] at ha; omega), hm1]
  refine ⟨u2, Steps.of_eq (hs1.trans hs2) rfl rfl, hpc2, (RegsPreserved.sigCat hr1 hr2).mono (by decide), ?_, ?_, ?_⟩
  · intro i hi
    unfold N_LIMBS at hi
    unfold MachineState.getWord32
    rw [hfar _ (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
    exact hla i (by unfold N_LIMBS; omega)
  · intro b hb
    have e : WbufBit u2 b = WbufBit (u.setWord32 (BitVec.ofNat 64 (0x5000 + 4 * k)) (u.getWord32 (limbA k))) b := by
      unfold WbufBit; rw [hm2, hu1x6, hword, setWord32_congr hm1]
    rw [e, wbufBit_setWord32 _ (by omega) _ hb]
    by_cases hbk : b / 32 = k
    · rw [if_pos hbk, if_pos (by omega), limb_bit hok hla (by omega) _ (by omega)]; congr 1; omega
    · rw [if_neg hbk, hwb b hb]
      by_cases hlt : b < 32 * k
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
  · have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    exact hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hu1x6]; exact setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x5b80) (by rw [hA]; omega)
        (by rw [hA]; omega) (by norm_num) (by norm_num) a (by
          have := ha (0x4800, 0x5b80) (by simp [psRegions]); simpa using this))

theorem ps_lcp_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hok : FracCodec.LimbsOK ls)
    (k : Nat) (hk : k < 37) (u : MachineState) (hpc : u.pc = pcP 44) (hinv : LcpInvP s0 ls k u) :
    ∃ v, Steps signImage u 6 6 v ∧ v.pc = (if k + 1 = 37 then pcP 50 else pcP 44) ∧ LcpInvP s0 ls (k + 1) v := by
  obtain ⟨h5, h6, h7, hla, hwb, hfr⟩ := hinv
  obtain ⟨u2, hs2, hpc2, hr2, hla2, hwb2, hfr2⟩ := ps_limb_copy s0 hsp ls hok k (by omega) 44 rfl rfl u hpc h5 h6
    hla hwb hfr
  have hst3 := symRun_reloc psS46 psI46 (CodeAt.sub codeAt_ps 46 4 (by decide)) u2 hpc2 trivial
  set v := psS46.res.st.toState u2 (psS46.res.pc.eval u2 + (pcP 46 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved psP46 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM46 u2 _
  have hk1bv : BitVec.ofNat 64 (37 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (37 - (k + 1)) := by
    rw [show 37 - k = (37 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq (hs2.trans hst3) rfl rfl, ?_, ?_, ?_, ?_, LimbsAt.of_getMem' hla2 hm3,
    fun b hb => by unfold WbufBit; rw [hm3]; exact hwb2 b hb,
    hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, psS46.res, E.eval, CmpOp.eval, BinOp.eval, hr2 .x7 (by decide), h7, hk1bv]
    by_cases h0 : k + 1 = 37
    · rw [if_pos h0, show 37 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (37 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS46.res, RegFile.get, E.eval, BinOp.eval, hr2 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, psS46.res, RegFile.get, E.eval, BinOp.eval, hr2 .x6 (by decide), h6]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x5000 + 4 * k + 4 = 0x5000 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, psS46.res, RegFile.get, E.eval, BinOp.eval, hr2 .x7 (by decide), h7, hk1bv]

theorem ps_lcp_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hok : FracCodec.LimbsOK ls) :
    ∀ m k, k + m = 37 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 44 → LcpInvP s0 ls k u →
      ∃ v, Steps signImage u (6 * m) (6 * m) v ∧ v.pc = pcP 50 ∧ LcpInvP s0 ls 37 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_lcp_iter s0 hsp ls hok k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 37 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem ps_q3 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (u : MachineState) (hpc : u.pc = pcP 40) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hla : LimbsAt u ls) (hval : FracCodec.ofLimbs ls = smallOf p) (hwz : WbufZero u)
    (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 231 231 v ∧ v.pc = pcP 55 ∧ v.getReg .x9 = BitVec.ofNat 64 0 ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos 0) ∧ v.getReg .x19 = BitVec.ofNat 64 179 ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos 0 then sigBit p b else false)) ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS40 psI40 (CodeAt.sub codeAt_ps 40 4 (by decide)) u hpc trivial
  set u0 := psS40.res.st.toState u (psS40.res.pc.eval u + (pcP 40 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP40 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM40 u _
  have hu0pc : u0.pc = pcP 44 := by simp only [hu0, SymState.toState_pc, psS40.res, E.eval]; decide
  have hinv0 : LcpInvP s0 ls 0 u0 := by
    refine ⟨?_, ?_, ?_, LimbsAt.of_getMem' hla hm0, fun b hb => ?_,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval] <;> try rfl
    · unfold WbufBit; rw [hm0, hwz (b / 64) (by omega)]; simp
  obtain ⟨u1, hs1, hpc1, h5, h6, _, hla1, hwb1, hfr1⟩ := ps_lcp_loop s0 hsp ls hok 37 0 rfl (by norm_num) u0 hu0pc hinv0
  obtain ⟨u2, hs2, hpc2, hr2, hla2, hwb2, hfr2⟩ := ps_limb_copy s0 hsp ls hok 37 (by omega) 50 rfl rfl u1 hpc1 h5 h6
    hla1 hwb1 hfr1
  have hst4 := symRun_reloc psS52 psI52 (CodeAt.sub codeAt_ps 52 3 (by decide)) u2 hpc2 trivial
  set v := psS52.res.st.toState u2 (psS52.res.pc.eval u2 + (pcP 52 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9, .x18, .x19] u2 v := SymState.regsPreserved psP52 u2 _
  have hm4 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM52 u2 _
  have hsmall := smallOf_lt hp
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    hfr2.step hsp (c := [.x9, .x18, .x19]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS52.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS52.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS52.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS52.res, RegFile.get, E.eval] <;> try rfl
  · intro b hb
    unfold WbufBit; rw [hm4]
    have := hwb2 b hb; unfold WbufBit at this; rw [this, wirePos_0, hval]
    by_cases hlt : b < 1189
    · rw [if_pos (by omega), if_pos hlt, sigBit_small p hlt]
    · rw [if_neg hlt]
      by_cases h2 : b < 32 * (37 + 1)
      · rw [if_pos h2]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hsmall (Nat.pow_le_pow_right (by decide) (by omega)))
      · rw [if_neg h2]

/-! ### Phase 4: the raw-stream walk over wire nodes `0..178` (`178 × 67 + 62` steps), then `gcpk2` (node `179`) -/

/-- One `put_bits` of a correct field extends the `WBUF` prefix invariant. -/
theorem wbuf_put_step {u v : MachineState} (p : ParsedSig) (pos n : Nat) (w : Word)
    (hput : ∀ b, b < 2 ^ 20 → WbufBit v b =
      (WbufBit u b || (decide (pos ≤ b) && decide (b < pos + n) && w.getLsbD (b - pos))))
    (hinv : ∀ b < 23552, WbufBit u b = (if b < pos then sigBit p b else false))
    (hw : ∀ j < n, w.getLsbD j = sigBit p (pos + j)) :
    ∀ b < 23552, WbufBit v b = (if b < pos + n then sigBit p b else false) := by
  intro b hb
  rw [hput b (by omega), hinv b hb]
  by_cases h1 : b < pos
  · simp [h1, show b < pos + n by omega]
  · by_cases h2 : b < pos + n
    · rw [hw (b - pos) (by omega), show pos + (b - pos) = b by omega]
      simp [h1, h2, show pos ≤ b by omega]
    · simp [h1, h2]

def PWalkInv (s0 : MachineState) (p : ParsedSig) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 179 ∧
  (∀ b < 23552, WbufBit u b = (if b < wirePos i then sigBit p b else false)) ∧ PsFrame s0 u

theorem ps_walk_pre (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : ∀ i < 179, NarrAt s0 i (narrNodeOf p i))
    (i : Nat) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcP 55) (hinv : PWalkInv s0 p i u) :
    ∃ v, Steps signImage u 35 35 v ∧ v.pc = (if i = 13 then pcP 73 else pcP 63) ∧
      v.getReg .x15 = nodeLo1 (narrNodeOf p i) ∧
      v.getReg .x9 = BitVec.ofNat 64 i ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
      v.getReg .x19 = BitVec.ofNat 64 179 ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos i + 64 then sigBit p b else false)) ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, h19, hwb, hfr⟩ := hinv
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hp1 := wirePos_succ (show i < 180 by omega)
  have hw : 97 ≤ wireW i := by unfold wireW wireNb; split_ifs <;> omega
  have hst0 := symRun_reloc psS55 psI55 (CodeAt.sub codeAt_ps 55 1 (by decide)) u hpc trivial
  set u0 := psS55.res.st.toState u (psS55.res.pc.eval u + (pcP 55 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP55 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM55 u _
  have hu0pc : u0.pc = pcP 56 := by simp only [hu0, SymState.toState_pc, psS55.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, h14, h15, h16, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 56 0xe94ff0ef#32 0x1ff694#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, psS55.res, RegFile.get, E.eval, h9]) (narrNodeOf p i)
    (hfr0.narr hsp (by unfold N_NARR; omega) (hnarr i hi))
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst2 := symRun_reloc psS57 psI57 (CodeAt.sub codeAt_ps 57 3 (by decide)) u1 hpc1 trivial
  set u2 := psS57.res.st.toState u1 (psS57.res.pc.eval u1 + (pcP 57 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x12] u1 u2 := SymState.regsPreserved psP57 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM57 u1 _
  have hu2pc : u2.pc = pcP 60 := by simp only [hu2, SymState.toState_pc, psS57.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, hput, hr3, hfr3⟩ := ps_call_putbits s0 hsp 60 0xec1ff0ef#32 0x1ffec0#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i) 64 (nodeLo0 (narrNodeOf p i)) (by omega) (by norm_num) le_rfl
    (by simp only [hu2, SymState.toState_getReg, psS57.res, RegFile.get, E.eval, hu1x18])
    (by simp only [hu2, SymState.toState_getReg, psS57.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, psS57.res, RegFile.get, E.eval, h14])
  have hst4 := symRun_reloc psS61 psI61 (CodeAt.sub codeAt_ps 61 2 (by decide)) u3 hpc3 trivial
  set v := psS61.res.st.toState u3 (psS61.res.pc.eval u3 + (pcP 61 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x5] u3 v := SymState.regsPreserved psP61 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil psM61 u3 _
  have hu3 : RegsPreserved [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] u1 u3 :=
    (RegsPreserved.sigCat hr2 hr3).mono (by decide)
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := by
    rw [hu3 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hwb3 := wbuf_put_step p (wirePos i) 64 (nodeLo0 (narrNodeOf p i)) hput
    (fun b hb => by unfold WbufBit; rw [hm2, hm1, hm0]; exact hwb b hb)
    (fun j hj => by rw [nodeLo0_getLsbD _ hj, sigBit_wire p (by omega) (by omega)])
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, hfr3.step hsp (c := [.x5]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS61.res, E.eval, CmpOp.eval, hu3x9]
    by_cases h : i = 13
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 13#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · rw [hr4 .x15 (by decide), hu3 .x15 (by decide), h15]
  · rw [hr4 .x9 (by decide), hu3x9]
  · rw [hr4 .x18 (by decide), hu3 .x18 (by decide), hu1x18]
  · rw [hr4 .x19 (by decide), hu3 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19]
  · intro b hb; unfold WbufBit; rw [hm4]; exact hwb3 b hb

theorem ps_walk_lo (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (i : Nat) (hi : i < 179)
    (hR : i ≠ 13) (u : MachineState) (hpc : u.pc = pcP 63) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h15 : u.getReg .x15 = nodeLo1 (narrNodeOf p i)) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (hwb : ∀ b < 23552, WbufBit u b = (if b < wirePos i + 64 then sigBit p b else false)) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 30 30 v ∧ v.pc = pcP 78 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29] u v ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos (i + 1) then sigBit p b else false)) ∧ PsFrame s0 v := by
  have hw1 : wirePos (i + 1) = wirePos i + 64 + wireNb i := by
    rw [wirePos_succ (by omega), wireW_of_ne hR (by omega)]; omega
  have hnb := wireNb_cases i
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hst0 := symRun_reloc psS63 psI63 (CodeAt.sub codeAt_ps 63 6 (by decide)) u hpc trivial
  set u0 := psS63.res.st.toState u (psS63.res.pc.eval u + (pcP 63 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] u u0 := SymState.regsPreserved psP63 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM63 u _
  have hu0pc : u0.pc = pcP 69 := by simp only [hu0, SymState.toState_pc, psS63.res, E.eval]; decide
  have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, psS63.res, RegFile.get, E.eval, h9]; exact kindNb_eval i (by omega)
  obtain ⟨u1, hs1, hpc1, hput, hr1, hfr1⟩ := ps_call_putbits s0 hsp 69 0xe9dff0ef#32 0x1ffe9c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x5, .x6, .x10, .x11, .x12]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos i + 64) (wireNb i) (nodeLo1 (narrNodeOf p i)) (by omega) (by omega) (by omega)
    (by simp only [hu0, SymState.toState_getReg, psS63.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    hu0x11
    (by simp only [hu0, SymState.toState_getReg, psS63.res, RegFile.get, E.eval, h15])
  have hwb1 := wbuf_put_step p (wirePos i + 64) (wireNb i) (nodeLo1 (narrNodeOf p i)) hput
    (fun b hb => by unfold WbufBit; rw [hm0]; exact hwb b hb)
    (fun j hj => by
      rw [nodeLo1_getLsbD _ (by omega), Nat.add_assoc,
        sigBit_wire p (by omega) (by rw [wireW_of_ne hR (by omega)]; omega)])
  have hst2 := symRun_reloc psS70 psI70 (CodeAt.sub codeAt_ps 70 3 (by decide)) u1 hpc1 trivial
  set v := psS70.res.st.toState u1 (psS70.res.pc.eval u1 + (pcP 70 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x18] u1 v := SymState.regsPreserved psP70 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM70 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide), ?_,
    hfr1.step hsp (c := [.x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS70.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS70.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18, hr1 .x11 (by decide), hu0x11, bv_ofNat_add,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hw1]
    congr 1; omega
  · intro b hb; unfold WbufBit; rw [hm2]; have := hwb1 b hb; unfold WbufBit at this; rw [this, hw1]

theorem ps_walk_r (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (u : MachineState)
    (hpc : u.pc = pcP 73) (h15 : u.getReg .x15 = nodeLo1 (narrNodeOf p 13))
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos 13))
    (hwb : ∀ b < 23552, WbufBit u b = (if b < wirePos 13 + 64 then sigBit p b else false)) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 25 25 v ∧ v.pc = pcP 78 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos (13 + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29] u v ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos (13 + 1) then sigBit p b else false)) ∧ PsFrame s0 v := by
  have hw13 : wirePos 13 = 2762 := rfl
  have hw14 : wirePos (13 + 1) = wirePos 13 + 64 + 33 := rfl
  have hst0 := symRun_reloc psS73 psI73 (CodeAt.sub codeAt_ps 73 3 (by decide)) u hpc trivial
  set u0 := psS73.res.st.toState u (psS73.res.pc.eval u + (pcP 73 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11, .x12] u u0 := SymState.regsPreserved psP73 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM73 u _
  have hu0pc : u0.pc = pcP 76 := by simp only [hu0, SymState.toState_pc, psS73.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hput, hr1, hfr1⟩ := ps_call_putbits s0 hsp 76 0xe81ff0ef#32 0x1ffe80#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos 13 + 64) 33 (nodeLo1 (narrNodeOf p 13)) (by omega) (by norm_num) (by norm_num)
    (by simp only [hu0, SymState.toState_getReg, psS73.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu0, SymState.toState_getReg, psS73.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu0, SymState.toState_getReg, psS73.res, RegFile.get, E.eval, h15])
  have hwb1 := wbuf_put_step p (wirePos 13 + 64) 33 (nodeLo1 (narrNodeOf p 13)) hput
    (fun b hb => by unfold WbufBit; rw [hm0]; exact hwb b hb)
    (fun j hj => by
      rw [nodeLo1_getLsbD _ (by omega), Nat.add_assoc,
        sigBit_wire p (by norm_num) (by unfold wireW; rw [if_pos rfl]; omega)])
  have hst2 := symRun_reloc psS77 psI77 (CodeAt.sub codeAt_ps 77 1 (by decide)) u1 hpc1 trivial
  set v := psS77.res.st.toState u1 (psS77.res.pc.eval u1 + (pcP 77 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x18] u1 v := SymState.regsPreserved psP77 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM77 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide), ?_,
    hfr1.step hsp (c := [.x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS77.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS77.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18, show (97#64 : Word) = BitVec.ofNat 64 97 from rfl,
      bv_ofNat_add, show wirePos 13 + 97 = wirePos (13 + 1) from rfl]
  · intro b hb; unfold WbufBit; rw [hm2]; have := hwb1 b hb; unfold WbufBit at this; rw [this, hw14]

def pwcost (i : Nat) : Nat := if i = 13 then 62 else 67

theorem ps_walk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : ∀ i < 179, NarrAt s0 i (narrNodeOf p i))
    (i : Nat) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcP 55) (hinv : PWalkInv s0 p i u) :
    ∃ v, Steps signImage u (pwcost i) (pwcost i) v ∧ v.pc = (if i + 1 < 179 then pcP 55 else pcP 80) ∧
      PWalkInv s0 p (i + 1) v := by
  obtain ⟨u1, hs1, hpc1, h15, h9, h18, h19, hwb, hfr1⟩ := ps_walk_pre s0 hsp p hnarr i hi u hpc hinv
  have hmid : ∃ u2 k, Steps signImage u1 k k u2 ∧ k + 37 = pwcost i ∧ u2.pc = pcP 78 ∧
      u2.getReg .x9 = BitVec.ofNat 64 i ∧ u2.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      u2.getReg .x19 = BitVec.ofNat 64 179 ∧
      (∀ b < 23552, WbufBit u2 b = (if b < wirePos (i + 1) then sigBit p b else false)) ∧ PsFrame s0 u2 := by
    by_cases hR : i = 13
    · subst hR
      rw [if_pos rfl] at hpc1
      obtain ⟨u2, hs2, hpc2, h18', hr2, hwb2, hfr2⟩ := ps_walk_r s0 hsp p u1 hpc1 h15 h18 hwb hfr1
      exact ⟨u2, 25, hs2, by simp [pwcost], hpc2, by rw [hr2 .x9 (by decide), h9], h18',
        by rw [hr2 .x19 (by decide), h19], hwb2, hfr2⟩
    · rw [if_neg hR] at hpc1
      obtain ⟨u2, hs2, hpc2, h18', hr2, hwb2, hfr2⟩ := ps_walk_lo s0 hsp p i hi hR u1 hpc1 h9 h15 h18 hwb hfr1
      exact ⟨u2, 30, hs2, by simp [pwcost, hR], hpc2, by rw [hr2 .x9 (by decide), h9], h18',
        by rw [hr2 .x19 (by decide), h19], hwb2, hfr2⟩
  obtain ⟨u2, k, hs2, hk, hpc2, h9', h18', h19', hwb2, hfr2⟩ := hmid
  have hst3 := symRun_reloc psS78 psI78 (CodeAt.sub codeAt_ps 78 2 (by decide)) u2 hpc2 trivial
  set v := psS78.res.st.toState u2 (psS78.res.pc.eval u2 + (pcP 78 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x9] u2 v := SymState.regsPreserved psP78 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM78 u2 _
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) (by rw [← hk]; show 35 + k + 2 = k + 37; omega)
    (by rw [← hk]; show 35 + k + 2 = k + 37; omega), ?_, ?_, ?_, ?_,
    ?_, hfr2.step hsp (c := [.x9]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, psS78.res, E.eval, CmpOp.eval, BinOp.eval, h9', h19']
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 179
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, psS78.res, RegFile.get, E.eval, BinOp.eval, h9']
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [hr3 .x18 (by decide), h18']
  · rw [hr3 .x19 (by decide), h19']
  · intro b hb; unfold WbufBit; rw [hm3]; exact hwb2 b hb

def pwsum : Nat → Nat → Nat
  | _, 0 => 0
  | k, m + 1 => pwcost k + pwsum (k + 1) m

theorem ps_walk_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : ∀ i < 179, NarrAt s0 i (narrNodeOf p i)) :
    ∀ m i, i + m = 179 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 55 → PWalkInv s0 p i u →
      ∃ v, Steps signImage u (pwsum i m) (pwsum i m) v ∧ v.pc = pcP 80 ∧ PWalkInv s0 p 179 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_walk_iter s0 hsp p hnarr i (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = 179 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa [pwsum] using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, hs1.trans hs2, hpc2, hinv2⟩

set_option maxRecDepth 100000 in
theorem pwsum_walk : pwsum 0 179 = 11988 := by decide +kernel

/-! ### The top node's slot: wire node `179` (Merkle slot `40`, `42` raw bits `(x >> 16) mod 2^42`) by `gcpk2`

`pack_sig` word `80` is `j gcpk2`; `gcpk2` (sign words `1847..1854`, `AutoLayout.SG_PC_gcpk2`) is
`li a0, 179; call read_sig_node; put_bits(s2, 42, a4 >> 16); lui t0, 0x5; j pack_sig+81`. The pad bit `22,991` stays
zero (`WBUF` was zeroed). -/

def gpLit : List (BitVec 32) := [0x0b300513#32, 0xfc5fe0ef#32, 0x00090513#32, 0x02a00593#32, 0x01075613#32,
  0xff0ff0ef#32, 0x000052b7#32, 0x97dff06f#32]

set_option maxRecDepth 100000 in
theorem gpCode_eq : AutoLayout.SG_CODE_gcpk2 = gpLit := rfl

abbrev GP : Word := AutoLayout.SG_PC_gcpk2
abbrev pcG (k : Nat) : Word := GP + BitVec.ofNat 64 (4 * k)

theorem codeAt_gp : CodeAt signImage GP gpLit := gpCode_eq ▸ AutoLayout.codeAt_SG_gcpk2

theorem pcG_toNat {k : Nat} (hk : k < 1000) : (pcG k).toNat = 0x2cdc + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (GP : Word).toNat = 0x2cdc from rfl]; omega

theorem pcG_even {k : Nat} (hk : k < 1000) : pcG k &&& ~~~1#64 = pcG k :=
  and_not1_of_even (by rw [pcG_toNat hk]; omega)

def gpB0 : List (BitVec 32) := (gpLit.drop 0).take 1
shrincs_block gpS0 := symRun {} gpB0 0x1000#64 5
theorem gpI0 : allPcIndep gpB0 = true := rfl
theorem gpP0 : regFilePreserved [.x10] gpS0.res.st.regs = true := rfl
theorem gpM0 : gpS0.res.st.mem = [] := rfl
def gpB2 : List (BitVec 32) := (gpLit.drop 2).take 3
shrincs_block gpS2 := symRun {} gpB2 0x1000#64 7
theorem gpI2 : allPcIndep gpB2 = true := rfl
theorem gpP2 : regFilePreserved [.x10, .x11, .x12] gpS2.res.st.regs = true := rfl
theorem gpM2 : gpS2.res.st.mem = [] := rfl
def gpB6 : List (BitVec 32) := (gpLit.drop 6).take 2
shrincs_block gpS6 := symRun {} gpB6 0x1000#64 6
theorem gpI6 : allPcIndep gpB6 = true := rfl
theorem gpP6 : regFilePreserved [.x5] gpS6.res.st.regs = true := rfl
theorem gpM6 : gpS6.res.st.mem = [] := rfl

theorem gp_call_rsn (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : gpLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcG idx + signExtend21 off = AutoLayout.SG_PC_read_sig_node) (hidx : idx < 8)
    (u : MachineState) (hpc : u.pc = pcG idx) (hfr : PsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (nd : Node) (hn : NarrAt u i nd) :
    ∃ v, Steps signImage u 8 8 v ∧ v.pc = pcG (idx + 1) ∧ v.getReg .x14 = nodeLo0 nd ∧
      v.getReg .x15 = nodeLo1 nd ∧ v.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved (.x1 :: readSigNodeClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_gp idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨e0, e8, e16⟩ := hn
  obtain ⟨v, hs1, hpc1, h14, h15, h16, hm1, hr1⟩ := readSigNode_narr codeAt_readSigNode_sign v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0]) nd ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcG_even (by omega)], h14, h15, h16,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := readSigNodeClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem gp_call_putbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : gpLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcG idx + signExtend21 off = AutoLayout.SG_PC_put_bits) (hidx : idx < 8)
    (u : MachineState) (hpc : u.pc = pcG idx) (hfr : PsFrame s0 u) (pos n : Nat) (v : Word) (hpos : pos ≤ 23400)
    (hn1 : 1 ≤ n) (hn : n ≤ 64) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n)
    (ha2 : u.getReg .x12 = v) :
    ∃ t, Steps signImage u 21 21 t ∧ t.pc = pcG (idx + 1) ∧
      (∀ b, b < 2 ^ 20 → WbufBit t b =
        (WbufBit u b || (decide (pos ≤ b) && decide (b < pos + n) && v.getLsbD (b - pos)))) ∧
      RegsPreserved (.x1 :: putBitsClob) u t ∧ PsFrame s0 t := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_gp idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨t, hs1, hpc1, hbits, hm1, hr1⟩ := putBits_spec codeAt_putBits_sign v0 hpc0 pos n v (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1]) (by rw [hr0 .x12 (by decide), ha2])
  refine ⟨t, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcG_even (by omega)], ?_,
    RegsPreserved.sigCat hr0 hr1, ?_⟩
  · intro b hb; rw [hbits b hb]; unfold WbufBit; rw [hm0]
  · exact hfr0.step hsp (c := putBitsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
      have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; omega))

/-- Bit `j < 42` of the top slot's wire value is node bit `16 + j`. -/
theorem topStrip_getLsbD (x : Node) {j : Nat} (hj : j < 42) : (topStrip x).getLsbD j = x.getLsbD (16 + j) := by
  have h1 : (topStrip x).toNat.testBit j = ((topStrip x).toNat % 2 ^ 42).testBit j := by
    rw [Nat.testBit_mod_two_pow]; simp [hj]
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, h1, topStrip_lo]
  unfold topRaw
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]; simp [hj, Nat.add_comm]

set_option maxHeartbeats 800000 in
/-- `j gcpk2` (word `80`) and `gcpk2`: writes wire node `179` = `(x >> 16) mod 2^42` at `wirePos 179` and returns to
    word `81` with `t0 = WBUF`. -/
theorem ps_f179 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (x : Node)
    (hx : topStrip x = narrNodeOf p 179) (hxn : NarrAt s0 179 x)
    (u : MachineState) (hpc : u.pc = pcP 80) (hinv : PWalkInv s0 p 179 u) :
    ∃ v, Steps signImage u 36 36 v ∧ v.pc = pcP 81 ∧ v.getReg .x5 = BitVec.ofNat 64 0x5000 ∧
      (∀ b < 23552, WbufBit v b = sigBit p b) ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, h19, hwb, hfr⟩ := hinv
  have hp179 : wirePos 179 = 22949 := wirePos_179
  have hW : wireW 179 = 42 := rfl
  -- w80: `j gcpk2`
  have hst0 := symRun_reloc psS80 psI80 (CodeAt.sub codeAt_ps 80 1 (by decide)) u hpc trivial
  set u0 := psS80.res.st.toState u (psS80.res.pc.eval u + (pcP 80 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [] u u0 := SymState.regsPreserved psP80 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM80 u _
  have hu0pc : u0.pc = pcG 0 := by simp only [hu0, SymState.toState_pc, psS80.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := []) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  -- gp0: `a0 = 179`
  have hst1 := symRun_reloc gpS0 gpI0 (CodeAt.sub codeAt_gp 0 1 (by decide)) u0 hu0pc trivial
  set u1 := gpS0.res.st.toState u0 (gpS0.res.pc.eval u0 + (pcG 0 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved gpP0 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil gpM0 u0 _
  have hu1pc : u1.pc = pcG 1 := by simp only [hu1, SymState.toState_pc, gpS0.res, E.eval]; decide
  have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  -- gp1: `read_sig_node(179)` = the full node `x`
  obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := gp_call_rsn s0 hsp 1 0xfc5fe0ef#32 0x1fefc4#21 rfl rfl
    (by decide) (by norm_num) u1 hu1pc hfr1 179 (by decide)
    (by simp only [hu1, SymState.toState_getReg, gpS0.res, RegFile.get, E.eval] <;> try rfl) x
    (hfr1.narr hsp (by decide) hxn)
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos 179) := by
    rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  -- gp2..4: `a0 = s2`, `a1 = 42`, `a2 = a4 >> 16`
  have hst3 := symRun_reloc gpS2 gpI2 (CodeAt.sub codeAt_gp 2 3 (by decide)) u2 hpc2 trivial
  set u3 := gpS2.res.st.toState u2 (gpS2.res.pc.eval u2 + (pcG 2 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x10, .x11, .x12] u2 u3 := SymState.regsPreserved gpP2 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil gpM2 u2 _
  have hu3pc : u3.pc = pcG 5 := by simp only [hu3, SymState.toState_pc, gpS2.res, E.eval]; decide
  have hfr3 := hfr2.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  -- gp5: `put_bits(wirePos 179, 42, lo0 >> 16)`
  obtain ⟨u4, hs4, hpc4, hput1, hr4, hfr4⟩ := gp_call_putbits s0 hsp 5 0xff0ff0ef#32 0x1ff7f0#21 rfl rfl
    (by decide) (by norm_num) u3 hu3pc hfr3 (wirePos 179) 42 (nodeLo0 x >>> 16) (by rw [hp179]; norm_num)
    (by norm_num) (by norm_num)
    (by simp only [hu3, SymState.toState_getReg, gpS2.res, RegFile.get, E.eval, hu2x18])
    (by simp only [hu3, SymState.toState_getReg, gpS2.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu3, SymState.toState_getReg, gpS2.res, RegFile.get, E.eval, BinOp.eval, h14] <;> rfl)
  have hwb4 := wbuf_put_step p (wirePos 179) 42 (nodeLo0 x >>> 16) hput1
    (fun b hb => by unfold WbufBit; rw [hm3, hm2, hm1, hm0]; exact hwb b hb)
    (fun j hj => by
      rw [BitVec.getLsbD_ushiftRight, nodeLo0_getLsbD _ (by omega), ← topStrip_getLsbD x (by omega), hx,
        sigBit_wire p (i := 179) (j := j) (by decide) (by rw [hW]; omega)])
  -- gp6..7: `t0 = WBUF`, `j pcP 81`
  have hst7 := symRun_reloc gpS6 gpI6 (CodeAt.sub codeAt_gp 6 2 (by decide)) u4 hpc4 trivial
  set v := gpS6.res.st.toState u4 (gpS6.res.pc.eval u4 + (pcG 6 - 0x1000#64)) with hv
  have hr7 : RegsPreserved [.x5] u4 v := SymState.regsPreserved gpP6 u4 _
  have hm7 : ∀ a, v.getMem a = u4.getMem a := SymState.memEq_of_nil gpM6 u4 _
  refine ⟨v, Steps.of_eq (((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hst7) rfl rfl,
    by simp only [hv, SymState.toState_pc, gpS6.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, gpS6.res, RegFile.get, E.eval] <;> rfl, fun b hb => ?_,
    hfr4.step hsp (c := [.x5]) (by decide) (by decide) hr7 (fun a _ => hm7 a)⟩
  unfold WbufBit; rw [hm7]
  have h6 := hwb4 b hb; unfold WbufBit at h6; rw [h6, hp179]
  by_cases h : b < 22949 + 42
  · rw [if_pos h]
  · rw [if_neg h]; exact (sigBit_pad p (by omega)).symm

/-- Raw-bit walk over wire nodes `0..178`, then `gcpk2` (node `179`). -/
theorem ps_q4 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig)
    (hnarr : ∀ i < 179, NarrAt s0 i (narrNodeOf p i)) (x : Node) (hx : topStrip x = narrNodeOf p 179)
    (hxn : NarrAt s0 179 x) (u : MachineState) (hpc : u.pc = pcP 55) (hinv : PWalkInv s0 p 0 u) :
    ∃ v, Steps signImage u 12024 12024 v ∧ v.pc = pcP 81 ∧ v.getReg .x5 = BitVec.ofNat 64 0x5000 ∧
      (∀ b < 23552, WbufBit v b = sigBit p b) ∧ PsFrame s0 v := by
  obtain ⟨w, hs, hpc1, hinv1⟩ := ps_walk_loop s0 hsp p hnarr 179 0 rfl (by norm_num) u hpc hinv
  rw [pwsum_walk] at hs
  obtain ⟨v, hs2, hpc2, hx5, hwb, hfr⟩ := ps_f179 s0 hsp p x hx hxn w hpc1 hinv1
  exact ⟨v, Steps.of_eq (hs.trans hs2) rfl rfl, hpc2, hx5, hwb, hfr⟩

/-! ### Phase 5: `WBUF → SIG` (`3 + 2,874 × 6` steps), epilogue -/

def CpInv (s0 base : MachineState) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x5000 + k) ∧ u.getReg .x6 = BitVec.ofNat 64 (80 + k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (2874 - k) ∧
  (∀ j < k, u.getByte (BitVec.ofNat 64 (80 + j)) = base.getByte (BitVec.ofNat 64 (0x5000 + j))) ∧
  (∀ a : Word, (a.toNat < 80 ∨ 2968 ≤ a.toNat) → u.getMem a = base.getMem a) ∧ PsFrame s0 u

theorem trunc8_zext8 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (lt_trans b.isLt (by norm_num)), Nat.mod_eq_of_lt b.isLt]

theorem sig_byte_ne {i j : Nat} (hi : i < 2874) (hj : j < 2874) (h : i ≠ j) :
    (BitVec.ofNat 64 (80 + i) : Word) ≠ BitVec.ofNat 64 (80 + j) := by
  intro he; have := congrArg BitVec.toNat he
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega

theorem ps_cp_iter (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (k : Nat) (hk : k < 2874)
    (u : MachineState) (hpc : u.pc = pcP 84) (hinv : CpInv s0 base k u) :
    ∃ v, Steps signImage u 6 6 v ∧ v.pc = (if k + 1 = 2874 then pcP 90 else pcP 84) ∧ CpInv s0 base (k + 1) v := by
  obtain ⟨h5, h6, h7, hb, hfar, hfr⟩ := hinv
  have hA : (BitVec.ofNat 64 (0x5000 + k)).toNat = 0x5000 + k := bv_ofNat_toNat_of_lt (by omega)
  have hB : (BitVec.ofNat 64 (80 + k)).toNat = 80 + k := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lbu codeAt_ps 84 0x0002ce03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by rw [h5]; exact accessValid_of_nat _ 1 (by rw [hA]; unfold MEMORY_BYTES; omega) (by omega))
  have hsrc : u.getByte (BitVec.ofNat 64 (0x5000 + k)) = base.getByte (BitVec.ofNat 64 (0x5000 + k)) := by
    unfold MachineState.getByte
    rw [hfar _ (Or.inr (by rw [alignToDword_toNat, hA]; omega))]
  have hse : u1.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (80 + k) := by
    rw [hr1 .x6 (by decide), h6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sb codeAt_ps 85 0x01c30023#32 (rs1 := .x6) (rs2 := .x28) (off := 0#12)
    rfl rfl u1 hpc1 (by rw [hse]; exact accessValid_of_nat _ 1 (by rw [hB]; unfold MEMORY_BYTES; omega) (by omega))
  have hval : (u1.getReg .x28).truncate 8 = base.getByte (BitVec.ofNat 64 (0x5000 + k)) := by
    rw [hx28, trunc8_zext8, h5, hsrc]
  have hst3 := symRun_reloc psS86 psI86 (CodeAt.sub codeAt_ps 86 4 (by decide)) u2 hpc2 trivial
  set v := psS86.res.st.toState u2 (psS86.res.pc.eval u2 + (pcP 86 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved psP86 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM86 u2 _
  have hk1bv : BitVec.ofNat 64 (2874 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2874 - (k + 1)) := by
    rw [show 2874 - k = (2874 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hmem : ∀ a, v.getMem a = (u.setByte (BitVec.ofNat 64 (80 + k)) (base.getByte (BitVec.ofNat 64 (0x5000 + k)))).getMem a := by
    intro a; rw [hm3, hm2, hse, hval, setByte_congr hm1]
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS86.res, E.eval, CmpOp.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : k + 1 = 2874
    · rw [if_pos h0, show 2874 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (2874 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS86.res, RegFile.get, E.eval, BinOp.eval, hr2 .x5 (by simp),
      hr1 .x5 (by decide), h5]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · simp only [hv, SymState.toState_getReg, psS86.res, RegFile.get, E.eval, BinOp.eval, hr2 .x6 (by simp),
      hr1 .x6 (by decide), h6]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · simp only [hv, SymState.toState_getReg, psS86.res, RegFile.get, E.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
  · intro j hj
    rw [getByte_congr hmem]
    by_cases hjk : j = k
    · subst hjk; rw [getByte_setByte_eq]
    · rw [getByte_setByte_ne _ _ _ _ (sig_byte_ne (by omega) (by omega) hjk)]; exact hb j (by omega)
  · intro a ha
    rw [hmem, setByte_frame _ _ _ (lo := 80) (hi := 2968) (by rw [hB]; omega) (by rw [hB]; omega) (by norm_num)
      (by norm_num) a ha]
    exact hfar a ha
  · have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hfr2 := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hse]; exact setByte_frame _ _ _ (lo := 80) (hi := 2968) (by rw [hB]; omega) (by rw [hB]; omega)
        (by norm_num) (by norm_num) a (by have := ha (80, 2968) (by simp [psRegions]); simpa using this))
    exact hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)

theorem ps_cp_loop (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) :
    ∀ m k, k + m = 2874 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 84 → CpInv s0 base k u →
      ∃ v, Steps signImage u (6 * m) (6 * m) v ∧ v.pc = pcP 90 ∧ CpInv s0 base 2874 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_cp_iter s0 base hsp k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 2874 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem spP_add16 (s0 : MachineState) : spP s0 + 16#64 = s0.getReg .x2 := by
  unfold spP; rw [BitVec.add_assoc, show (0xfffffffffffffff0#64 : Word) + 16#64 = 0#64 by decide, BitVec.add_zero]

/-- Registers `pack_sig` clobbers (as seen by its caller; `ra`, `sp` are restored). -/
def packSigClob : List Reg :=
  [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x28, .x29]

theorem ps_q5 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (u : MachineState)
    (hpc : u.pc = pcP 81) (hx5 : u.getReg .x5 = BitVec.ofNat 64 0x5000)
    (hwb : ∀ b < 23552, WbufBit u b = sigBit p b) (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 17250 17250 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 S_BYTES = encodeSig p ∧ RegsPreserved packSigClob s0 t ∧
      MemEqOutside (psMem (s0.getReg .x2)) s0 t := by
  have h16 := spP_toNat hsp
  have hspl := hsp.2.1
  have hspa := hsp.1
  have hsph := hsp.2.2
  have hst0 := symRun_reloc psS81 psI81 (CodeAt.sub codeAt_ps 81 3 (by decide)) u hpc trivial
  set u0 := psS81.res.st.toState u (psS81.res.pc.eval u + (pcP 81 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6, .x7] u u0 := SymState.regsPreserved psP81 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM81 u _
  have hu0pc : u0.pc = pcP 84 := by simp only [hu0, SymState.toState_pc, psS81.res, E.eval]; decide
  have hinv0 : CpInv s0 u 0 u0 := by
    refine ⟨?_, ?_, ?_, fun j hj => by omega, fun a _ => hm0 a,
      hfr.step hsp (c := [.x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · rw [hr0 .x5 (by decide), hx5]
    · simp only [hu0, SymState.toState_getReg, psS81.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS81.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, hb1, _, hfr1⟩⟩ := ps_cp_loop s0 u hsp 2874 0 rfl (by norm_num) u0 hu0pc hinv0
  have hobl : psS90.res.obligs u1 := by
    simp only [Result.obligs, psS90.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [hfr1.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst2 := symRun_reloc psS90 psI90 (CodeAt.sub codeAt_ps 90 2 (by decide)) u1 hpc1 hobl
  set w := psS90.res.st.toState u1 (psS90.res.pc.eval u1 + (pcP 90 - 0x1000#64)) with hw
  have hwpc : w.pc = pcP 92 := by simp only [hw, SymState.toState_pc, psS90.res, E.eval]; decide
  have hr2 : RegsPreserved [.x1, .x2] u1 w := SymState.regsPreserved psP90 u1 _
  have hm2 : ∀ a, w.getMem a = u1.getMem a := SymState.memEq_of_nil psM90 u1 _
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, psS90.res, RegFile.get, E.eval]; rw [hfr1.sp, hfr1.ra]
  have hw2 : w.getReg .x2 = s0.getReg .x2 := by
    simp only [hw, SymState.toState_getReg, psS90.res, RegFile.get, E.eval, BinOp.eval]; rw [hfr1.sp, spP_add16]
  have hret := Steps.of_ret codeAt_ps 92 rfl w hwpc
  refine ⟨_, Steps.of_eq ((((hst0.trans hs1).trans hst2)).trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' : i < 22992 := by unfold S_BYTES at hi; omega
    rw [readBuffer_getLsbD _ 80 S_BYTES i hi, getLsbD_encodeSig p i hi]
    unfold MachineState.getByte; rw [MachineState.getMem_setPC, hm2]
    have := hb1 (i / 8) (by omega); unfold MachineState.getByte at this; rw [this]
    have hbit := wbuf_getByte_bit u (k := i / 8) (r := i % 8) (by omega) (Nat.mod_lt _ (by norm_num))
    unfold MachineState.getByte at hbit
    rw [hbit, show 8 * (i / 8) + i % 8 = i by omega, hwb i (by omega)]
  · intro r hr
    rw [MachineState.getReg_setPC]
    by_cases e1 : r = .x1
    · subst e1; exact hw1
    · by_cases e2 : r = .x2
      · subst e2; exact hw2
      · rw [hr2 r (by simp [e1, e2])]
        apply hfr1.regs r
        show r ∉ Reg.x1 :: Reg.x2 :: packSigClob
        simp only [List.mem_cons, not_or]; exact ⟨e1, e2, hr⟩
  · intro a ha; rw [MachineState.getMem_setPC, hm2]; exact hfr1.mem a ha

/-! ### `pack_sig` ↔ `encodeSig` -/

/-- `node_split`'s cost on the node `x` in `NARR[179]` (its two low dwords). -/
def psN (x : Node) : Nat := nsCost (nodeLo0 x).toNat (nodeLo1 x).toNat

/-- Exact steps / cycles of `pack_sig` with the node `x` in `NARR[179]`, and their maxima over all nodes. -/
def psSteps (x : Node) : Nat := 93631 + psN x
def psCycles (x : Node) : Nat := 115048 + psN x
def PS_STEPS : Nat := 94302
def PS_CYCLES : Nat := 115719

theorem nsCost_le (lo0 lo1 : Nat) : nsCost lo0 lo1 ≤ 671 := by
  unfold nsCost; have := dmOnes_le (nsQ lo0 lo1 / 58099) 64; omega

theorem psSteps_le (x : Node) : psSteps x ≤ PS_STEPS := by
  unfold psSteps PS_STEPS psN; have := nsCost_le (nodeLo0 x).toNat (nodeLo1 x).toNat; omega

theorem psCycles_le (x : Node) : psCycles x ≤ PS_CYCLES := by
  unfold psCycles PS_CYCLES psN; have := nsCost_le (nodeLo0 x).toNat (nodeLo1 x).toNat; omega

/-- **`pack_sig` spec, wire view** (sign image, called with `ra` and an `SpOK` stack): with the wire nodes `0..178`
    of an encodable (wire-view) `p` in `NARR`, `NARR[179]` holding a full top node `x` (`InMerkle x`) with
    `topStrip x = narrNodeOf p 179`, its full counters at `CTRS[1..4]` and `HT_PARAMS[l] + 64 = htMaxCtr l`,
    `pack_sig` returns to `ra` with `readBuffer t 80 2874 = encodeSig p`, in exactly `psSteps x` steps /
    `psCycles x` cycles (`≤ 94,302 / 115,719`). Only `psMem sp` (`SIG` dwords `[80, 2968)`, `NSBUF`,
    `[LIMBS, WBUF_END)`, the `32` bytes below `sp`) and `packSigClob` change. -/
theorem packSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig) (hp : Encodable p)
    (hnarr : ∀ i < 179, NarrAt s i (narrNodeOf p i)) (x : Node) (hxm : InMerkle x)
    (hx : topStrip x = narrNodeOf p 179) (hxn : NarrAt s 179 x)
    (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : CtrRadixAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s (psSteps x) (psCycles x) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 S_BYTES = encodeSig p ∧ RegsPreserved packSigClob s t ∧
      MemEqOutside (psMem (s.getReg .x2)) s t := by
  obtain ⟨t0, hs0, hpc0, hz0, hfr0⟩ := ps_q0 s (by rw [hpc]; decide) hsp
  obtain ⟨t1, hs1, hpc1, hls1, hwz1, hfr1⟩ := ps_q1 s hsp p hp hnarr x hxm hx hxn t0 hpc0 hz0 hfr0
  obtain ⟨t2, hs2, hpc2, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr2⟩ := ps_q2 s hsp p hp hctrs ht t1 hpc1 hls1 hwz1 hfr1
  obtain ⟨t3, hs3, hpc3, h9, h18, h19, hwb3, hfr3⟩ := ps_q3 s hsp p hp t2 hpc2 ls hlen hok hla hval hwz hfr2
  obtain ⟨t4, hs4, hpc4, hx5, hwb4, hfr4⟩ := ps_q4 s hsp p hnarr x hx hxn t3 hpc3 ⟨h9, h18, h19, hwb3, hfr3⟩
  obtain ⟨t, hs5, hpc5, hbuf, hregs, hmem⟩ := ps_q5 s hsp p t4 hpc4 hx5 hwb4 hfr4
  exact ⟨t, Steps.of_eq ((((hs0.trans hs1).trans hs2).trans hs3).trans hs4 |>.trans hs5)
    (by unfold psSteps psN; omega) (by unfold psCycles psN; omega), hpc5, hbuf, hregs, hmem⟩

/-! ### The signer's full view in `NARR`, the stripped view on the wire -/

/-- `narrNodeOf` of the top-slot strip: only wire node `179` (Merkle slot `40`) changes. -/
theorem narrNodeOf_topStripSig (P : ParsedSig) (i : Nat) :
    narrNodeOf (topStripSig P) i = if i = 179 then topStrip (narrNodeOf P 179) else narrNodeOf P i := by
  by_cases h179 : i = 179
  · subst h179
    have hm : GC_SLOT < MERKLE_SLOTS := by decide
    rw [if_pos rfl, narrNodeOf_merkle (topStripSig P) (i := 179) (by decide) (by decide) (by decide) hm,
      narrNodeOf_merkle P (i := 179) (by decide) (by decide) (by decide) hm, topStripSig_merkle_gc]
  · rw [if_neg h179]
    unfold narrNodeOf
    split_ifs with h1 h2 h3 h4 <;> try rfl
    exact topStripSig_merkle_ne P (by simp only [GC_SLOT]; omega)

/-- **`pack_sig` spec (top node).** With the signer's full view `P` in `NARR` (`EncodableFull`: a full Merkle node at
    slot `40`), `pack_sig` writes `encodeSig (topStripSig P)`: slot `40` goes out as `raw + 2^42 · sq`. -/
theorem packSig_spec_top (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (P : ParsedSig)
    (hP : EncodableFull P) (hnarr : NarrSigAt s P)
    (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (P.ctrsHt l))
    (ht : CtrRadixAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s (psSteps (narrNodeOf P 179)) (psCycles (narrNodeOf P 179)) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ readBuffer t 80 S_BYTES = encodeSig (topStripSig P) ∧
      RegsPreserved packSigClob s t ∧ MemEqOutside (psMem (s.getReg .x2)) s t := by
  refine packSig_spec s hpc (topStripSig P) (encodable_topStripSig hP) (fun i hi => ?_) (narrNodeOf P 179)
    (hP.2.2.2 ⟨GC_SLOT, by decide⟩) (by rw [narrNodeOf_topStripSig, if_pos rfl])
    (hnarr 179 (by unfold N_NARR; omega)) hctrs ht hsp
  rw [narrNodeOf_topStripSig, if_neg (by omega)]; exact hnarr i (by unfold N_NARR; omega)

end ShrincsGolfCandidate.Bgs4.Machine.SigPack
