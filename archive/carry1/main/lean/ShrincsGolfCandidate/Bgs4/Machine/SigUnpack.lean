import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# `S = 2,874 B` `unpack_sig` ↔ `decodeSig` (`SigUnpack.lean`, Carry1)

Derived from the accepted 2,881 B leader's `SigUnpack.lean` (the organizer's repository, Apache License 2.0); Carry1
layout (`carry1/asm/LAYOUT.md`). `unpackSig_spec`: verify's `unpack_sig` (`126` insns at `VR_PC_unpack_sig`; word `2`
jumps over the leader's dead pad check) copies `SMALL` into the `38` limbs (`37` `SIG` words, limb `37` =
`get_bits(1184, 5)`), peels the `4` full counters (`divmod_limbs` by `htMaxCtr l`, loaded by `ctr_radix` from
`HT_PARAMS[l] + 64`, stored at `CTRS[1 + l]`), `3` chunks of `150⁴` + `1` digit (`150`), `33` chunks of `69⁵` and the
top node's quotient digit `sq` (radix `64`) (`179` hi digits into `HIDIG`, `sq` at `HIDIG[178]`), rejects a nonzero
final quotient, and walks the wire nodes `0..178` into `NARR` (`get_bits` from bit `1189`). Word `120` jumps to the
appended `vf179n` (verify words `1331..1344`), which writes `NARR[179] = raw << 16` (the `42` raw bits of the top
node's slot) and rejects a set pad bit `22991`. It returns `a0 = 1` iff `decodeSig sig = none`; otherwise `a0 = 0`,
`NarrSigAt t (topFillSig p (wireTop (wireOf p)))`, `HIDIG[178] = (wireOf p).sq` and the full counters of `p`.
Exact cost on the accept path: `27,953` steps / `38,591` cycles.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigUnpack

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

def usLit : List (BitVec 32) := [0xff010113#32, 0x00113023#32, 0x0140006f#32, 0xa1650513#32, 0x00200593#32,
  0xf75ff0ef#32, 0x1c061863#32, 0x05000293#32, 0x00005337#32, 0x80030313#32, 0x02500393#32, 0x0002ee03#32,
  0x01c32023#32, 0x00428293#32, 0x00430313#32, 0xfff38393#32, 0xfe0396e3#32, 0x4a000513#32, 0x00500593#32,
  0xf3dff0ef#32, 0x00005337#32, 0x89430313#32, 0x00c32023#32, 0x00000493#32, 0x33c000ef#32, 0x00000013#32,
  0xf5dff0ef#32, 0x00349293#32, 0x00001337#32, 0x006282b3#32, 0x34a2bc23#32, 0x00148493#32, 0x00400293#32,
  0xfc54cee3#32, 0x000054b7#32, 0x90048493#32, 0x00300913#32, 0x1e2cc537#32, 0x31050513#32, 0xf29ff0ef#32,
  0x09600293#32, 0x00400393#32, 0x02557333#32, 0x00648023#32, 0x02555533#32, 0x00148493#32, 0xfff38393#32,
  0xfe0396e3#32, 0xfff90913#32, 0xfc0918e3#32, 0x09600513#32, 0xef9ff0ef#32, 0x00a48023#32, 0x00148493#32,
  0x02100913#32, 0x5d394537#32, 0x97550513#32, 0xee1ff0ef#32, 0x04500293#32, 0x00500393#32, 0x02557333#32,
  0x00648023#32, 0x02555533#32, 0x00148493#32, 0xfff38393#32, 0xfe0396e3#32, 0xfff90913#32, 0xfc0918e3#32,
  0x04000513#32, 0xeb1ff0ef#32, 0x00a48023#32, 0x00148493#32, 0x000052b7#32, 0x80028293#32, 0x02600313#32,
  0x00000393#32, 0x0002ee03#32, 0x01c3e3b3#32, 0x00428293#32, 0xfff30313#32, 0xfe0318e3#32, 0x0a039263#32,
  0x00000493#32, 0x4a500913#32, 0x000059b7#32, 0x90098993#32, 0x0b300a13#32, 0x00090513#32, 0x04000593#32,
  0xe25ff0ef#32, 0x00060713#32, 0x00d00293#32, 0x04548463#32, 0x08b4b293#32, 0x00d4b313#32, 0x03928a93#32,
  0x406a8ab3#32, 0x04090513#32, 0x000a8593#32, 0xdfdff0ef#32, 0x0009c283#32, 0x00198993#32, 0x01529333#32,
  0x006667b3#32, 0x04000393#32, 0x415383b3#32, 0x0072d833#32, 0x01590933#32, 0x04090913#32, 0x01c0006f#32,
  0x04090513#32, 0x02100593#32, 0xdc9ff0ef#32, 0x00060793#32, 0x00000813#32, 0x06190913#32, 0x00048513#32,
  0xb2dff0ef#32, 0x00148493#32, 0xf944c0e3#32, 0x2b00006f#32, 0x0080006f#32, 0x00100513#32, 0x00013083#32,
  0x01010113#32, 0x00008067#32]

def usB0 : List (BitVec 32) := (usLit.drop 0).take 3
shrincs_block usS0 := symRun {} usB0 0x1000#64 7
theorem usI0 : allPcIndep usB0 = true := rfl
theorem usP0 : regFilePreserved [.x2] usS0.res.st.regs = true := rfl
def usB7 : List (BitVec 32) := (usLit.drop 7).take 4
shrincs_block usS7 := symRun {} usB7 0x1000#64 8
theorem usI7 : allPcIndep usB7 = true := rfl
theorem usP7 : regFilePreserved [.x5, .x6, .x7] usS7.res.st.regs = true := rfl
theorem usM7 : usS7.res.st.mem = [] := rfl
def usB13 : List (BitVec 32) := (usLit.drop 13).take 4
shrincs_block usS13 := symRun {} usB13 0x1000#64 8
theorem usI13 : allPcIndep usB13 = true := rfl
theorem usP13 : regFilePreserved [.x5, .x6, .x7] usS13.res.st.regs = true := rfl
theorem usM13 : usS13.res.st.mem = [] := rfl
def usB17 : List (BitVec 32) := (usLit.drop 17).take 2
shrincs_block usS17 := symRun {} usB17 0x1000#64 6
theorem usI17 : allPcIndep usB17 = true := rfl
theorem usP17 : regFilePreserved [.x10, .x11] usS17.res.st.regs = true := rfl
theorem usM17 : usS17.res.st.mem = [] := rfl
def usB20 : List (BitVec 32) := (usLit.drop 20).take 2
shrincs_block usS20 := symRun {} usB20 0x1000#64 6
theorem usI20 : allPcIndep usB20 = true := rfl
theorem usP20 : regFilePreserved [.x6] usS20.res.st.regs = true := rfl
theorem usM20 : usS20.res.st.mem = [] := rfl
def usB23 : List (BitVec 32) := (usLit.drop 23).take 1
shrincs_block usS23 := symRun {} usB23 0x1000#64 5
theorem usI23 : allPcIndep usB23 = true := rfl
theorem usP23 : regFilePreserved [.x9] usS23.res.st.regs = true := rfl
theorem usM23 : usS23.res.st.mem = [] := rfl
def usB25 : List (BitVec 32) := (usLit.drop 25).take 1
shrincs_block usS25 := symRun {} usB25 0x1000#64 5
theorem usI25 : allPcIndep usB25 = true := rfl
theorem usP25 : regFilePreserved [] usS25.res.st.regs = true := rfl
theorem usM25 : usS25.res.st.mem = [] := rfl
def usB27 : List (BitVec 32) := (usLit.drop 27).take 7
shrincs_block usS27 := symRun {} usB27 0x1000#64 11
theorem usI27 : allPcIndep usB27 = true := rfl
theorem usP27 : regFilePreserved [.x5, .x6, .x9] usS27.res.st.regs = true := rfl
def usB34 : List (BitVec 32) := (usLit.drop 34).take 3
shrincs_block usS34 := symRun {} usB34 0x1000#64 7
theorem usI34 : allPcIndep usB34 = true := rfl
theorem usP34 : regFilePreserved [.x9, .x18] usS34.res.st.regs = true := rfl
theorem usM34 : usS34.res.st.mem = [] := rfl
def usB37 : List (BitVec 32) := (usLit.drop 37).take 2
shrincs_block usS37 := symRun {} usB37 0x1000#64 6
theorem usI37 : allPcIndep usB37 = true := rfl
theorem usP37 : regFilePreserved [.x10] usS37.res.st.regs = true := rfl
theorem usM37 : usS37.res.st.mem = [] := rfl
def usB40 : List (BitVec 32) := (usLit.drop 40).take 2
shrincs_block usS40 := symRun {} usB40 0x1000#64 6
theorem usI40 : allPcIndep usB40 = true := rfl
theorem usP40 : regFilePreserved [.x5, .x7] usS40.res.st.regs = true := rfl
theorem usM40 : usS40.res.st.mem = [] := rfl
def usB42 : List (BitVec 32) := (usLit.drop 42).take 1
shrincs_block usS42 := symRun {} usB42 0x1000#64 5
theorem usI42 : allPcIndep usB42 = true := rfl
theorem usP42 : regFilePreserved [.x6] usS42.res.st.regs = true := rfl
theorem usM42 : usS42.res.st.mem = [] := rfl
def usB44 : List (BitVec 32) := (usLit.drop 44).take 4
shrincs_block usS44 := symRun {} usB44 0x1000#64 8
theorem usI44 : allPcIndep usB44 = true := rfl
theorem usP44 : regFilePreserved [.x7, .x9, .x10] usS44.res.st.regs = true := rfl
theorem usM44 : usS44.res.st.mem = [] := rfl
def usB48 : List (BitVec 32) := (usLit.drop 48).take 2
shrincs_block usS48 := symRun {} usB48 0x1000#64 6
theorem usI48 : allPcIndep usB48 = true := rfl
theorem usP48 : regFilePreserved [.x18] usS48.res.st.regs = true := rfl
theorem usM48 : usS48.res.st.mem = [] := rfl
def usB50 : List (BitVec 32) := (usLit.drop 50).take 1
shrincs_block usS50 := symRun {} usB50 0x1000#64 5
theorem usI50 : allPcIndep usB50 = true := rfl
theorem usP50 : regFilePreserved [.x10] usS50.res.st.regs = true := rfl
theorem usM50 : usS50.res.st.mem = [] := rfl
def usB53 : List (BitVec 32) := (usLit.drop 53).take 2
shrincs_block usS53 := symRun {} usB53 0x1000#64 6
theorem usI53 : allPcIndep usB53 = true := rfl
theorem usP53 : regFilePreserved [.x9, .x18] usS53.res.st.regs = true := rfl
theorem usM53 : usS53.res.st.mem = [] := rfl
def usB55 : List (BitVec 32) := (usLit.drop 55).take 2
shrincs_block usS55 := symRun {} usB55 0x1000#64 6
theorem usI55 : allPcIndep usB55 = true := rfl
theorem usP55 : regFilePreserved [.x10] usS55.res.st.regs = true := rfl
theorem usM55 : usS55.res.st.mem = [] := rfl
def usB58 : List (BitVec 32) := (usLit.drop 58).take 2
shrincs_block usS58 := symRun {} usB58 0x1000#64 6
theorem usI58 : allPcIndep usB58 = true := rfl
theorem usP58 : regFilePreserved [.x5, .x7] usS58.res.st.regs = true := rfl
theorem usM58 : usS58.res.st.mem = [] := rfl
def usB60 : List (BitVec 32) := (usLit.drop 60).take 1
shrincs_block usS60 := symRun {} usB60 0x1000#64 5
theorem usI60 : allPcIndep usB60 = true := rfl
theorem usP60 : regFilePreserved [.x6] usS60.res.st.regs = true := rfl
theorem usM60 : usS60.res.st.mem = [] := rfl
def usB62 : List (BitVec 32) := (usLit.drop 62).take 4
shrincs_block usS62 := symRun {} usB62 0x1000#64 8
theorem usI62 : allPcIndep usB62 = true := rfl
theorem usP62 : regFilePreserved [.x7, .x9, .x10] usS62.res.st.regs = true := rfl
theorem usM62 : usS62.res.st.mem = [] := rfl
def usB66 : List (BitVec 32) := (usLit.drop 66).take 2
shrincs_block usS66 := symRun {} usB66 0x1000#64 6
theorem usI66 : allPcIndep usB66 = true := rfl
theorem usP66 : regFilePreserved [.x18] usS66.res.st.regs = true := rfl
theorem usM66 : usS66.res.st.mem = [] := rfl
def usB68 : List (BitVec 32) := (usLit.drop 68).take 1
shrincs_block usS68 := symRun {} usB68 0x1000#64 5
theorem usI68 : allPcIndep usB68 = true := rfl
theorem usP68 : regFilePreserved [.x10] usS68.res.st.regs = true := rfl
theorem usM68 : usS68.res.st.mem = [] := rfl
def usB71 : List (BitVec 32) := (usLit.drop 71).take 1
shrincs_block usS71 := symRun {} usB71 0x1000#64 5
theorem usI71 : allPcIndep usB71 = true := rfl
theorem usP71 : regFilePreserved [.x9] usS71.res.st.regs = true := rfl
theorem usM71 : usS71.res.st.mem = [] := rfl
def usB72 : List (BitVec 32) := (usLit.drop 72).take 4
shrincs_block usS72 := symRun {} usB72 0x1000#64 8
theorem usI72 : allPcIndep usB72 = true := rfl
theorem usP72 : regFilePreserved [.x5, .x6, .x7] usS72.res.st.regs = true := rfl
theorem usM72 : usS72.res.st.mem = [] := rfl
def usB77 : List (BitVec 32) := (usLit.drop 77).take 4
shrincs_block usS77 := symRun {} usB77 0x1000#64 8
theorem usI77 : allPcIndep usB77 = true := rfl
theorem usP77 : regFilePreserved [.x5, .x6, .x7] usS77.res.st.regs = true := rfl
theorem usM77 : usS77.res.st.mem = [] := rfl
def usB81 : List (BitVec 32) := (usLit.drop 81).take 1
shrincs_block usS81 := symRun {} usB81 0x1000#64 5
theorem usI81 : allPcIndep usB81 = true := rfl
theorem usP81 : regFilePreserved [] usS81.res.st.regs = true := rfl
theorem usM81 : usS81.res.st.mem = [] := rfl
def usB82 : List (BitVec 32) := (usLit.drop 82).take 5
shrincs_block usS82 := symRun {} usB82 0x1000#64 9
theorem usI82 : allPcIndep usB82 = true := rfl
theorem usP82 : regFilePreserved [.x9, .x18, .x19, .x20] usS82.res.st.regs = true := rfl
theorem usM82 : usS82.res.st.mem = [] := rfl
def usB87 : List (BitVec 32) := (usLit.drop 87).take 2
shrincs_block usS87 := symRun {} usB87 0x1000#64 6
theorem usI87 : allPcIndep usB87 = true := rfl
theorem usP87 : regFilePreserved [.x10, .x11] usS87.res.st.regs = true := rfl
theorem usM87 : usS87.res.st.mem = [] := rfl
def usB90 : List (BitVec 32) := (usLit.drop 90).take 3
shrincs_block usS90 := symRun {} usB90 0x1000#64 7
theorem usI90 : allPcIndep usB90 = true := rfl
theorem usP90 : regFilePreserved [.x5, .x14] usS90.res.st.regs = true := rfl
theorem usM90 : usS90.res.st.mem = [] := rfl
def usB93 : List (BitVec 32) := (usLit.drop 93).take 6
shrincs_block usS93 := symRun {} usB93 0x1000#64 10
theorem usI93 : allPcIndep usB93 = true := rfl
theorem usP93 : regFilePreserved [.x5, .x6, .x10, .x11, .x21] usS93.res.st.regs = true := rfl
theorem usM93 : usS93.res.st.mem = [] := rfl
def usB101 : List (BitVec 32) := (usLit.drop 101).take 9
shrincs_block usS101 := symRun {} usB101 0x1000#64 13
theorem usI101 : allPcIndep usB101 = true := rfl
theorem usP101 : regFilePreserved [.x6, .x7, .x15, .x16, .x18, .x19] usS101.res.st.regs = true := rfl
theorem usM101 : usS101.res.st.mem = [] := rfl
def usB110 : List (BitVec 32) := (usLit.drop 110).take 2
shrincs_block usS110 := symRun {} usB110 0x1000#64 6
theorem usI110 : allPcIndep usB110 = true := rfl
theorem usP110 : regFilePreserved [.x10, .x11] usS110.res.st.regs = true := rfl
theorem usM110 : usS110.res.st.mem = [] := rfl
def usB113 : List (BitVec 32) := (usLit.drop 113).take 3
shrincs_block usS113 := symRun {} usB113 0x1000#64 7
theorem usI113 : allPcIndep usB113 = true := rfl
theorem usP113 : regFilePreserved [.x15, .x16, .x18] usS113.res.st.regs = true := rfl
theorem usM113 : usS113.res.st.mem = [] := rfl
def usB116 : List (BitVec 32) := (usLit.drop 116).take 1
shrincs_block usS116 := symRun {} usB116 0x1000#64 5
theorem usI116 : allPcIndep usB116 = true := rfl
theorem usP116 : regFilePreserved [.x10] usS116.res.st.regs = true := rfl
theorem usM116 : usS116.res.st.mem = [] := rfl
def usB118 : List (BitVec 32) := (usLit.drop 118).take 2
shrincs_block usS118 := symRun {} usB118 0x1000#64 6
theorem usI118 : allPcIndep usB118 = true := rfl
theorem usP118 : regFilePreserved [.x9] usS118.res.st.regs = true := rfl
theorem usM118 : usS118.res.st.mem = [] := rfl
def usB120 : List (BitVec 32) := (usLit.drop 120).take 1
shrincs_block usS120 := symRun {} usB120 0x1000#64 5
theorem usI120 : allPcIndep usB120 = true := rfl
theorem usP120 : regFilePreserved [] usS120.res.st.regs = true := rfl
theorem usM120 : usS120.res.st.mem = [] := rfl
def usB122 : List (BitVec 32) := (usLit.drop 122).take 3
shrincs_block usS122 := symRun {} usB122 0x1000#64 7
theorem usI122 : allPcIndep usB122 = true := rfl
theorem usP122 : regFilePreserved [.x1, .x2, .x10] usS122.res.st.regs = true := rfl
theorem usM122 : usS122.res.st.mem = [] := rfl
def usB123 : List (BitVec 32) := (usLit.drop 123).take 2
shrincs_block usS123 := symRun {} usB123 0x1000#64 6
theorem usI123 : allPcIndep usB123 = true := rfl
theorem usP123 : regFilePreserved [.x1, .x2] usS123.res.st.regs = true := rfl
theorem usM123 : usS123.res.st.mem = [] := rfl
set_option maxRecDepth 100000 in
theorem usCode_eq : unpackSigCode = usLit.take 126 := rfl

abbrev US : Word := AutoLayout.VR_PC_unpack_sig
abbrev pcU (k : Nat) : Word := US + BitVec.ofNat 64 (4 * k)

set_option maxRecDepth 100000 in
/-- `usLit` = `unpack_sig` (`126` words). -/
theorem codeAt_us : CodeAt verifyImage US usLit := CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-! ### Stack and frame invariant -/

/-- `unpack_sig`'s stack slot (`sp - 16`, holds `ra`). -/
def spU (s0 : MachineState) : Word := s0.getReg .x2 + 0xfffffffffffffff0#64

theorem spU_toNat {s0 : MachineState} (h : SpOK (s0.getReg .x2)) :
    (spU s0).toNat = (s0.getReg .x2).toNat - 16 := by
  obtain ⟨_, hlo, _⟩ := h
  unfold spU
  have hc : (0xfffffffffffffff0#64 : Word).toNat = 18446744073709551600 := rfl
  rw [BitVec.toNat_add, hc]; have := (s0.getReg .x2).isLt; omega

/-- Registers `unpack_sig` may change inside its body (`ra`, `sp` are restored on return). -/
def usClob : List Reg :=
  [.x1, .x2, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29]

/-- Scratch written by `unpack_sig`: `CTRS[1..4]`, `NARR` (`180 × 32` B), `LIMBS` + `HIDIG`. -/
def usRegions : List (Nat × Nat) := [(0x1358, 0x1378), (0x3000, 0x4680), (0x4800, 0x49b8)]

/-- All memory `unpack_sig` may write: `usRegions` and its stack slot. -/
def usMem (sp : Word) : List (Nat × Nat) := usRegions ++ [(sp.toNat - 16, sp.toNat)]

/-- Frame invariant of the `unpack_sig` body relative to the entry state `s0`. -/
structure UsFrame (s0 u : MachineState) : Prop where
  sp : u.getReg .x2 = spU s0
  ra : u.getMem (spU s0) = s0.getReg .x1
  regs : RegsPreserved usClob s0 u
  mem : MemEqOutside (usMem (s0.getReg .x2)) s0 u

theorem outside_usRegions {a : Word} (h : 0x49b8 ≤ a.toNat ∨ a.toNat < 0x1358) :
    ∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr; simp only [usRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega

theorem outside_usMem {sp : Word} (hsp : SpOK sp) {a : Word} (h : 0x49b8 ≤ a.toNat ∧ a.toNat + 16 < sp.toNat ∨
    a.toNat < 0x1358) : ∀ rng ∈ usMem sp, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr; simp only [usMem, usRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  have := hsp.2.1
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

theorem UsFrame.step {s0 u v : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : UsFrame s0 u) {c : List Reg}
    (hc : ∀ r ∈ c, r ∈ usClob) (hx2 : Reg.x2 ∉ c) (hr : RegsPreserved c u v)
    (hm : ∀ a : Word, (∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → v.getMem a = u.getMem a) :
    UsFrame s0 v where
  sp := (hr .x2 hx2).trans h.sp
  ra := by
    have h16 := spU_toNat hsp
    have := hsp.2.1
    rw [hm _ (outside_usRegions (Or.inl (by omega))), h.ra]
  regs := h.regs.trans hr (fun _ h => h) hc
  mem := fun a ha => (hm a (fun rng hrng => ha rng (List.mem_append_left _ hrng))).trans (h.mem a ha)

theorem UsFrame.sigBits {s0 u : MachineState} {sig : Bytes S_BYTES} (hsp : SpOK (s0.getReg .x2))
    (h : UsFrame s0 u) (hs : SigBitsAt s0 sig) : SigBitsAt u sig :=
  SigBitsAt.of_getMem hs (fun a h1 h2 => h.mem a (outside_usMem hsp (Or.inr (by omega))))

theorem UsFrame.ctrRadix {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : UsFrame s0 u)
    (ht : CtrRadixAt s0) : CtrRadixAt u :=
  CtrRadixAt.of_getMem ht (fun a h1 h2 => h.mem a (by
    intro rng hr; simp only [usMem, usRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    have := hsp.2.1
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega))

/-! ### Phase 0: prologue (`3` steps; word `2` jumps over the dead pad check to word `7`) -/

theorem us_p0 (s : MachineState) (hpc : s.pc = pcU 0) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = pcU 7 ∧ UsFrame s t := by
  have h16 := spU_toNat hsp
  have hspl := hsp.2.1
  have hsph := hsp.2.2
  have hspa := hsp.1
  have hobl : usS0.res.obligs s := by
    simp only [Result.obligs, usS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    unfold spU at h16
    exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst0 := symRun_reloc usS0 usI0 (CodeAt.sub codeAt_us 0 3 (by decide)) s hpc hobl
  set u0 := usS0.res.st.toState s (usS0.res.pc.eval s + (pcU 0 - 0x1000#64)) with hu0
  have hu0r : RegsPreserved [.x2] s u0 := SymState.regsPreserved usP0 s _
  have hu0x2 : u0.getReg .x2 = spU s := by
    simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu0m : ∀ a, u0.getMem a = if a = spU s then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu0, SymState.toState_getMem, usS0.res, memEval, Addr.eval, E.eval] <;> try rfl
  refine ⟨u0, Steps.of_eq hst0 rfl rfl, ?_, ⟨hu0x2, ?_, hu0r.mono (by decide), ?_⟩⟩
  · simp only [hu0, SymState.toState_pc, usS0.res, E.eval]; decide
  · rw [hu0m, if_pos rfl]
  · intro a ha
    rw [hu0m, if_neg]
    intro he; rw [he] at ha
    have := ha ((s.getReg .x2).toNat - 16, (s.getReg .x2).toNat) (by simp [usMem])
    rw [h16] at this; omega

/-! ### Call helpers (`call` + callee + return to `pcU (idx + 1)`) -/

theorem pcU_toNat {k : Nat} (hk : k < 1000) : (pcU k).toNat = 0x203c + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (US : Word).toNat = 0x203c from rfl]; omega

theorem pcU_even {k : Nat} (hk : k < 1000) : pcU k &&& ~~~1#64 = pcU k :=
  and_not1_of_even (by rw [pcU_toNat hk]; omega)

theorem us_call_getbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : usLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_get_bits) (hidx : idx < 161)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (pos n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (hpn : pos + n ≤ 22992) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ v, Steps verifyImage u 16 16 v ∧ v.pc = pcU (idx + 1) ∧ v.getReg .x12 = BitVec.ofNat 64 (sigWin sig pos n) ∧
      RegsPreserved (.x1 :: getBitsClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hx12, hr1, hm1⟩ := getBits_spec codeAt_getBits_verify v0 hpc0 pos n (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1])
  rw [getBits_sigWin (hfr0.sigBits hsp hsig) hn (by unfold S_BYTES; omega)] at hx12
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], hx12,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := getBitsClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem us_call_divmod (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_divmod_limbs) (hidx : idx < 161)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (D : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) :
    ∃ v, Steps verifyImage u 349 577 v ∧ v.pc = pcU (idx + 1) ∧ LimbsAt v (FracCodec.divModLimbs32 D ls).1 ∧
      v.getReg .x10 = BitVec.ofNat 64 (FracCodec.divModLimbs32 D ls).2 ∧
      RegsPreserved (.x1 :: divModLimbsClob) u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hl1, ha1, hr1, hm1⟩ := divModLimbs_spec codeAt_divModLimbs_verify v0 hpc0 D hD0 hD ls hlen
    hok (fun i hi => by rw [getWord32_congr hm0]; exact hl i hi) (by rw [hr0 .x10 (by decide), ha0])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], hl1, ha1,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  exact hfr0.step hsp (c := divModLimbsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
    have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))

theorem us_call_wsn (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_write_sig_node) (hidx : idx < 161)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (nd : Node) (h14 : u.getReg .x14 = nodeLo0 nd)
    (h15 : u.getReg .x15 = nodeLo1 nd) (h16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ v, Steps verifyImage u 8 8 v ∧ v.pc = pcU (idx + 1) ∧ NarrAt v i nd ∧
      (∀ j nd', j < N_NARR → j ≠ i → NarrAt u j nd' → NarrAt v j nd') ∧
      RegsPreserved (.x1 :: writeSigNodeClob) u v ∧
      (∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hn1, hoth, hm1, hr1⟩ := writeSigNode_narr codeAt_writeSigNode_verify v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0]) nd (by rw [hr0 .x14 (by decide), h14])
    (by rw [hr0 .x15 (by decide), h15]) (by rw [hr0 .x16 (by decide), h16])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], hn1, ?_,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  · intro j nd' hj hne ⟨e0, e8, e16⟩
    exact hoth j nd' hj hne ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  · unfold N_NARR at hi
    exact hfr0.step hsp (c := writeSigNodeClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
      have := ha (0x3000, 0x4680) (by simp [usRegions]); dsimp only at this; omega))

/-- `jal ctr_radix` at word `24` (`a0 = htMaxCtr l` for `s1 = l`). -/
theorem us_call_ctr (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : CtrRadixAt s0) (u : MachineState)
    (hpc : u.pc = pcU 24) (hfr : UsFrame s0 u) {l : Nat} (hl : l < 4) (h9 : u.getReg .x9 = BitVec.ofNat 64 l) :
    ∃ v, Steps verifyImage u 6 6 v ∧ v.pc = pcU 25 ∧ v.getReg .x10 = BitVec.ofNat 64 (htMaxCtr l) ∧
      RegsPreserved [.x1, .x5, .x10] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us 24 0x33c000ef#32 0x33c#21 rfl rfl _
    (show pcU 24 + signExtend21 0x33c#21 = AutoLayout.VR_PC_ctr_radix by decide) u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, ha0, hr1, hm1⟩ := ctrRadix_spec codeAt_cr_verify v0 hpc0 hl
    (by rw [hr0 .x9 (by decide), h9]) (hfr0.ctrRadix hsp ht)
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], ha0,
    (RegsPreserved.sigCat hr0 hr1).mono (by decide), fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := [.x5, .x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

/-! ### Phase 1: `SMALL` → `LIMBS` (`248` steps) -/


/-- Loop invariant of `us_lcp` (`pcU 11`) after `k` limbs. -/
def LcpInv (s0 : MachineState) (sig : Bytes S_BYTES) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (37 - k) ∧
  (∀ i < k, (u.getWord32 (limbA i)).toNat = (sig.toNat / 2 ^ (32 * i)) % 2 ^ 32) ∧ UsFrame s0 u

theorem limbA_frame' {i : Nat} (hi : i < 38) (a : Word)
    (ha : ∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) (s : MachineState) (v : BitVec 32) :
    (s.setWord32 (limbA i) v).getMem a = s.getMem a :=
  setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x49b8) (by rw [limbA_toNat (by omega)]; omega)
    (by rw [limbA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a
    (by have := ha (0x4800, 0x49b8) (by simp [usRegions]); simpa using this)

theorem us_lcp_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (k : Nat) (hk : k < 37) (u : MachineState) (hpc : u.pc = pcU 11)
    (hinv : LcpInv s0 sig k u) :
    ∃ v, Steps verifyImage u 6 6 v ∧ v.pc = (if k + 1 = 37 then pcU 17 else pcU 11) ∧
      LcpInv s0 sig (k + 1) v := by
  obtain ⟨h5, h6, h7, hw, hfr⟩ := hinv
  have hsigu := hfr.sigBits hsp hsig
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 11 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by
      rw [h5]; exact accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  have hu1_6 : u1.getReg .x6 = limbA k := by rw [hr1 .x6 (by decide), h6]; rfl
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_us 12 0x01c32023#32 (rs1 := .x6) (rs2 := .x28) rfl rfl u1 hpc1
    (by rw [hu1_6]; exact limbA_valid (by omega))
  have hst3 := symRun_reloc usS13 usI13 (CodeAt.sub codeAt_us 13 4 (by decide)) u2 hpc2 trivial
  set v := usS13.res.st.toState u2 (usS13.res.pc.eval u2 + (pcU 13 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved usP13 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM13 u2 _
  have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) := by rw [hr2 .x5 (by simp), hr1 .x5 (by decide), h5]
  have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 (0x4800 + 4 * k) := by rw [hr2 .x6 (by simp), hu1_6]; rfl
  have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (37 - k) := by rw [hr2 .x7 (by simp), hr1 .x7 (by decide), h7]
  have hk1bv : BitVec.ofNat 64 (37 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (37 - (k + 1)) := by
    rw [show 37 - k = (37 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS13.res, E.eval, CmpOp.eval, BinOp.eval, hu2_7, hk1bv]
    by_cases h0 : k + 1 = 37
    · rw [if_pos h0, show 37 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (37 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hu2_5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 80 + 4 * k + 4 = 80 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hu2_6]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
      show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hu2_7, hk1bv]
  · intro i hi
    rw [getWord32_congr hm3, getWord32_congr hm2, hu1_6]
    by_cases hik : i = k
    · subst hik
      rw [getWord32_setWord32_eq, hx28, trunc32_zext32, h5]
      exact sig_word32 hsigu (by omega)
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega))
        (limbA_ne (by omega) (by omega) hik), getWord32_congr hm1]
      exact hw i (by omega)
  · have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hfr2 := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hu1_6]; exact limbA_frame' (by omega) a ha _ _)
    exact hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)

theorem us_lcp_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) :
    ∀ m k, k + m = 37 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 11 → LcpInv s0 sig k u →
      ∃ v, Steps verifyImage u (6 * m) (6 * m) v ∧ v.pc = pcU 17 ∧ LcpInv s0 sig 37 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_lcp_iter s0 hsp sig hsig k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 37 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem trunc32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) : ((BitVec.ofNat 64 n).truncate 32).toNat = n := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hn]

theorem us_p1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (u : MachineState) (hpc : u.pc = pcU 7) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 248 248 v ∧ v.pc = pcU 24 ∧ v.getReg .x9 = 0#64 ∧
      LimbsAt v (limbsOfNat 38 (sig.toNat % 2 ^ 1189)) ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS7 usI7 (CodeAt.sub codeAt_us 7 4 (by decide)) u hpc trivial
  set u0 := usS7.res.st.toState u (usS7.res.pc.eval u + (pcU 7 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved usP7 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM7 u _
  have hinv0 : LcpInv s0 sig 0 u0 := by
    refine ⟨?_, ?_, ?_, fun i hi => by omega, hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0
      (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS7.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS7.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS7.res, RegFile.get, E.eval] <;> try rfl
  have hu0pc : u0.pc = pcU 11 := by simp only [hu0, SymState.toState_pc, usS7.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, h5, h6, h7, hw, hfr1⟩ := us_lcp_loop s0 hsp sig hsig 37 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc usS17 usI17 (CodeAt.sub codeAt_us 17 2 (by decide)) u1 hpc1 trivial
  set u2 := usS17.res.st.toState u1 (usS17.res.pc.eval u1 + (pcU 17 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11] u1 u2 := SymState.regsPreserved usP17 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM17 u1 _
  have hu2pc : u2.pc = pcU 19 := by simp only [hu2, SymState.toState_pc, usS17.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, hx12, hr3, hm3, hfr3⟩ := us_call_getbits s0 hsp sig hsig 19 0xf3dff0ef#32 0x1fff3c#21
    rfl rfl (by decide) (by norm_num) u2 hu2pc hfr2 1184 5 (by norm_num) (by norm_num) (by norm_num)
    (by simp only [hu2, SymState.toState_getReg, usS17.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, usS17.res, RegFile.get, E.eval] <;> try rfl)
  have hst4 := symRun_reloc usS20 usI20 (CodeAt.sub codeAt_us 20 2 (by decide)) u3 hpc3 trivial
  set u4 := usS20.res.st.toState u3 (usS20.res.pc.eval u3 + (pcU 20 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x6] u3 u4 := SymState.regsPreserved usP20 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM20 u3 _
  have hu4pc : u4.pc = pcU 22 := by simp only [hu4, SymState.toState_pc, usS20.res, E.eval]; decide
  have hu4x6 : u4.getReg .x6 = limbA 37 := by
    simp only [hu4, SymState.toState_getReg, usS20.res, RegFile.get, E.eval] <;> try rfl
  have hu4x12 : u4.getReg .x12 = BitVec.ofNat 64 (sigWin sig 1184 5) := by rw [hr4 .x12 (by decide), hx12]
  obtain ⟨u5, hs5, hpc5, hm5, hr5⟩ := step_sw codeAt_us 22 0x00c32023#32 (rs1 := .x6) (rs2 := .x12) rfl rfl u4 hu4pc
    (by rw [hu4x6]; exact limbA_valid (by omega))
  have hst6 := symRun_reloc usS23 usI23 (CodeAt.sub codeAt_us 23 1 (by decide)) u5 hpc5 trivial
  set v := usS23.res.st.toState u5 (usS23.res.pc.eval u5 + (pcU 23 - 0x1000#64)) with hv
  have hr6 : RegsPreserved [.x9] u5 v := SymState.regsPreserved usP23 u5 _
  have hm6 : ∀ a, v.getMem a = u5.getMem a := SymState.memEq_of_nil usM23 u5 _
  refine ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hst6) rfl rfl,
    ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS23.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS23.res, RegFile.get, E.eval] <;> try rfl
  · intro i hi
    unfold N_LIMBS at hi
    rw [getWord32_congr hm6, getWord32_congr hm5, hu4x6, limbsOfNat_getD _ _ _ hi]
    by_cases hik : i = 37
    · subst hik
      rw [getWord32_setWord32_eq, hu4x12, trunc32_ofNat_toNat (lt_trans (sigWin_lt _ _ _) (by norm_num)),
        smallLimb_37]
      rfl
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega))
        (limbA_ne (by omega) (by omega) hik), getWord32_congr hm4, getWord32_congr hm3, getWord32_congr hm2,
        hw i (by omega), smallLimb_lo _ (by omega)]
  · have hfr4 := hfr3.step hsp (c := [.x6]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    have hfr5 := hfr4.step hsp (c := []) (by decide) (by decide) hr5 (fun a ha => by
      rw [hm5, hu4x6]; exact limbA_frame' (by omega) a ha _ _)
    exact hfr5.step hsp (c := [.x9]) (by decide) (by decide) hr6 (fun a _ => hm6 a)

/-! ### Phase 2: the four counters (`4 × 363` steps) -/

def CtrInv (s0 : MachineState) (V l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = V / ctrProd l) ∧
  (∀ k < l, u.getMem (ctrW k) = BitVec.ofNat 64 ((V / ctrProd k) % htWireRadix k)) ∧
  UsFrame s0 u

theorem LimbsAt.of_getMem {u v : MachineState} {ls : List Nat} (h : LimbsAt u ls)
    (hm : ∀ a : Word, 0x4800 ≤ a.toNat → a.toNat < 0x4900 → v.getMem a = u.getMem a) : LimbsAt v ls := by
  intro i hi
  unfold N_LIMBS at hi
  have : v.getWord32 (limbA i) = u.getWord32 (limbA i) := by
    unfold MachineState.getWord32
    rw [hm _ (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)
      (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
  rw [this]; exact h i (by unfold N_LIMBS; omega)

theorem us_ctr_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : CtrRadixAt s0) (V l : Nat)
    (hl : l < 4) (u : MachineState) (hpc : u.pc = pcU 24) (hinv : CtrInv s0 V l u) :
    ∃ v, Steps verifyImage u 363 591 v ∧ v.pc = (if l + 1 < 4 then pcU 24 else pcU 34) ∧
      CtrInv s0 V (l + 1) v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hctr, hfr⟩ := hinv
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  -- word 24: `jal ctr_radix` (`a0 = htMaxCtr l = htWireRadix l`); word 25: `nop`
  obtain ⟨ua, hsa, hpca, ha0a, hra, hma, hfra⟩ := us_call_ctr s0 hsp ht u hpc hfr hl h9
  have hst0 := symRun_reloc usS25 usI25 (CodeAt.sub codeAt_us 25 1 (by decide)) ua hpca trivial
  set u0 := usS25.res.st.toState ua (usS25.res.pc.eval ua + (pcU 25 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcU 26 := by simp only [hu0, SymState.toState_pc, usS25.res, E.eval]; decide
  have hr0' : RegsPreserved [] ua u0 := SymState.regsPreserved usP25 ua _
  have hm0' : ∀ a, u0.getMem a = ua.getMem a := SymState.memEq_of_nil usM25 ua _
  have hr0 : RegsPreserved [.x1, .x5, .x10] u u0 := hra.trans hr0' (fun _ h => h) (by simp)
  have hm0 : ∀ a, u0.getMem a = u.getMem a := fun a => (hm0' a).trans (hma a)
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (htWireRadix l) := by
    rw [hr0' .x10 (by simp), ha0a, htWireRadix_eq]
  have hfr0 := hfra.step hsp (c := []) (by decide) (by decide) hr0' (fun a _ => hm0' a)
  have hRle : htWireRadix l ≤ 2 ^ 32 := by rw [htWireRadix_eq]; exact le_trans (htMaxCtr_le_24 l) (by norm_num)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 26 0xf5dff0ef#32 0x1fff5c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (htWireRadix l) (htWireRadix_pos l)
    hRle ls hlen hok (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi)
    hu0a0
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hC : (BitVec.ofNat 64 l <<< 3) + 4952#64 = ctrW l := by
    rw [bv_ofNat_shl, show (4952#64 : Word) = BitVec.ofNat 64 4952 from rfl, bv_ofNat_add]; unfold ctrW
    rw [show l * 2 ^ 3 + 4952 = 0x1358 + 8 * l by omega]
  have hobl2 : usS27.res.obligs u1 := by
    simp only [Result.obligs, usS27.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1x9, h3]
    rw [hC]; exact accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega)
      (by rw [ctrW_toNat hl]; omega)
  have hst2 := symRun_reloc usS27 usI27 (CodeAt.sub codeAt_us 27 7 (by decide)) u1 hpc1 hobl2
  set v := usS27.res.st.toState u1 (usS27.res.pc.eval u1 + (pcU 27 - 0x1000#64)) with hv
  have hvr : RegsPreserved [.x5, .x6, .x9] u1 v := SymState.regsPreserved usP27 u1 _
  have hm2' : ∀ a, v.getMem a = if a = ctrW l then u1.getReg .x10 else u1.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, usS27.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1x9, h3]
    rw [hC]
  have hvm' : ∀ a : Word, (a.toNat < 0x1358 ∨ 0x1378 ≤ a.toNat) → v.getMem a = u1.getMem a := by
    intro a ha; rw [hm2', if_neg]; intro he; rw [he, ctrW_toNat hl] at ha; omega
  have hD0 := htWireRadix_pos l
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  refine ⟨v, Steps.of_eq (((hsa.trans hst0).trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS27.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
      bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : l + 1 < 4
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS27.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 hRle hok).1,
      LimbsAt.of_getMem hla1 (fun a h1 h2 => hvm' a (Or.inr (by omega))), ?_⟩
    rw [hq, hval, Nat.div_div_eq_div_mul]; rfl
  · intro k hk
    by_cases hkl : k = l
    · subst hkl; rw [hm2', if_pos rfl, ha1, hrm, hval]
    · rw [hm2', if_neg (fun he => hkl (by
        have := congrArg BitVec.toNat he; rw [ctrW_toNat (by omega), ctrW_toNat hl] at this; omega)),
        hm1 _ (Or.inl (by rw [ctrW_toNat (by omega)]; omega)), hm0]
      exact hctr k (by omega)
  · exact hfr1.step hsp (c := [.x5, .x6, .x9]) (by decide) (by decide) hvr (fun a ha => hvm' a (by
      have := ha (0x1358, 0x1378) (by simp [usRegions]); dsimp only at this; omega))

theorem us_ctr_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : CtrRadixAt s0) (V : Nat) :
    ∀ m l, l + m = 4 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 24 → CtrInv s0 V l u →
      ∃ v, Steps verifyImage u (363 * m) (591 * m) v ∧ v.pc = pcU 34 ∧ CtrInv s0 V 4 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro l hlm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_ctr_iter s0 hsp ht V l (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : l + 1 = 4 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (l + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

/-! ### Phase 3: `3` chunks of `150⁴` + `1` digit (`150`), then `33` chunks of `69⁵` + the digit `sq` (`64`) -/

def hidigA (j : Nat) : Word := BitVec.ofNat 64 (0x4900 + j)

theorem hidigA_toNat {j : Nat} (hj : j < 184) : (hidigA j).toNat = 0x4900 + j := by
  unfold hidigA; rw [bv_ofNat_toNat_of_lt (by omega)]

theorem hidigA_ne {i j : Nat} (hi : i < 184) (hj : j < 184) (h : i ≠ j) : hidigA i ≠ hidigA j := by
  intro he; have := congrArg BitVec.toNat he; rw [hidigA_toNat hi, hidigA_toNat hj] at this; omega

/-- The decoded hi digits `HIDIG[j] = hdig V j`, `j < n`. -/
def HidigAt (u : MachineState) (V n : Nat) : Prop :=
  ∀ j < n, (u.getByte (hidigA j)).toNat = hdig V j

/-- The four counters at `CTRS[1..4]`. -/
def CtrsAt (u : MachineState) (V : Nat) : Prop :=
  ∀ l < 4, u.getMem (ctrW l) = BitVec.ofNat 64 ((V / ctrProd l) % htWireRadix l)

/-- Chunk-loop invariant of a group (base `B`, first digit `j0`, width `w`, `N` chunks, prefix product `P0`) after
    `k` chunks. -/
def ChunkInv (s0 : MachineState) (V B j0 w N P0 k : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 (0x4900 + j0 + w * k) ∧ u.getReg .x18 = BitVec.ofNat 64 (N - k) ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = V / (P0 * B ^ (w * k))) ∧
  HidigAt u V (j0 + w * k) ∧ CtrsAt u V ∧ UsFrame s0 u

/-- Byte store into `HIDIG` (frame: every dword outside `[0x4900, 0x49b8)`). -/
theorem hidig_store_frame {j : Nat} (hj : j < 180) (s : MachineState) (b : BitVec 8) (a : Word)
    (ha : a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) : (s.setByte (hidigA j) b).getMem a = s.getMem a :=
  setByte_frame _ _ _ (lo := 0x4900) (hi := 0x49b8) (by rw [hidigA_toNat (by omega)]; omega)
    (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a ha

/-- Digit-split invariant (`m` of the `w` digits of chunk `c` stored). -/
def SplitInv (s0 : MachineState) (V B j0 w N k c m : Nat) (ls : List Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 B ∧ u.getReg .x7 = BitVec.ofNat 64 (w - m) ∧
  u.getReg .x10 = BitVec.ofNat 64 (c / B ^ m) ∧ u.getReg .x9 = BitVec.ofNat 64 (0x4900 + j0 + w * k + m) ∧
  u.getReg .x18 = BitVec.ofNat 64 (N - k) ∧ LimbsAt u ls ∧ HidigAt u V (j0 + w * k + m) ∧ CtrsAt u V ∧
  UsFrame s0 u

/-- Slot digits: `hdig V (4k + m)` is digit `m` of chunk `k` of `V / CTRP` (base `150`). -/
theorem hdig_chunk0 (V k m : Nat) (hk : k < 3) (hm : m < 4) :
    hdig V (0 + 4 * k + m) = ((V / (CTRP * 150 ^ (4 * k))) % 150 ^ 4 / 150 ^ m) % 150 := by
  rw [chunkDigit _ _ _ _ hm, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, hdig_g0 V (by omega)]
  congr 4; omega

/-- Chain / Merkle digits: `hdig V (13 + 5k + m)` is digit `m` of chunk `k` of `V / (CTRP · 150¹³)` (base `69`). -/
theorem hdig_chunk1 (V k m : Nat) (hk : k < 33) (hm : m < 5) :
    hdig V (13 + 5 * k + m) = ((V / (CTRP * 150 ^ 13 * 69 ^ (5 * k))) % 69 ^ 5 / 69 ^ m) % 69 := by
  rw [chunkDigit _ _ _ _ hm, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * 150 ^ 13), ← pow_add,
    hdig_g1 V (by omega) (by omega)]
  congr 4; omega

theorem chunkD_val0 : (506250000 : Nat) = 150 ^ 4 := by norm_num
theorem chunkD_val1 : (1564031349 : Nat) = 69 ^ 5 := by norm_num

theorem us_split_iter0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c m : Nat) (ls : List Nat)
    (hk : k < 3) (hm : m < 4) (hc : c = (V / (CTRP * 150 ^ (4 * k))) % 150 ^ 4)
    (u : MachineState) (hpc : u.pc = pcU 42) (hinv : SplitInv s0 V 150 0 4 3 k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 4 then pcU 48 else pcU 42) ∧
      SplitInv s0 V 150 0 4 3 k c (m + 1) ls v := by
  obtain ⟨h5, h7, h10, h9, h18, hla, hhd, hct, hfr⟩ := hinv
  have hc4 : c < 150 ^ 4 := by rw [hc]; exact Nat.mod_lt _ (by positivity)
  have hcm : c / 150 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hst0 := symRun_reloc usS42 usI42 (CodeAt.sub codeAt_us 42 1 (by decide)) u hpc trivial
  set u0 := usS42.res.st.toState u (usS42.res.pc.eval u + (pcU 42 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP42 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM42 u _
  have hu0pc : u0.pc = pcU 43 := by simp only [hu0, SymState.toState_pc, usS42.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 150 ^ m) % 150) := by
    simp only [hu0, SymState.toState_getReg, usS42.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ _ hcm (by norm_num) (by norm_num)
  have hu0x9 : u0.getReg .x9 = hidigA (0 + 4 * k + m) := by
    rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 43 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (0 + 4 * k + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS44 usI44 (CodeAt.sub codeAt_us 44 4 (by decide)) u1 hpc1 trivial
  set v := usS44.res.st.toState u1 (usS44.res.pc.eval u1 + (pcU 44 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP44 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM44 u1 _
  have hu1 : ∀ r, r ∉ [Reg.x6] → u1.getReg r = u.getReg r := fun r hr => (hr1 r (by simp)).trans (hr0 r hr)
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  have hk1bv : BitVec.ofNat 64 (4 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (4 - (m + 1)) := by
    rw [show 4 - m = (4 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS44.res, E.eval, CmpOp.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : m + 1 = 4
    · rw [if_pos h0, show 4 - (m + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (4 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr2 .x5 (by decide), hu1 .x5 (by decide), h5]
  · simp only [hv, SymState.toState_getReg, usS44.res, RegFile.get, E.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS44.res, RegFile.get, E.eval, BinOp.eval, hu1 .x10 (by decide), h10,
      hu1 .x5 (by decide), h5]
    rw [rv64_divu_ofNat' _ _ hcm (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS44.res, RegFile.get, E.eval, BinOp.eval, hu1 .x9 (by decide), h9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · rw [hr2 .x18 (by decide), hu1 .x18 (by decide), h18]
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 0 + 4 * k + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat (by omega), hc]
      exact (hdig_chunk0 V k m hk hm).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c : Nat) (ls : List Nat)
    (hk : k < 3) (hc : c = (V / (CTRP * 150 ^ (4 * k))) % 150 ^ 4) :
    ∀ n m, m + n = 4 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 42 → SplitInv s0 V 150 0 4 3 k c m ls u →
      ∃ v, Steps verifyImage u (6 * n) (12 * n) v ∧ v.pc = pcU 48 ∧ SplitInv s0 V 150 0 4 3 k c 4 ls v := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro m hmn _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_split_iter0 s0 hsp V k c m ls hk (by omega) hc u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hk4 : m + 1 = 4 := by omega
      rw [if_pos hk4] at hpc1; rw [hk4] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (m + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_chunk_iter0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k : Nat) (hk : k < 3)
    (u : MachineState) (hpc : u.pc = pcU 37) (hinv : ChunkInv s0 V 150 0 4 3 CTRP k u) :
    ∃ v, Steps verifyImage u 379 631 v ∧ v.pc = (if k + 1 = 3 then pcU 50 else pcU 37) ∧
      ChunkInv s0 V 150 0 4 3 CTRP (k + 1) v := by
  obtain ⟨h9, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS37 usI37 (CodeAt.sub codeAt_us 37 2 (by decide)) u hpc trivial
  set u0 := usS37.res.st.toState u (usS37.res.pc.eval u + (pcU 37 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP37 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM37 u _
  have hu0pc : u0.pc = pcU 39 := by simp only [hu0, SymState.toState_pc, usS37.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 506250000 := by
    simp only [hu0, SymState.toState_getReg, usS37.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 39 0xf29ff0ef#32 0x1fff28#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 506250000 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hst2 := symRun_reloc usS40 usI40 (CodeAt.sub codeAt_us 40 2 (by decide)) u1 hpc1 trivial
  set u2 := usS40.res.st.toState u1 (usS40.res.pc.eval u1 + (pcU 40 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP40 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM40 u1 _
  have hu2pc : u2.pc = pcU 42 := by simp only [hu2, SymState.toState_pc, usS40.res, E.eval]; decide
  have hD0 : 0 < 506250000 := by norm_num
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  set c := (V / (CTRP * 150 ^ (4 * k))) % 150 ^ 4 with hc
  have hsplit : SplitInv s0 V 150 0 4 3 k c 0 (FracCodec.divModLimbs32 506250000 ls).1 u2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_getReg, usS40.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu2, SymState.toState_getReg, usS40.res, RegFile.get, E.eval] <;> try rfl
    · rw [hr2 .x10 (by decide), ha1, hrm, hval, chunkD_val0, pow_zero, Nat.div_one]
    · rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]; simp only [Nat.add_zero]
    · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
    · exact LimbsAt.of_getMem hla1 (fun a _ _ => hm2 a)
    · intro j hj
      rw [getByte_congr hm2]; unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd j (by omega); unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl; rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]; exact hct l hl
    · exact hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, h35, h37, h310, h39, h318, hla3, hhd3, hct3, hfr3⟩ :=
    us_split_loop0 s0 hsp V k c _ hk rfl 4 0 rfl (by norm_num) u2 hu2pc hsplit
  have hst4 := symRun_reloc usS48 usI48 (CodeAt.sub codeAt_us 48 2 (by decide)) u3 hpc3 trivial
  set v := usS48.res.st.toState u3 (usS48.res.pc.eval u3 + (pcU 48 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved usP48 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM48 u3 _
  have hk1bv : BitVec.ofNat 64 (3 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (3 - (k + 1)) := by
    rw [show 3 - k = (3 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [hv, SymState.toState_pc, usS48.res, E.eval, CmpOp.eval, BinOp.eval, h318, hk1bv]
    by_cases h0 : k + 1 = 3
    · rw [if_pos h0, show 3 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (3 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr4 .x9 (by decide), h39, show 0x4900 + 0 + 4 * k + 4 = 0x4900 + 0 + 4 * (k + 1) by omega]
  · simp only [hv, SymState.toState_getReg, usS48.res, RegFile.get, E.eval, BinOp.eval, h318, hk1bv]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 (by norm_num) hok).1, LimbsAt.of_getMem hla3 (fun a _ _ => hm4 a), ?_⟩
    rw [hq, hval, chunkD_val0, Nat.div_div_eq_div_mul, Nat.mul_assoc CTRP (150 ^ (4 * k)) (150 ^ 4), ← pow_add,
      show 4 * k + 4 = 4 * (k + 1) by ring]
  · intro j hj; rw [getByte_congr hm4]; exact hhd3 j (by omega)
  · intro l hl; rw [hm4]; exact hct3 l hl
  · exact hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)

theorem us_chunk_loop0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) :
    ∀ m k, k + m = 3 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 37 → ChunkInv s0 V 150 0 4 3 CTRP k u →
      ∃ v, Steps verifyImage u (379 * m) (631 * m) v ∧ v.pc = pcU 50 ∧ ChunkInv s0 V 150 0 4 3 CTRP 3 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_chunk_iter0 s0 hsp V k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 3 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_split_iter1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c m : Nat) (ls : List Nat)
    (hk : k < 33) (hm : m < 5) (hc : c = (V / ((CTRP * 150 ^ 13) * 69 ^ (5 * k))) % 69 ^ 5)
    (u : MachineState) (hpc : u.pc = pcU 60) (hinv : SplitInv s0 V 69 13 5 33 k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 5 then pcU 66 else pcU 60) ∧
      SplitInv s0 V 69 13 5 33 k c (m + 1) ls v := by
  obtain ⟨h5, h7, h10, h9, h18, hla, hhd, hct, hfr⟩ := hinv
  have hc5 : c < 69 ^ 5 := by rw [hc]; exact Nat.mod_lt _ (by positivity)
  have hcm : c / 69 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hst0 := symRun_reloc usS60 usI60 (CodeAt.sub codeAt_us 60 1 (by decide)) u hpc trivial
  set u0 := usS60.res.st.toState u (usS60.res.pc.eval u + (pcU 60 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP60 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM60 u _
  have hu0pc : u0.pc = pcU 61 := by simp only [hu0, SymState.toState_pc, usS60.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 69 ^ m) % 69) := by
    simp only [hu0, SymState.toState_getReg, usS60.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ _ hcm (by norm_num) (by norm_num)
  have hu0x9 : u0.getReg .x9 = hidigA (13 + 5 * k + m) := by
    rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 61 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (13 + 5 * k + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS62 usI62 (CodeAt.sub codeAt_us 62 4 (by decide)) u1 hpc1 trivial
  set v := usS62.res.st.toState u1 (usS62.res.pc.eval u1 + (pcU 62 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP62 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM62 u1 _
  have hu1 : ∀ r, r ∉ [Reg.x6] → u1.getReg r = u.getReg r := fun r hr => (hr1 r (by simp)).trans (hr0 r hr)
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  have hk1bv : BitVec.ofNat 64 (5 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (5 - (m + 1)) := by
    rw [show 5 - m = (5 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS62.res, E.eval, CmpOp.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : m + 1 = 5
    · rw [if_pos h0, show 5 - (m + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (5 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr2 .x5 (by decide), hu1 .x5 (by decide), h5]
  · simp only [hv, SymState.toState_getReg, usS62.res, RegFile.get, E.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS62.res, RegFile.get, E.eval, BinOp.eval, hu1 .x10 (by decide), h10,
      hu1 .x5 (by decide), h5]
    rw [rv64_divu_ofNat' _ _ hcm (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS62.res, RegFile.get, E.eval, BinOp.eval, hu1 .x9 (by decide), h9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · rw [hr2 .x18 (by decide), hu1 .x18 (by decide), h18]
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 13 + 5 * k + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat (by omega), hc]
      exact (hdig_chunk1 V k m (by omega) hm).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c : Nat) (ls : List Nat)
    (hk : k < 33) (hc : c = (V / ((CTRP * 150 ^ 13) * 69 ^ (5 * k))) % 69 ^ 5) :
    ∀ n m, m + n = 5 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 60 → SplitInv s0 V 69 13 5 33 k c m ls u →
      ∃ v, Steps verifyImage u (6 * n) (12 * n) v ∧ v.pc = pcU 66 ∧ SplitInv s0 V 69 13 5 33 k c 5 ls v := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro m hmn _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_split_iter1 s0 hsp V k c m ls hk (by omega) hc u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hk5 : m + 1 = 5 := by omega
      rw [if_pos hk5] at hpc1; rw [hk5] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (m + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_chunk_iter1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k : Nat) (hk : k < 33)
    (u : MachineState) (hpc : u.pc = pcU 55) (hinv : ChunkInv s0 V 69 13 5 33 (CTRP * 150 ^ 13) k u) :
    ∃ v, Steps verifyImage u 385 643 v ∧ v.pc = (if k + 1 = 33 then pcU 68 else pcU 55) ∧
      ChunkInv s0 V 69 13 5 33 (CTRP * 150 ^ 13) (k + 1) v := by
  obtain ⟨h9, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS55 usI55 (CodeAt.sub codeAt_us 55 2 (by decide)) u hpc trivial
  set u0 := usS55.res.st.toState u (usS55.res.pc.eval u + (pcU 55 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP55 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM55 u _
  have hu0pc : u0.pc = pcU 57 := by simp only [hu0, SymState.toState_pc, usS55.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 1564031349 := by
    simp only [hu0, SymState.toState_getReg, usS55.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 57 0xee1ff0ef#32 0x1ffee0#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 1564031349 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hst2 := symRun_reloc usS58 usI58 (CodeAt.sub codeAt_us 58 2 (by decide)) u1 hpc1 trivial
  set u2 := usS58.res.st.toState u1 (usS58.res.pc.eval u1 + (pcU 58 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP58 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM58 u1 _
  have hu2pc : u2.pc = pcU 60 := by simp only [hu2, SymState.toState_pc, usS58.res, E.eval]; decide
  have hD0 : 0 < 1564031349 := by norm_num
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  set c := (V / ((CTRP * 150 ^ 13) * 69 ^ (5 * k))) % 69 ^ 5 with hc
  have hsplit : SplitInv s0 V 69 13 5 33 k c 0 (FracCodec.divModLimbs32 1564031349 ls).1 u2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_getReg, usS58.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu2, SymState.toState_getReg, usS58.res, RegFile.get, E.eval] <;> try rfl
    · rw [hr2 .x10 (by decide), ha1, hrm, hval, chunkD_val1, pow_zero, Nat.div_one]
    · rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]; simp only [Nat.add_zero]
    · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
    · exact LimbsAt.of_getMem hla1 (fun a _ _ => hm2 a)
    · intro j hj
      rw [getByte_congr hm2]; unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd j (by omega); unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl; rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]; exact hct l hl
    · exact hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, h35, h37, h310, h39, h318, hla3, hhd3, hct3, hfr3⟩ :=
    us_split_loop1 s0 hsp V k c _ hk rfl 5 0 rfl (by norm_num) u2 hu2pc hsplit
  have hst4 := symRun_reloc usS66 usI66 (CodeAt.sub codeAt_us 66 2 (by decide)) u3 hpc3 trivial
  set v := usS66.res.st.toState u3 (usS66.res.pc.eval u3 + (pcU 66 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved usP66 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM66 u3 _
  have hk1bv : BitVec.ofNat 64 (33 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (33 - (k + 1)) := by
    rw [show 33 - k = (33 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [hv, SymState.toState_pc, usS66.res, E.eval, CmpOp.eval, BinOp.eval, h318, hk1bv]
    by_cases h0 : k + 1 = 33
    · rw [if_pos h0, show 33 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (33 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr4 .x9 (by decide), h39, show 0x4900 + 13 + 5 * k + 5 = 0x4900 + 13 + 5 * (k + 1) by omega]
  · simp only [hv, SymState.toState_getReg, usS66.res, RegFile.get, E.eval, BinOp.eval, h318, hk1bv]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 (by norm_num) hok).1, LimbsAt.of_getMem hla3 (fun a _ _ => hm4 a), ?_⟩
    rw [hq, hval, chunkD_val1, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * 150 ^ 13) (69 ^ (5 * k)) (69 ^ 5), ← pow_add,
      show 5 * k + 5 = 5 * (k + 1) by ring]
  · intro j hj; rw [getByte_congr hm4]; exact hhd3 j (by omega)
  · intro l hl; rw [hm4]; exact hct3 l hl
  · exact hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)

theorem us_chunk_loop1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) :
    ∀ m k, k + m = 33 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 55 → ChunkInv s0 V 69 13 5 33 (CTRP * 150 ^ 13) k u →
      ∃ v, Steps verifyImage u (385 * m) (643 * m) v ∧ v.pc = pcU 68 ∧ ChunkInv s0 V 69 13 5 33 (CTRP * 150 ^ 13) 33 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_chunk_iter1 s0 hsp V k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 33 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem hiProd_179 : hiProd 179 = 150 ^ 13 * 69 ^ 165 * 64 := by
  unfold hiProd
  rw [if_neg (show ¬ (179 : Nat) ≤ 13 by decide), if_neg (show ¬ (179 : Nat) ≤ 178 by decide),
    show (179 : Nat) - 178 = 1 from rfl, pow_one]

/-- Phases 3a + 3b: `usB34`, `3` chunks of `150⁴` + leftover digit `12`, then `33` chunks of `69⁵` + leftover digit
    `178`. -/
theorem us_chunks (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 34) (hinv : CtrInv s0 V 4 u) :
    ∃ v, Steps verifyImage u 14550 24276 v ∧ v.pc = pcU 72 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = V / smallRadices.prod) ∧
      HidigAt v V 179 ∧ CtrsAt v V ∧ UsFrame s0 v := by
  obtain ⟨_, ⟨ls2, hlen2, hok2, hla2, hval2⟩, hctr2, hfr2⟩ := hinv
  have hst3 := symRun_reloc usS34 usI34 (CodeAt.sub codeAt_us 34 3 (by decide)) u hpc trivial
  set t3 := usS34.res.st.toState u (usS34.res.pc.eval u + (pcU 34 - 0x1000#64)) with ht3
  have hr3 : RegsPreserved [.x9, .x18] u t3 := SymState.regsPreserved usP34 u _
  have hm3 : ∀ a, t3.getMem a = u.getMem a := SymState.memEq_of_nil usM34 u _
  have hpc3 : t3.pc = pcU 37 := by simp only [ht3, SymState.toState_pc, usS34.res, E.eval]; decide
  have hinv3 : ChunkInv s0 V 150 0 4 3 CTRP 0 t3 := by
    refine ⟨?_, ?_, ⟨ls2, hlen2, hok2, LimbsAt.of_getMem hla2 (fun a _ _ => hm3 a), ?_⟩, fun j hj => by omega,
      fun l hl => by rw [hm3]; exact hctr2 l hl,
      hfr2.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
    · simp only [ht3, SymState.toState_getReg, usS34.res, RegFile.get, E.eval] <;> try rfl
    · simp only [ht3, SymState.toState_getReg, usS34.res, RegFile.get, E.eval] <;> try rfl
    · rw [hval2]; simp [CTRP]
  obtain ⟨t4, hs4, hpc4, ⟨h49, _, ⟨ls4, hlen4, hok4, hla4, hval4⟩, hhd4, hct4, hfr4⟩⟩ :=
    us_chunk_loop0 s0 hsp V 3 0 rfl (by norm_num) t3 hpc3 hinv3
  -- leftover digit 12 (`divmod 150` -> `HIDIG[12]`)
  have hst4a := symRun_reloc usS50 usI50 (CodeAt.sub codeAt_us 50 1 (by decide)) t4 hpc4 trivial
  set t4a := usS50.res.st.toState t4 (usS50.res.pc.eval t4 + (pcU 50 - 0x1000#64)) with ht4a
  have hr4a : RegsPreserved [.x10] t4 t4a := SymState.regsPreserved usP50 t4 _
  have hm4a : ∀ a, t4a.getMem a = t4.getMem a := SymState.memEq_of_nil usM50 t4 _
  have hpc4a : t4a.pc = pcU 51 := by simp only [ht4a, SymState.toState_pc, usS50.res, E.eval]; decide
  have ht4a10 : t4a.getReg .x10 = BitVec.ofNat 64 150 := by
    simp only [ht4a, SymState.toState_getReg, usS50.res, RegFile.get, E.eval] <;> try rfl
  have hfr4a := hfr4.step hsp (c := [.x10]) (by decide) (by decide) hr4a (fun a _ => hm4a a)
  obtain ⟨t4b, hs4b, hpc4b, hla4b, ha4b, hr4b, hm4b, hfr4b⟩ := us_call_divmod s0 hsp 51 0xef9ff0ef#32 0x1ffef8#21
    rfl rfl (by decide) (by norm_num) t4a hpc4a hfr4a 150 (by norm_num) (by norm_num) ls4 hlen4 hok4
    (fun i hi => by rw [getWord32_congr hm4a]; exact hla4 i hi) ht4a10
  have ht4bx9 : t4b.getReg .x9 = hidigA 12 := by
    rw [hr4b .x9 (by decide), hr4a .x9 (by decide), h49]; unfold hidigA; congr 1
  obtain ⟨t4c, hs4c, hpc4c, hm4c, hr4c⟩ := step_sb codeAt_us 52 0x00a48023#32 (rs1 := .x9) (rs2 := .x10) (off := 0#12)
    rfl rfl t4b hpc4b (by
      rw [ht4bx9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse4b : t4b.getReg .x9 + signExtend12 0#12 = hidigA 12 := by
    rw [ht4bx9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hfr4c := hfr4b.step hsp (c := []) (by decide) (by decide) hr4c (fun a ha => by
    rw [hm4c, hse4b]; exact hidig_store_frame (by omega) _ _ a (by
      have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
  have hst5 := symRun_reloc usS53 usI53 (CodeAt.sub codeAt_us 53 2 (by decide)) t4c hpc4c trivial
  set t5 := usS53.res.st.toState t4c (usS53.res.pc.eval t4c + (pcU 53 - 0x1000#64)) with ht5
  have hr5 : RegsPreserved [.x9, .x18] t4c t5 := SymState.regsPreserved usP53 t4c _
  have hm5 : ∀ a, t5.getMem a = t4c.getMem a := SymState.memEq_of_nil usM53 t4c _
  have hpc5 : t5.pc = pcU 55 := by simp only [ht5, SymState.toState_pc, usS53.res, E.eval]; decide
  obtain ⟨hq4, hrm4⟩ := FracCodec.divModLimbs32_spec (by norm_num : 0 < 150) ls4
  have hinv5 : ChunkInv s0 V 69 13 5 33 (CTRP * 150 ^ 13) 0 t5 := by
    refine ⟨?_, ?_, ⟨_, by rw [FracCodec.length_divModLimbs32, hlen4],
      (FracCodec.divModLimbs32_ok (by norm_num) (by norm_num) hok4).1,
      LimbsAt.of_getMem hla4b (fun a h1 h2 => by
        rw [hm5, hm4c, hse4b, hidig_store_frame (by omega) _ _ a (Or.inl (by omega))]), ?_⟩, ?_, ?_,
      hfr4c.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr5 (fun a _ => hm5 a)⟩
    · simp only [ht5, SymState.toState_getReg, usS53.res, RegFile.get, E.eval, BinOp.eval,
        hr4c .x9 (by decide), ht4bx9, hidigA, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    · simp only [ht5, SymState.toState_getReg, usS53.res, RegFile.get, E.eval] <;> try rfl
    · rw [hq4, hval4, Nat.div_div_eq_div_mul, Nat.mul_assoc]; simp [show 150 ^ 12 * 150 = 150 ^ 13 by ring]
    · intro j hj
      rw [getByte_congr hm5, getByte_congr hm4c, hse4b]
      by_cases hj12 : j = 12
      · subst hj12
        rw [getByte_setByte_eq, ha4b, hrm4, hval4,
          bv_truncate8_ofNat_toNat (lt_trans (Nat.mod_lt _ (by positivity)) (by norm_num)),
          hdig_g0 V (by norm_num)]
      · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hj12)]
        unfold MachineState.getByte
        rw [hm4b _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
        have := hhd4 j (by omega); unfold MachineState.getByte at this; rw [← this, hm4a]
    · intro l hl
      rw [hm5, hm4c, hse4b, hidig_store_frame (by omega) _ _ _ (Or.inl (by rw [ctrW_toNat hl]; omega)),
        hm4b _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm4a]
      exact hct4 l hl
  obtain ⟨t6, hs6, hpc6, ⟨h69, _, ⟨ls6, hlen6, hok6, hla6, hval6⟩, hhd6, hct6, hfr6⟩⟩ :=
    us_chunk_loop1 s0 hsp V 33 0 rfl (by norm_num) t5 hpc5 hinv5
  -- the top node's quotient digit `sq` (`divmod 64` -> `HIDIG[178]`)
  have hst6a := symRun_reloc usS68 usI68 (CodeAt.sub codeAt_us 68 1 (by decide)) t6 hpc6 trivial
  set t6a := usS68.res.st.toState t6 (usS68.res.pc.eval t6 + (pcU 68 - 0x1000#64)) with ht6a
  have hr6a : RegsPreserved [.x10] t6 t6a := SymState.regsPreserved usP68 t6 _
  have hm6a : ∀ a, t6a.getMem a = t6.getMem a := SymState.memEq_of_nil usM68 t6 _
  have hpc6a : t6a.pc = pcU 69 := by simp only [ht6a, SymState.toState_pc, usS68.res, E.eval]; decide
  have ht6a10 : t6a.getReg .x10 = BitVec.ofNat 64 64 := by
    simp only [ht6a, SymState.toState_getReg, usS68.res, RegFile.get, E.eval] <;> try rfl
  have hfr6a := hfr6.step hsp (c := [.x10]) (by decide) (by decide) hr6a (fun a _ => hm6a a)
  obtain ⟨t6b, hs6b, hpc6b, hla6b, ha6b, hr6b, hm6b, hfr6b⟩ := us_call_divmod s0 hsp 69 0xeb1ff0ef#32 0x1ffeb0#21
    rfl rfl (by decide) (by norm_num) t6a hpc6a hfr6a 64 (by norm_num) (by norm_num) ls6 hlen6 hok6
    (fun i hi => by rw [getWord32_congr hm6a]; exact hla6 i hi) ht6a10
  have ht6bx9 : t6b.getReg .x9 = hidigA 178 := by
    rw [hr6b .x9 (by decide), hr6a .x9 (by decide), h69]; unfold hidigA; congr 1
  obtain ⟨t6c, hs6c, hpc6c, hm6c, hr6c⟩ := step_sb codeAt_us 70 0x00a48023#32 (rs1 := .x9) (rs2 := .x10) (off := 0#12)
    rfl rfl t6b hpc6b (by
      rw [ht6bx9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse6b : t6b.getReg .x9 + signExtend12 0#12 = hidigA 178 := by
    rw [ht6bx9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hfr6c := hfr6b.step hsp (c := []) (by decide) (by decide) hr6c (fun a ha => by
    rw [hm6c, hse6b]; exact hidig_store_frame (by omega) _ _ a (by
      have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
  have hst7 := symRun_reloc usS71 usI71 (CodeAt.sub codeAt_us 71 1 (by decide)) t6c hpc6c trivial
  set v := usS71.res.st.toState t6c (usS71.res.pc.eval t6c + (pcU 71 - 0x1000#64)) with hv
  have hr7 : RegsPreserved [.x9] t6c v := SymState.regsPreserved usP71 t6c _
  have hm7 : ∀ a, v.getMem a = t6c.getMem a := SymState.memEq_of_nil usM71 t6c _
  have hpc7 : v.pc = pcU 72 := by simp only [hv, SymState.toState_pc, usS71.res, E.eval]; decide
  obtain ⟨hq6, hrm6⟩ := FracCodec.divModLimbs32_spec (by norm_num : 0 < 64) ls6
  refine ⟨v, Steps.of_eq (hst3.trans hs4 |>.trans hst4a |>.trans hs4b |>.trans hs4c |>.trans hst5 |>.trans
    hs6 |>.trans hst6a |>.trans hs6b |>.trans hs6c |>.trans hst7) rfl rfl, hpc7,
    ⟨_, by rw [FracCodec.length_divModLimbs32, hlen6],
      (FracCodec.divModLimbs32_ok (by norm_num) (by norm_num) hok6).1,
      LimbsAt.of_getMem hla6b (fun a h1 h2 => by
        rw [hm7, hm6c, hse6b, hidig_store_frame (by omega) _ _ a (Or.inl (by omega))]), ?_⟩,
    ?_, ?_, hfr6c.step hsp (c := [.x9]) (by decide) (by decide) hr7 (fun a _ => hm7 a)⟩
  · rw [hq6, hval6, smallRadices_prod, hiProd_179, Nat.div_div_eq_div_mul, show (5 * 33 : Nat) = 165 from rfl]
    congr 1
  · intro j hj
    rw [getByte_congr hm7, getByte_congr hm6c, hse6b]
    by_cases hj178 : j = 178
    · subst hj178
      rw [getByte_setByte_eq, ha6b, hrm6, hval6,
        bv_truncate8_ofNat_toNat (lt_trans (Nat.mod_lt _ (by positivity)) (by norm_num)),
        hdig_g2 V]
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hj178)]
      unfold MachineState.getByte
      rw [hm6b _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd6 j (by omega); unfold MachineState.getByte at this; rw [← this, hm6a]
  · intro l hl
    rw [hm7, hm6c, hse6b, hidig_store_frame (by omega) _ _ _ (Or.inl (by rw [ctrW_toNat hl]; omega)),
      hm6b _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm6a]
    exact hct6 l hl

/-! ### Phase 4: zero final quotient (`195` steps) -/

def ZqInv (s0 base : MachineState) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (38 - k) ∧
  (u.getReg .x7 = 0#64 ↔ ∀ i < k, ls.getD i 0 = 0) ∧ (∀ a, u.getMem a = base.getMem a) ∧ UsFrame s0 u

theorem us_zq_iter (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hla : LimbsAt base ls)
    (k : Nat) (hk : k < 38) (u : MachineState) (hpc : u.pc = pcU 76) (hinv : ZqInv s0 base ls k u) :
    ∃ v, Steps verifyImage u 5 5 v ∧ v.pc = (if k + 1 = 38 then pcU 81 else pcU 76) ∧
      ZqInv s0 base ls (k + 1) v ∧ RegsPreserved [.x5, .x6, .x7, .x28] u v := by
  obtain ⟨h5, h6, h7, hmb, hfr⟩ := hinv
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 76 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by rw [h5]; exact limbA_valid (i := k) (by omega))
  have hst2 := symRun_reloc usS77 usI77 (CodeAt.sub codeAt_us 77 4 (by decide)) u1 hpc1 trivial
  set v := usS77.res.st.toState u1 (usS77.res.pc.eval u1 + (pcU 77 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x6, .x7] u1 v := SymState.regsPreserved usP77 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM77 u1 _
  have hk1bv : BitVec.ofNat 64 (38 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (38 - (k + 1)) := by
    rw [show 38 - k = (38 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hlimb : (u.getWord32 (limbA k)).toNat = ls.getD k 0 := by
    rw [getWord32_congr hmb]; exact hla k (by unfold N_LIMBS; omega)
  refine ⟨v, Steps.of_eq (hs1.trans hst2) rfl rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, RegsPreserved.sigCat hr1 hr2 |>.mono
    (by decide)⟩
  · simp only [hv, SymState.toState_pc, usS77.res, E.eval, CmpOp.eval, BinOp.eval, hr1 .x6 (by decide), h6, hk1bv]
    by_cases h0 : k + 1 = 38
    · rw [if_pos h0, show 38 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (38 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS77.res, RegFile.get, E.eval, BinOp.eval, hr1 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS77.res, RegFile.get, E.eval, BinOp.eval, hr1 .x6 (by decide), h6, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS77.res, RegFile.get, E.eval, BinOp.eval, hr1 .x7 (by decide), hx28]
    rw [BitVec.or_eq_zero_iff, h7, h5]
    have hz : ((u.getWord32 (BitVec.ofNat 64 (0x4800 + 4 * k))).zeroExtend 64 = 0#64) ↔ ls.getD k 0 = 0 := by
      rw [← hlimb]; constructor
      · intro h; have := congrArg BitVec.toNat h
        change (BitVec.setWidth 64 _).toNat = _ at this
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num))] at this
        simpa [limbA] using this
      · intro h; apply BitVec.eq_of_toNat_eq
        change (BitVec.setWidth 64 _).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num))]
        simpa [limbA] using h
    rw [hz]
    constructor
    · rintro ⟨ha, hb⟩ i hi; by_cases hik : i = k
      · subst hik; exact hb
      · exact ha i (by omega)
    · intro h; exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
  · intro a; rw [hm2, hm1, hmb]
  · exact (hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)).step hsp
      (c := [.x5, .x6, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_zq_loop (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hla : LimbsAt base ls) :
    ∀ m k, k + m = 38 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 76 → ZqInv s0 base ls k u →
      ∃ v, Steps verifyImage u (5 * m) (5 * m) v ∧ v.pc = pcU 81 ∧ ZqInv s0 base ls 38 v ∧
        RegsPreserved [.x5, .x6, .x7, .x28] u v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1, hr1⟩ := us_zq_iter s0 base hsp ls hla k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 38 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1, hr1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2, hr2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2, hr1.trans hr2 (fun _ h => h) (fun _ h => h)⟩

theorem us_zq (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (u : MachineState) (hpc : u.pc = pcU 72) (hla : LimbsAt u ls) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 195 195 v ∧ v.pc = (if FracCodec.ofLimbs ls = 0 then pcU 82 else pcU 122) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x5, .x6, .x7, .x28] u v ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS72 usI72 (CodeAt.sub codeAt_us 72 4 (by decide)) u hpc trivial
  set u0 := usS72.res.st.toState u (usS72.res.pc.eval u + (pcU 72 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved usP72 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM72 u _
  have hu0pc : u0.pc = pcU 76 := by simp only [hu0, SymState.toState_pc, usS72.res, E.eval]; decide
  have hinv0 : ZqInv s0 u ls 0 u0 := by
    refine ⟨?_, ?_, ?_, hm0, hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS72.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS72.res, RegFile.get, E.eval] <;> try rfl
    · have hx7 : u0.getReg .x7 = 0#64 := by
        simp only [hu0, SymState.toState_getReg, usS72.res, RegFile.get, E.eval] <;> try rfl
      rw [hx7]; exact ⟨fun _ i hi => by omega, fun _ => rfl⟩
  obtain ⟨u1, hs1, hpc1, ⟨_, _, h7, hmb, hfr1⟩, hr1⟩ := us_zq_loop s0 u hsp ls hla 38 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc usS81 usI81 (CodeAt.sub codeAt_us 81 1 (by decide)) u1 hpc1 trivial
  set v := usS81.res.st.toState u1 (usS81.res.pc.eval u1 + (pcU 81 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [] u1 v := SymState.regsPreserved usP81 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM81 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, fun a => (hm2 a).trans (hmb a),
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide),
    hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  have hz : FracCodec.ofLimbs ls = 0 ↔ u1.getReg .x7 = 0#64 := by
    rw [ofLimbs_eq_zero_iff, h7, hlen]; rfl
  by_cases h0 : FracCodec.ofLimbs ls = 0
  · have hx : u1.getReg .x7 = 0#64 := hz.mp h0
    simp only [hv, SymState.toState_pc, usS81.res, E.eval, CmpOp.eval, hx, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, if_pos h0]; decide
  · have hne : u1.getReg .x7 ≠ 0#64 := fun h => h0 (hz.mpr h)
    simp only [hv, SymState.toState_pc, usS81.res, E.eval, CmpOp.eval, bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]
    decide

/-! ### Phase 5: the `179`-node wire walk (`5 + 178 × 64 + 53` steps) -/

/-- Wire node `i` rebuilt from the signature bits and the decoded hi digits (`R` = node `13` is raw; node `179` is
    the top node's slot, its wire value `raw + 2^42 · sq`). -/
def wireNode (sig : Bytes S_BYTES) (V i : Nat) : Node :=
  if i < 13 then slotOfParts (sig.extractLsb' (wirePos i) 121) (hdig V i)
  else if i = 13 then (sig.extractLsb' 2762 97).setWidth 129
  else if i < 139 then chainOfParts (sig.extractLsb' (wirePos i) 122) (hdig V (i - 1))
  else if i < 179 then merkleOfParts (sig.extractLsb' (wirePos i) 121) (hdig V (i - 1))
  else ofParts (sig.extractLsb' (wirePos i) 42) (hdig V (i - 1))

def WalkInv (s0 : MachineState) (sig : Bytes S_BYTES) (V i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) ∧ u.getReg .x20 = BitVec.ofNat 64 179 ∧
  HidigAt u V 179 ∧ CtrsAt u V ∧ (∀ k < i, NarrAt u k (wireNode sig V k)) ∧ UsFrame s0 u

/-- Registers the walk prefix may clobber. -/
def walkClobPre : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x28, .x29]

theorem us_walk_pre (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (i : Nat) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcU 87)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 21 21 v ∧ v.pc = (if i = 13 then pcU 110 else pcU 93) ∧
      v.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) ∧
      RegsPreserved walkClobPre u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hp1 := wirePos_succ (show i < 180 by omega)
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hw : 97 ≤ wireW i := by unfold wireW wireNb; split_ifs <;> omega
  have hst0 := symRun_reloc usS87 usI87 (CodeAt.sub codeAt_us 87 2 (by decide)) u hpc trivial
  set u0 := usS87.res.st.toState u (usS87.res.pc.eval u + (pcU 87 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP87 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM87 u _
  have hu0pc : u0.pc = pcU 89 := by simp only [hu0, SymState.toState_pc, usS87.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (wirePos i) := by
    simp only [hu0, SymState.toState_getReg, usS87.res, RegFile.get, E.eval, h18]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 64 := by
    simp only [hu0, SymState.toState_getReg, usS87.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 89 0xe25ff0ef#32 0x1ffe24#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc hfr0 (wirePos i) 64 (by norm_num) le_rfl (by omega) hu0a0 hu0a1
  have hst2 := symRun_reloc usS90 usI90 (CodeAt.sub codeAt_us 90 3 (by decide)) u1 hpc1 trivial
  set v := usS90.res.st.toState u1 (usS90.res.pc.eval u1 + (pcU 90 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x14] u1 v := SymState.regsPreserved usP90 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM90 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    (((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide)), fun a => ((hm2 a).trans (hm1 a)).trans (hm0 a),
    hfr1.step hsp (c := [.x5, .x14]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS90.res, E.eval, CmpOp.eval, hu1x9]
    by_cases h : i = 13
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 13#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · simp only [hv, SymState.toState_getReg, usS90.res, RegFile.get, E.eval, hx12]

/-- Registers the `R` section may clobber. -/
def walkClobR : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x28, .x29]

theorem us_walk_r (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (u : MachineState) (hpc : u.pc = pcU 110)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos 13)) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 21 21 v ∧ v.pc = pcU 116 ∧
      v.getReg .x15 = BitVec.ofNat 64 (sigWin sig (wirePos 13 + 64) 33) ∧ v.getReg .x16 = 0#64 ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos (13 + 1)) ∧
      RegsPreserved walkClobR u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hw13 : wirePos 13 = 2762 := rfl
  have hst0 := symRun_reloc usS110 usI110 (CodeAt.sub codeAt_us 110 2 (by decide)) u hpc trivial
  set u0 := usS110.res.st.toState u (usS110.res.pc.eval u + (pcU 110 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP110 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM110 u _
  have hu0pc : u0.pc = pcU 112 := by simp only [hu0, SymState.toState_pc, usS110.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 112 0xdc9ff0ef#32 0x1ffdc8#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)) (wirePos 13 + 64) 33
    (by norm_num) (by norm_num) (by omega)
    (by simp only [hu0, SymState.toState_getReg, usS110.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu0, SymState.toState_getReg, usS110.res, RegFile.get, E.eval] <;> try rfl)
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos 13) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst2 := symRun_reloc usS113 usI113 (CodeAt.sub codeAt_us 113 3 (by decide)) u1 hpc1 trivial
  set v := usS113.res.st.toState u1 (usS113.res.pc.eval u1 + (pcU 113 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x15, .x16, .x18] u1 v := SymState.regsPreserved usP113 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM113 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide), fun a => ((hm2 a).trans (hm1 a)).trans (hm0 a),
    hfr1.step hsp (c := [.x15, .x16, .x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS113.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS113.res, RegFile.get, E.eval, hx12]
  · simp only [hv, SymState.toState_getReg, usS113.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, usS113.res, RegFile.get, E.eval, BinOp.eval, hu1x18]
    rw [show (97#64 : Word) = BitVec.ofNat 64 97 from rfl, bv_ofNat_add, show wirePos 13 + 97 = wirePos (13 + 1) from rfl]

/-- Registers the FRAC-node middle section may clobber (`a4`, `s1`, `s4` are kept). -/
def walkClobMid : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x19, .x21, .x28, .x29]

theorem us_walk_lo (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i : Nat) (hi : i < 179) (hR : i ≠ 13) (u : MachineState) (hpc : u.pc = pcU 93)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (h19 : u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i)) (hhd : HidigAt u V 179) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 32 32 v ∧ v.pc = pcU 116 ∧
      v.getReg .x15 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) |||
        (BitVec.ofNat 64 (hdig V (hcount i)) <<< wireNb i) ∧
      v.getReg .x16 = BitVec.ofNat 64 (hdig V (hcount i)) >>> (64 - wireNb i) ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      v.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1)) ∧
      RegsPreserved walkClobMid u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hnb := wireNb_cases i
  have hw : wirePos (i + 1) = wirePos i + wireNb i + 64 := by
    rw [wirePos_succ (by omega), wireW_of_ne hR (by omega)]; omega
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hhc : hcount i < 179 := by unfold hcount; split_ifs <;> omega
  have hst0 := symRun_reloc usS93 usI93 (CodeAt.sub codeAt_us 93 6 (by decide)) u hpc trivial
  set u0 := usS93.res.st.toState u (usS93.res.pc.eval u + (pcU 93 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11, .x21] u u0 := SymState.regsPreserved usP93 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM93 u _
  have hu0pc : u0.pc = pcU 99 := by simp only [hu0, SymState.toState_pc, usS93.res, E.eval]; decide
  have hu0x21 : u0.getReg .x21 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, usS93.res, RegFile.get, E.eval, h9]; exact kindNb_eval i (by omega)
  have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, usS93.res, RegFile.get, E.eval, h9]; exact kindNb_eval i (by omega)
  have hu0x10 : u0.getReg .x10 = BitVec.ofNat 64 (wirePos i + 64) := by
    simp only [hu0, SymState.toState_getReg, usS93.res, RegFile.get, E.eval, BinOp.eval, h18]
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 99 0xdfdff0ef#32 0x1ffdfc#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x5, .x6, .x10, .x11, .x21]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos i + 64) (wireNb i) (by omega) (by omega) (by omega) hu0x10 hu0x11
  have hu1x19 : u1.getReg .x19 = hidigA (hcount i) := by rw [hr1 .x19 (by decide), hr0 .x19 (by decide), h19]; rfl
  obtain ⟨u2, hs2, hpc2, hx5, hr2, hm2⟩ := step_lbu codeAt_us 100 0x0009c283#32 (rd := .x5) (rs := .x19) rfl rfl
    (by decide) u1 hpc1 (by
      rw [hu1x19]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega)
        (by omega))
  have hd : u2.getReg .x5 = BitVec.ofNat 64 (hdig V (hcount i)) := by
    rw [hx5, hu1x19]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
      bv_ofNat_toNat_of_lt (lt_trans (hdig_lt150 _ _) (by norm_num)), getByte_congr hm1, getByte_congr hm0]
    exact hhd (hcount i) hhc
  have hst3 := symRun_reloc usS101 usI101 (CodeAt.sub codeAt_us 101 9 (by decide)) u2 hpc2 trivial
  set v := usS101.res.st.toState u2 (usS101.res.pc.eval u2 + (pcU 101 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x6, .x7, .x15, .x16, .x18, .x19] u2 v := SymState.regsPreserved usP101 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM101 u2 _
  have hu2x21 : u2.getReg .x21 = BitVec.ofNat 64 (wireNb i) := by
    rw [hr2 .x21 (by decide), hr1 .x21 (by decide), hu0x21]
  have hu2x12 : u2.getReg .x12 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) := by
    rw [hr2 .x12 (by decide), hx12]
  have hsh : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
  have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    (((RegsPreserved.sigCat hr0 hr1).sigCat hr2).sigCat hr3).mono (by decide),
    fun a => (((hm3 a).trans (hm2 a)).trans (hm1 a)).trans (hm0 a),
    (hfr1.step hsp (c := [.x5]) (by decide) (by decide) hr2 (fun a _ => hm2 a)).step hsp
      (c := [.x6, .x7, .x15, .x16, .x18, .x19]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, usS101.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS101.res, RegFile.get, E.eval, BinOp.eval, hu2x12, hd, hu2x21, hsh]
  · simp only [hv, SymState.toState_getReg, usS101.res, RegFile.get, E.eval, BinOp.eval, hd, hu2x21, hsub, hsh2]
  · simp only [hv, SymState.toState_getReg, usS101.res, RegFile.get, E.eval, BinOp.eval, hu2x21]
    rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18, bv_ofNat_add,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hw]
  · simp only [hv, SymState.toState_getReg, usS101.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr2 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, hcount_succ hR, Nat.add_assoc]

theorem us_walk_join (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (V i : Nat)
    (hi : i < 179) (u : MachineState) (hpc : u.pc = pcU 116) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)))
    (h19 : u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1))) (h20 : u.getReg .x20 = BitVec.ofNat 64 179)
    (hhd : HidigAt u V 179) (hct : CtrsAt u V) (hn : ∀ k < i, NarrAt u k (wireNode sig V k)) (hfr : UsFrame s0 u)
    (h14 : u.getReg .x14 = nodeLo0 (wireNode sig V i)) (h15 : u.getReg .x15 = nodeLo1 (wireNode sig V i))
    (h16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (wireNode sig V i))) :
    ∃ v, Steps verifyImage u 11 11 v ∧ v.pc = (if i + 1 < 179 then pcU 87 else pcU 120) ∧
      WalkInv s0 sig V (i + 1) v := by
  have hst0 := symRun_reloc usS116 usI116 (CodeAt.sub codeAt_us 116 1 (by decide)) u hpc trivial
  set u0 := usS116.res.st.toState u (usS116.res.pc.eval u + (pcU 116 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP116 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM116 u _
  have hu0pc : u0.pc = pcU 117 := by simp only [hu0, SymState.toState_pc, usS116.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hnar, hoth, hr1, hm1, hfr1⟩ := us_call_wsn s0 hsp 117 0xb2dff0ef#32 0x1ffb2c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc (hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, usS116.res, RegFile.get, E.eval, h9]) (wireNode sig V i)
    (by rw [hr0 .x14 (by decide), h14]) (by rw [hr0 .x15 (by decide), h15]) (by rw [hr0 .x16 (by decide), h16])
  have hst2 := symRun_reloc usS118 usI118 (CodeAt.sub codeAt_us 118 2 (by decide)) u1 hpc1 trivial
  set v := usS118.res.st.toState u1 (usS118.res.pc.eval u1 + (pcU 118 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved usP118 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM118 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hu1x20 : u1.getReg .x20 = BitVec.ofNat 64 179 := by rw [hr1 .x20 (by decide), hr0 .x20 (by decide), h20]
  have hfar : ∀ a : Word, (a.toNat < 0x3000 ∨ 0x4680 ≤ a.toNat) → v.getMem a = u.getMem a := by
    intro a ha; rw [hm2, hm1 a (by omega), hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS118.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9, hu1x20]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 179
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS118.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  · rw [hr2 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19]
  · rw [hr2 .x20 (by decide), hu1x20]
  · intro j hj
    unfold MachineState.getByte
    rw [hfar _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
    exact hhd j hj
  · intro l hl; rw [hfar _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · intro k hk
    have hnv : ∀ j nd, NarrAt u1 j nd → NarrAt v j nd := fun j nd ⟨e0, e8, e16⟩ =>
      ⟨by rw [hm2, e0], by rw [hm2, e8], by rw [hm2, e16]⟩
    by_cases hki : k = i
    · subst hki; exact hnv _ _ hnar
    · refine hnv _ _ (hoth k _ (by unfold N_NARR; omega) hki ?_)
      obtain ⟨e0, e8, e16⟩ := hn k (by omega)
      exact ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  · exact hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

/-- Steps of walk iteration `i` (`53` for `R`, `64` otherwise). -/
def wcost (i : Nat) : Nat := if i = 13 then 53 else 64

theorem us_walk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i : Nat) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcU 87)
    (hinv : WalkInv s0 sig V i u) :
    ∃ v, Steps verifyImage u (wcost i) (wcost i) v ∧ v.pc = (if i + 1 < 179 then pcU 87 else pcU 120) ∧
      WalkInv s0 sig V (i + 1) v := by
  obtain ⟨h9, h18, h19, h20, hhd, hct, hn, hfr⟩ := hinv
  obtain ⟨u1, hs1, hpc1, h14, hr1, hm1, hfr1⟩ := us_walk_pre s0 hsp sig hsig i (by omega) u hpc h9 h18 hfr
  have hnarr1 : ∀ k < i, NarrAt u1 k (wireNode sig V k) := fun k hk =>
    let ⟨e0, e8, e16⟩ := hn k hk; ⟨by rw [hm1, e0], by rw [hm1, e8], by rw [hm1, e16]⟩
  by_cases hR : i = 13
  · subst hR
    rw [if_pos rfl] at hpc1
    obtain ⟨u2, hs2, hpc2, h15, h16, h18', hr2, hm2, hfr2⟩ := us_walk_r s0 hsp sig hsig u1 hpc1
      (by rw [hr1 .x18 (by decide), h18]) hfr1
    have hnode : wireNode sig V 13 = (sig.extractLsb' (wirePos 13) 97).setWidth 129 := by
      unfold wireNode wirePos; simp
    obtain ⟨r0, r1, r2⟩ := rNode_regs sig (wirePos 13)
    obtain ⟨v, hs3, hpc3, hinv⟩ := us_walk_join s0 hsp sig V 13 hi u2 hpc2
      (by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), h9]) h18'
      (by rw [hr2 .x19 (by decide), hr1 .x19 (by decide), h19, show hcount (13 + 1) = hcount 13 from rfl])
      (by rw [hr2 .x20 (by decide), hr1 .x20 (by decide), h20])
      (fun j hj => by unfold MachineState.getByte; rw [hm2, hm1]; exact hhd j hj)
      (fun l hl => by rw [hm2, hm1]; exact hct l hl)
      (fun k hk => let ⟨e0, e8, e16⟩ := hnarr1 k hk; ⟨by rw [hm2, e0], by rw [hm2, e8], by rw [hm2, e16]⟩) hfr2
      (by rw [hr2 .x14 (by decide), h14, hnode, r0]) (by rw [h15, hnode, r1]) (by rw [h16, hnode, r2])
    exact ⟨v, Steps.of_eq ((hs1.trans hs2).trans hs3) (by simp [wcost]) (by simp [wcost]), hpc3, hinv⟩
  · rw [if_neg hR] at hpc1
    obtain ⟨u2, hs2, hpc2, h15, h16, h18', h19', hr2, hm2, hfr2⟩ := us_walk_lo s0 hsp sig hsig V i hi hR u1
      hpc1 (by rw [hr1 .x9 (by decide), h9]) (by rw [hr1 .x18 (by decide), h18])
      (by rw [hr1 .x19 (by decide), h19]) (fun j hj => by unfold MachineState.getByte; rw [hm1]; exact hhd j hj) hfr1
    have hregs : u2.getReg .x14 = nodeLo0 (wireNode sig V i) ∧ u2.getReg .x15 = nodeLo1 (wireNode sig V i) ∧
        u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (wireNode sig V i)) := by
      by_cases h13 : i < 13
      · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 121) (hdig V i) := by
          unfold wireNode; rw [if_pos h13]
        have hnb : wireNb i = 57 := by unfold wireNb; rw [if_pos (by omega)]
        have hc : hcount i = i := by unfold hcount; rw [if_pos (by omega)]
        obtain ⟨r0, r1, r2⟩ := node121_regs sig (wirePos i) (hdig V i) (lt_trans (hdig_lt150 _ _) (by norm_num))
        rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hc]; exact ⟨rfl, rfl, rfl⟩
      · by_cases h139 : i < 139
        · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 122) (hdig V (i - 1)) := by
            unfold wireNode; rw [if_neg h13, if_neg hR, if_pos h139]
          have hnb : wireNb i = 58 := by unfold wireNb; rw [if_neg (by omega), if_pos h139]
          have hc : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
          have hd : hdig V (i - 1) < 128 := by
            have := hdig_lt V (i - 1); unfold hiRad at this; rw [if_neg (by omega), if_pos (by omega)] at this; omega
          obtain ⟨r0, r1, r2⟩ := node122_regs sig (wirePos i) (hdig V (i - 1)) hd
          rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hc]; exact ⟨rfl, rfl, rfl⟩
        · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 121) (hdig V (i - 1)) := by
            unfold wireNode; rw [if_neg h13, if_neg hR, if_neg h139, if_pos hi]
          have hnb : wireNb i = 57 := by unfold wireNb; rw [if_neg (by omega), if_neg h139]
          have hc : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
          obtain ⟨r0, r1, r2⟩ := node121_regs sig (wirePos i) (hdig V (i - 1)) (lt_trans (hdig_lt150 _ _) (by norm_num))
          rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hc]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨v, hs3, hpc3, hinv⟩ := us_walk_join s0 hsp sig V i hi u2 hpc2
      (by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), h9]) h18' h19'
      (by rw [hr2 .x20 (by decide), hr1 .x20 (by decide), h20])
      (fun j hj => by unfold MachineState.getByte; rw [hm2, hm1]; exact hhd j hj)
      (fun l hl => by rw [hm2, hm1]; exact hct l hl)
      (fun k hk => let ⟨e0, e8, e16⟩ := hnarr1 k hk; ⟨by rw [hm2, e0], by rw [hm2, e8], by rw [hm2, e16]⟩) hfr2
      hregs.1 hregs.2.1 hregs.2.2
    exact ⟨v, Steps.of_eq ((hs1.trans hs2).trans hs3) (by simp [wcost, hR]) (by simp [wcost, hR]), hpc3, hinv⟩

def wsum : Nat → Nat → Nat
  | _, 0 => 0
  | k, m + 1 => wcost k + wsum (k + 1) m

theorem us_walk_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V : Nat) :
    ∀ m i, i + m = 179 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 87 → WalkInv s0 sig V i u →
      ∃ v, Steps verifyImage u (wsum i m) (wsum i m) v ∧ v.pc = pcU 120 ∧ WalkInv s0 sig V 179 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_walk_iter s0 hsp sig hsig V i (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = 179 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa [wsum] using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, hs1.trans hs2, hpc2, hinv2⟩

set_option maxRecDepth 100000 in
theorem wsum_walk : wsum 0 179 = 11445 := by decide +kernel

theorem us_walk (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (V : Nat) (u : MachineState) (hpc : u.pc = pcU 82) (hhd : HidigAt u V 179) (hct : CtrsAt u V)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 11450 11450 v ∧ v.pc = pcU 120 ∧ WalkInv s0 sig V 179 v := by
  have hst0 := symRun_reloc usS82 usI82 (CodeAt.sub codeAt_us 82 5 (by decide)) u hpc trivial
  set u0 := usS82.res.st.toState u (usS82.res.pc.eval u + (pcU 82 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9, .x18, .x19, .x20] u u0 := SymState.regsPreserved usP82 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM82 u _
  have hu0pc : u0.pc = pcU 87 := by simp only [hu0, SymState.toState_pc, usS82.res, E.eval]; decide
  have hinv0 : WalkInv s0 sig V 0 u0 := by
    refine ⟨?_, ?_, ?_, ?_, fun j hj => by unfold MachineState.getByte; rw [hm0]; exact hhd j hj,
      fun l hl => by rw [hm0]; exact hct l hl, fun k hk => by omega,
      hfr.step hsp (c := [.x9, .x18, .x19, .x20]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS82.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS82.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS82.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS82.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, hinv1⟩ := us_walk_loop s0 hsp sig hsig V 179 0 rfl (by norm_num) u0 hu0pc hinv0
  rw [wsum_walk] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hinv1⟩

/-! ### Epilogues -/

theorem spU_add16 (s0 : MachineState) : spU s0 + 16#64 = s0.getReg .x2 := by
  unfold spU; rw [BitVec.add_assoc, show (0xfffffffffffffff0#64 : Word) + 16#64 = 0#64 by decide, BitVec.add_zero]

/-- Registers `unpack_sig` clobbers (as seen by its caller; `ra`, `sp` are restored). -/
def unpackSigClob : List Reg :=
  [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29]

theorem us_epi (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hfr : UsFrame s0 u)
    {start len : Nat} {fuel : Nat} {r : Result} (hrun : symRun {} ((usLit.drop start).take len) 0x1000#64 fuel = some r)
    (hind : allPcIndep ((usLit.drop start).take len) = true) (hlen : start + len ≤ usLit.length)
    (hpc : u.pc = pcU start) (hpcr : r.pc.eval u + (pcU start - 0x1000#64) = pcU 125)
    (hobl : r.obligs u ↔ accessValid (u.getReg .x2) 8 = true)
    (hx1 : (r.st.toState u (pcU 125)).getReg .x1 = u.getMem (u.getReg .x2))
    (hx2 : (r.st.toState u (pcU 125)).getReg .x2 = u.getReg .x2 + 16#64)
    (hpres : regFilePreserved [.x1, .x2, .x10] r.st.regs = true) (hmem : r.st.mem = []) :
    ∃ v, Steps verifyImage u (r.steps + 1) (r.cycles + 1) v ∧ v.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      v.getReg .x10 = (r.st.toState u (pcU 125)).getReg .x10 ∧ v.getReg .x1 = s0.getReg .x1 ∧
      v.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have h16 := spU_toNat hsp
  have hspl := hsp.2.1
  have hspa := hsp.1
  have hsph := hsp.2.2
  have hob : r.obligs u := hobl.mpr (by
    rw [hfr.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega))
  have hst := symRun_reloc hrun hind (CodeAt.sub codeAt_us start len hlen) u hpc hob
  rw [hpcr] at hst
  set w := r.st.toState u (pcU 125) with hw
  have hret := Steps.of_ret codeAt_us 125 rfl w (by rw [hw, SymState.toState_pc])
  have hr : RegsPreserved [.x1, .x2, .x10] u w := SymState.regsPreserved hpres u _
  have hm : ∀ a, w.getMem a = u.getMem a := SymState.memEq_of_nil hmem u _
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by rw [hx1, hfr.sp, hfr.ra]
  have hw2 : w.getReg .x2 = s0.getReg .x2 := by rw [hx2, hfr.sp, spU_add16]
  refine ⟨_, hst.trans hret, ?_, by rw [MachineState.getReg_setPC], by rw [MachineState.getReg_setPC, hw1],
    by rw [MachineState.getReg_setPC, hw2], fun q hq => by rw [MachineState.getReg_setPC]; exact (hr q (fun h => hq
      (by simp at h; rcases h with rfl | rfl | rfl <;> decide))).trans (hfr.regs q hq),
    fun a => by rw [MachineState.getMem_setPC, hm]⟩
  change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]

theorem us_ret_fail (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 122)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 4 4 v ∧ v.pc = s0.getReg .x1 &&& ~~~1#64 ∧ v.getReg .x10 = 1#64 ∧
      v.getReg .x1 = s0.getReg .x1 ∧ v.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 v ∧
      (∀ a, v.getMem a = u.getMem a) := by
  obtain ⟨v, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_epi s0 hsp u hfr usS122 usI122 (by decide) hpc
    (by simp only [usS122.res, E.eval]; decide)
    (by simp only [Result.obligs, usS122.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS122.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS122.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl)
    (by decide) usM122
  refine ⟨v, Steps.of_eq hs1 rfl rfl, hpc1, ?_, hx1, hx2, hr1, hm1⟩
  rw [hx10]; simp only [SymState.toState_getReg, usS122.res, RegFile.get, E.eval] <;> try rfl

/-! ### The top node's slot (wire node `179`, Merkle slot `40`, `42` raw bits) and the pad bit, by `vf179n`

`unpack_sig` walks nodes `0..178`; word `120` jumps to the appended `vf179n` (verify words `1331..1344`), which reads
the `42` raw bits at `wirePos 179 = 22949` into `NARR[179] = raw << 16` (`lo1 = hi = 0`; `sq` stays in `HIDIG[178]`;
the verifier's `vgate` ORs the gate bits in later and `rsn179` splices the quotient), then the pad bit `22991`: set
→ `us_fail` (`a0 = 1`), clear → `a0 = 0` and `us_ret`. -/

/-- `NARR[179]` after `unpack_sig`: the top slot's `42` raw bits shifted up by the `16` gate bits. -/
def wireTop (ws : WireSigC) : Node := BitVec.ofNat 129 (ws.raw * 2 ^ 16)

/-- `HIDIG[178]` holds the top node's quotient digit `sq`. -/
def SqAt (t : MachineState) (sq : Nat) : Prop := (t.getByte (hidigA 178)).toNat = sq

/-- `NARR[179]` as `vf179n` writes it from the signature bits. -/
def wireTopOf (sig : Bytes S_BYTES) : Node := BitVec.ofNat 129 (sigWin sig (wirePos 179) 42 * 2 ^ 16)

theorem wireTopOf_regs (sig : Bytes S_BYTES) :
    nodeLo0 (wireTopOf sig) = BitVec.ofNat 64 (sigWin sig (wirePos 179) 42) <<< 16 ∧
    nodeLo1 (wireTopOf sig) = 0#64 ∧ BitVec.ofNat 64 (nodeHiBit (wireTopOf sig)) = 0#64 := by
  have hw := sigWin_lt sig (wirePos 179) 42
  have hN : (wireTopOf sig).toNat = sigWin sig (wirePos 179) 42 * 2 ^ 16 := by
    unfold wireTopOf; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hN, bv_ofNat_shl, BitVec.toNat_ofNat]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hN, Nat.div_eq_of_lt (by omega)]; rfl
  · rw [nodeHiBit_eq_div, hN, Nat.div_eq_of_lt (by omega)]

def vfLit : List (BitVec 32) := [0x00090513#32, 0x02a00593#32, 0xaf1ff0ef#32, 0x01061713#32, 0x00000793#32,
  0x00000813#32, 0x00048513#32, 0x855ff0ef#32, 0x02a90513#32, 0x00100593#32, 0xad1ff0ef#32, 0xd20616e3#32,
  0x00000513#32, 0xd29ff06f#32]

set_option maxRecDepth 100000 in
theorem vfCode_eq : AutoLayout.VR_CODE_vf179n = vfLit := rfl

theorem codeAt_vf : CodeAt verifyImage AutoLayout.VR_PC_vf179n vfLit := vfCode_eq ▸ AutoLayout.codeAt_VR_vf179n

abbrev VF : Word := AutoLayout.VR_PC_vf179n
abbrev pcV (k : Nat) : Word := VF + BitVec.ofNat 64 (4 * k)

theorem pcV_toNat {k : Nat} (hk : k < 1000) : (pcV k).toNat = 0x24cc + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (VF : Word).toNat = 0x24cc from rfl]; omega

theorem pcV_even {k : Nat} (hk : k < 1000) : pcV k &&& ~~~1#64 = pcV k :=
  and_not1_of_even (by rw [pcV_toNat hk]; omega)

def vfB0 : List (BitVec 32) := (vfLit.drop 0).take 2
shrincs_block vfS0 := symRun {} vfB0 0x1000#64 6
theorem vfI0 : allPcIndep vfB0 = true := rfl
theorem vfP0 : regFilePreserved [.x10, .x11] vfS0.res.st.regs = true := rfl
theorem vfM0 : vfS0.res.st.mem = [] := rfl
def vfB3 : List (BitVec 32) := (vfLit.drop 3).take 4
shrincs_block vfS3 := symRun {} vfB3 0x1000#64 8
theorem vfI3 : allPcIndep vfB3 = true := rfl
theorem vfP3 : regFilePreserved [.x10, .x14, .x15, .x16] vfS3.res.st.regs = true := rfl
theorem vfM3 : vfS3.res.st.mem = [] := rfl
def vfB8 : List (BitVec 32) := (vfLit.drop 8).take 2
shrincs_block vfS8 := symRun {} vfB8 0x1000#64 6
theorem vfI8 : allPcIndep vfB8 = true := rfl
theorem vfP8 : regFilePreserved [.x10, .x11] vfS8.res.st.regs = true := rfl
theorem vfM8 : vfS8.res.st.mem = [] := rfl
def vfB11 : List (BitVec 32) := (vfLit.drop 11).take 1
shrincs_block vfS11 := symRun {} vfB11 0x1000#64 5
theorem vfI11 : allPcIndep vfB11 = true := rfl
theorem vfP11 : regFilePreserved [] vfS11.res.st.regs = true := rfl
theorem vfM11 : vfS11.res.st.mem = [] := rfl
def vfB12 : List (BitVec 32) := (vfLit.drop 12).take 2
shrincs_block vfS12 := symRun {} vfB12 0x1000#64 6
theorem vfI12 : allPcIndep vfB12 = true := rfl
theorem vfP12 : regFilePreserved [.x10] vfS12.res.st.regs = true := rfl
theorem vfM12 : vfS12.res.st.mem = [] := rfl

theorem vf_call_getbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : vfLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcV idx + signExtend21 off = AutoLayout.VR_PC_get_bits) (hidx : idx < 14)
    (u : MachineState) (hpc : u.pc = pcV idx) (hfr : UsFrame s0 u) (pos n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (hpn : pos + n ≤ 22992) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ v, Steps verifyImage u 16 16 v ∧ v.pc = pcV (idx + 1) ∧ v.getReg .x12 = BitVec.ofNat 64 (sigWin sig pos n) ∧
      RegsPreserved (.x1 :: getBitsClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_vf idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hx12, hr1, hm1⟩ := getBits_spec codeAt_getBits_verify v0 hpc0 pos n (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1])
  rw [getBits_sigWin (hfr0.sigBits hsp hsig) hn (by unfold S_BYTES; omega)] at hx12
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcV_even (by omega)], hx12,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := getBitsClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem vf_call_wsn (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : vfLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcV idx + signExtend21 off = AutoLayout.VR_PC_write_sig_node) (hidx : idx < 14)
    (u : MachineState) (hpc : u.pc = pcV idx) (hfr : UsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (nd : Node) (h14 : u.getReg .x14 = nodeLo0 nd)
    (h15 : u.getReg .x15 = nodeLo1 nd) (h16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ v, Steps verifyImage u 8 8 v ∧ v.pc = pcV (idx + 1) ∧ NarrAt v i nd ∧
      (∀ j nd', j < N_NARR → j ≠ i → NarrAt u j nd' → NarrAt v j nd') ∧
      RegsPreserved (.x1 :: writeSigNodeClob) u v ∧
      (∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_vf idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hn1, hoth, hm1, hr1⟩ := writeSigNode_narr codeAt_writeSigNode_verify v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0]) nd (by rw [hr0 .x14 (by decide), h14])
    (by rw [hr0 .x15 (by decide), h15]) (by rw [hr0 .x16 (by decide), h16])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcV_even (by omega)], hn1, ?_,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  · intro j nd' hj hne ⟨e0, e8, e16⟩
    exact hoth j nd' hj hne ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  · unfold N_NARR at hi
    exact hfr0.step hsp (c := writeSigNodeClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
      have := ha (0x3000, 0x4680) (by simp [usRegions]); dsimp only at this; omega))

/-- Steps of the accept tail: `j vf179n` (`1`) + `vf179n` (`51`) + epilogue (`3`). -/
def US_TAIL : Nat := 55

theorem wireNode_179 (sig : Bytes S_BYTES) (V : Nat) :
    wireNode sig V 179 = ofParts (sig.extractLsb' (wirePos 179) 42) (hdig V 178) := by
  unfold wireNode; rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]

set_option maxHeartbeats 1000000 in
/-- The tail from word `120` after the walk over nodes `0..178`: `vf179n` writes `NARR[179] = wireTopOf sig`, then
    reads the pad bit `22991`: set → `a0 = 1` (`54` steps), clear → `a0 = 0` (`55` steps). -/
theorem us_tail179 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V : Nat) (u : MachineState) (hpc : u.pc = pcU 120)
    (hinv : WalkInv s0 sig V 179 u) :
    ∃ t k, Steps verifyImage u k k t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x1 = s0.getReg .x1 ∧ t.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 t ∧
      MemEqOutside (usMem (s0.getReg .x2)) s0 t ∧
      (sig.getLsbD 22991 = true → k = 54 ∧ t.getReg .x10 = 1#64) ∧
      (sig.getLsbD 22991 = false → k = US_TAIL ∧ t.getReg .x10 = 0#64 ∧ CtrsAt t V ∧ HidigAt t V 179 ∧
        (∀ k < 179, NarrAt t k (wireNode sig V k)) ∧ NarrAt t 179 (wireTopOf sig)) := by
  obtain ⟨h9, h18, h19, h20, hhd, hct, hn, hfr⟩ := hinv
  -- w120: `j vf179n`
  have hst0 := symRun_reloc usS120 usI120 (CodeAt.sub codeAt_us 120 1 (by decide)) u hpc trivial
  set u0 := usS120.res.st.toState u (usS120.res.pc.eval u + (pcU 120 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [] u u0 := SymState.regsPreserved usP120 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM120 u _
  have hu0pc : u0.pc = pcV 0 := by simp only [hu0, SymState.toState_pc, usS120.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := []) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0x18 : u0.getReg .x18 = BitVec.ofNat 64 (wirePos 179) := (hr0 .x18 (by decide)).trans h18
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 179 := (hr0 .x9 (by decide)).trans h9
  -- vf 0..1: `a0 = s2`, `a1 = 42`
  have hst1 := symRun_reloc vfS0 vfI0 (CodeAt.sub codeAt_vf 0 2 (by decide)) u0 hu0pc trivial
  set u1 := vfS0.res.st.toState u0 (vfS0.res.pc.eval u0 + (pcV 0 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10, .x11] u0 u1 := SymState.regsPreserved vfP0 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil vfM0 u0 _
  have hu1pc : u1.pc = pcV 2 := by simp only [hu1, SymState.toState_pc, vfS0.res, E.eval]; decide
  have hfr1 := hfr0.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  -- vf 2: `get_bits(wirePos 179, 42)`
  obtain ⟨u2, hs2, hpc2, hx12a, hr2, hm2, hfr2⟩ := vf_call_getbits s0 hsp sig hsig 2 0xaf1ff0ef#32 0x1ffaf0#21
    rfl rfl (by decide) (by norm_num) u1 hu1pc hfr1 (wirePos 179) 42 (by norm_num) (by norm_num) (by decide)
    (by simp only [hu1, SymState.toState_getReg, vfS0.res, RegFile.get, E.eval, hu0x18])
    (by simp only [hu1, SymState.toState_getReg, vfS0.res, RegFile.get, E.eval] <;> try rfl)
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos 179) :=
    (hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hu0x18)
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 179 :=
    (hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hu0x9)
  -- vf 3..6: `a4 = a2 << 16`, `a5 = a6 = 0`, `a0 = s1`
  have hst3 := symRun_reloc vfS3 vfI3 (CodeAt.sub codeAt_vf 3 4 (by decide)) u2 hpc2 trivial
  set u3 := vfS3.res.st.toState u2 (vfS3.res.pc.eval u2 + (pcV 3 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x10, .x14, .x15, .x16] u2 u3 := SymState.regsPreserved vfP3 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil vfM3 u2 _
  have hu3pc : u3.pc = pcV 7 := by simp only [hu3, SymState.toState_pc, vfS3.res, E.eval]; decide
  have hfr3 := hfr2.step hsp (c := [.x10, .x14, .x15, .x16]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  have hreg := wireTopOf_regs sig
  have hu3x14 : u3.getReg .x14 = nodeLo0 (wireTopOf sig) := by
    rw [hreg.1]; simp only [hu3, SymState.toState_getReg, vfS3.res, RegFile.get, E.eval, BinOp.eval, hx12a]; rfl
  have hu3x15 : u3.getReg .x15 = nodeLo1 (wireTopOf sig) := by
    rw [hreg.2.1]; simp only [hu3, SymState.toState_getReg, vfS3.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu3x16 : u3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (wireTopOf sig)) := by
    rw [hreg.2.2]; simp only [hu3, SymState.toState_getReg, vfS3.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu3x10 : u3.getReg .x10 = BitVec.ofNat 64 179 := by
    simp only [hu3, SymState.toState_getReg, vfS3.res, RegFile.get, E.eval, BinOp.eval, hu2x9] <;> try rfl
  -- vf 7: `write_sig_node(179)`
  obtain ⟨u4, hs4, hpc4, hnar, hoth, hr4, hm4, hfr4⟩ := vf_call_wsn s0 hsp 7 0x855ff0ef#32 0x1ff854#21 rfl rfl
    (by decide) (by norm_num) u3 hu3pc hfr3 179 (by unfold N_NARR; norm_num) hu3x10
    (wireTopOf sig) hu3x14 hu3x15 hu3x16
  have hu4x18 : u4.getReg .x18 = BitVec.ofNat 64 (wirePos 179) :=
    (hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans hu2x18)
  -- vf 8..9: `a0 = s2 + 42`, `a1 = 1`
  have hst5 := symRun_reloc vfS8 vfI8 (CodeAt.sub codeAt_vf 8 2 (by decide)) u4 hpc4 trivial
  set u5 := vfS8.res.st.toState u4 (vfS8.res.pc.eval u4 + (pcV 8 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x10, .x11] u4 u5 := SymState.regsPreserved vfP8 u4 _
  have hm5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil vfM8 u4 _
  have hu5pc : u5.pc = pcV 10 := by simp only [hu5, SymState.toState_pc, vfS8.res, E.eval]; decide
  have hfr5 := hfr4.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  -- vf 10: `get_bits(22991, 1)`, the pad bit
  obtain ⟨u6, hs6, hpc6, hx12b, hr6, hm6, hfr6⟩ := vf_call_getbits s0 hsp sig hsig 10 0xad1ff0ef#32 0x1ffad0#21
    rfl rfl (by decide) (by norm_num) u5 hu5pc hfr5 (wirePos 179 + 42) 1 (by norm_num) (by norm_num) (by decide)
    (by simp only [hu5, SymState.toState_getReg, vfS8.res, RegFile.get, E.eval, BinOp.eval, hu4x18]
        rw [show (42#64 : Word) = BitVec.ofNat 64 42 from rfl, bv_ofNat_add])
    (by simp only [hu5, SymState.toState_getReg, vfS8.res, RegFile.get, E.eval] <;> try rfl)
  have hpad : u6.getReg .x12 = BitVec.ofNat 64 (sig.getLsbD 22991).toNat := by
    rw [hx12b, sigWin_one]; rfl
  -- vf 11: `bnez a2, us_fail`
  have hst7 := symRun_reloc vfS11 vfI11 (CodeAt.sub codeAt_vf 11 1 (by decide)) u6 hpc6 trivial
  set u7 := vfS11.res.st.toState u6 (vfS11.res.pc.eval u6 + (pcV 11 - 0x1000#64)) with hu7
  have hr7 : RegsPreserved [] u6 u7 := SymState.regsPreserved vfP11 u6 _
  have hm7 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil vfM11 u6 _
  have hfr7 := hfr6.step hsp (c := []) (by decide) (by decide) hr7 (fun a _ => hm7 a)
  have hu7pc : u7.pc = if sig.getLsbD 22991 then pcU 122 else pcV 12 := by
    simp only [hu7, SymState.toState_pc, vfS11.res, E.eval, CmpOp.eval, hpad]
    cases sig.getLsbD 22991 <;> decide
  have hmem47 : ∀ a, u7.getMem a = u4.getMem a := fun a => by rw [hm7, hm6, hm5]
  have hmem03 : ∀ a, u3.getMem a = u.getMem a := fun a => by rw [hm3, hm2, hm1, hm0]
  have hst07 : Steps verifyImage u 50 50 u7 :=
    Steps.of_eq ((((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hst5).trans hs6).trans hst7))
      rfl rfl
  cases hb : sig.getLsbD 22991
  · -- pad clear: vf 12..13 (`a0 = 0`, `j us_ret`), then the epilogue
    rw [hb] at hu7pc
    simp only [Bool.false_eq_true, ↓reduceIte] at hu7pc
    have hst8 := symRun_reloc vfS12 vfI12 (CodeAt.sub codeAt_vf 12 2 (by decide)) u7 hu7pc trivial
    set u8 := vfS12.res.st.toState u7 (vfS12.res.pc.eval u7 + (pcV 12 - 0x1000#64)) with hu8
    have hr8 : RegsPreserved [.x10] u7 u8 := SymState.regsPreserved vfP12 u7 _
    have hm8 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil vfM12 u7 _
    have hu8pc : u8.pc = pcU 123 := by simp only [hu8, SymState.toState_pc, vfS12.res, E.eval]; decide
    have hfr8 := hfr7.step hsp (c := [.x10]) (by decide) (by decide) hr8 (fun a _ => hm8 a)
    obtain ⟨t, hs9, hpc9, hx10, hx1, hx2, hr9, hm9⟩ := us_epi s0 hsp u8 hfr8 usS123 usI123 (by decide) hu8pc
      (by simp only [usS123.res, E.eval]; decide)
      (by simp only [Result.obligs, usS123.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        BitVec.add_zero])
      (by simp only [SymState.toState_getReg, usS123.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero])
      (by simp only [SymState.toState_getReg, usS123.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl)
      (by decide) usM123
    have hmemT : ∀ a, t.getMem a = u4.getMem a := fun a => by rw [hm9, hm8, hmem47]
    refine ⟨t, US_TAIL, Steps.of_eq ((hst07.trans hst8).trans hs9) rfl rfl, hpc9, hx1, hx2, hr9,
      fun a ha => (hm9 a).trans (hfr8.mem a ha), fun h => absurd h (by simp), fun _ => ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hx10]; simp only [SymState.toState_getReg, usS123.res, RegFile.get, E.eval]
      simp only [hu8, SymState.toState_getReg, vfS12.res, RegFile.get, E.eval] <;> try rfl
    · intro l hl
      rw [hmemT, hm4 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hmem03]; exact hct l hl
    · intro j hj
      unfold MachineState.getByte
      rw [hmemT, hm4 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega)), hmem03]
      have := hhd j hj; unfold MachineState.getByte at this; exact this
    · intro k hk
      obtain ⟨e0, e8, e16⟩ := hn k hk
      obtain ⟨f0, f8, f16⟩ := hoth k _ (by unfold N_NARR; omega) (by omega)
        ⟨by rw [hmem03, e0], by rw [hmem03, e8], by rw [hmem03, e16]⟩
      exact ⟨by rw [hmemT, f0], by rw [hmemT, f8], by rw [hmemT, f16]⟩
    · obtain ⟨f0, f8, f16⟩ := hnar
      exact ⟨by rw [hmemT, f0], by rw [hmemT, f8], by rw [hmemT, f16]⟩
  · -- pad set: `us_fail`
    rw [hb] at hu7pc
    simp only [↓reduceIte] at hu7pc
    obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hm8⟩ := us_ret_fail s0 hsp u7 hu7pc hfr7
    exact ⟨t, 54, Steps.of_eq (hst07.trans hs8) rfl rfl, hpc8, hx1, hx2, hr8,
      fun a ha => (hm8 a).trans (hfr7.mem a ha), fun _ => ⟨rfl, hx10⟩, fun h => absurd h (by simp)⟩

/-! ### `decodeSig` bridge -/

theorem extract0_toNat (sig : Bytes S_BYTES) : (sig.extractLsb' 0 1189).toNat = sig.toNat % 2 ^ 1189 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem decodeSig_big {sig : Bytes S_BYTES} (h : smallRadices.prod ≤ sig.toNat % 2 ^ 1189) :
    decodeSig sig = none := by
  unfold decodeSig
  split_ifs
  · rfl
  · rw [extract0_toNat, FracCodec.decodeChecked_eq_none.mpr h]

theorem decodeSig_padset {sig : Bytes S_BYTES} (h : sig.getLsbD 22991 = true) : decodeSig sig = none := by
  unfold decodeSig; rw [if_pos h]

/-- A successful decode is exactly what `unpack_sig` computes: `SMALL` canonical, the walk's `wireNode` (node `179` =
    the top slot's wire value) and the counters are the low `SMALL` digits. -/
theorem decodeSig_wire {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    sig.toNat % 2 ^ 1189 < smallRadices.prod ∧
    (∀ i < 180, narrNodeOf p i = wireNode sig (sig.toNat % 2 ^ 1189) i) ∧
    (∀ l : Fin D_LAYERS, p.ctrsHt l = ((sig.toNat % 2 ^ 1189) / ctrProd l.val) % htWireRadix l.val) := by
  obtain ⟨ds, hds, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨ds', hds', hgc⟩ := decodeSig_merkle_gc h
  have hdd : ds' = ds := Option.some.inj (hds'.symm.trans hds)
  subst hdd
  rw [extract0_toNat] at hds
  set V := sig.toNat % 2 ^ 1189 with hV
  have hlt : V < smallRadices.prod := by
    by_contra hge
    rw [FracCodec.decodeChecked_eq_none.mpr (by omega)] at hds; cases hds
  have hdsE : ds' = FracCodec.decode smallRadices V := by
    unfold FracCodec.decodeChecked at hds; rw [if_pos hlt] at hds; exact (Option.some.inj hds).symm
  subst hdsE
  refine ⟨hlt, ?_, ?_⟩
  · intro i hi
    unfold wireNode
    by_cases h13 : i < 13
    · rw [if_pos h13]
      have e : narrNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by unfold narrNodeOf; rw [dif_pos h13]
      rw [e, hs1]
      show slotOfParts (sig.extractLsb' (1189 + 121 * i) 121) ((FracCodec.decode smallRadices V).getD (4 + i) 0) = _
      rw [decode_small_hi V (by omega)]
      unfold wirePos; rw [if_pos (by omega)]
    · by_cases hR : i = 13
      · subst hR
        rw [if_neg h13, if_pos rfl, show narrNodeOf p 13 = p.r.setWidth 129 from narrNodeOf_R p, hr]
      · rw [if_neg h13, if_neg hR]
        by_cases h139 : i < 139
        · rw [if_pos h139]
          have hw : wirePos i = 2859 + 122 * (i - 14) := by unfold wirePos; rw [if_neg (by omega), if_pos h139]
          have e : narrNodeOf p i = p.chains ⟨i - 14, by unfold CHAIN_SLOTS; omega⟩ := by
            unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_pos h139]
          rw [e, hch]
          show chainOfParts (sig.extractLsb' (2859 + 122 * (i - 14)) 122)
            ((FracCodec.decode smallRadices V).getD (17 + (i - 14)) 0) = _
          rw [show 17 + (i - 14) = 4 + (i - 1) by omega, decode_small_hi V (by omega), hw]
        · rw [if_neg h139]
          have hw : wirePos i = 18109 + 121 * (i - 139) := by
            unfold wirePos; rw [if_neg (by omega), if_neg h139, if_pos hi]
          by_cases h179 : i < 179
          · rw [if_pos h179]
            have e : narrNodeOf p i = p.merkle ⟨i - 139, by unfold MERKLE_SLOTS; omega⟩ := by
              unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_neg h139, dif_pos hi]
            have hk : i - 139 ≠ GC_SLOT := by unfold GC_SLOT; omega
            rw [e, hmk]
            show ofParts (sig.extractLsb' (18109 + 121 * (i - 139)) (merkleLoBits (i - 139)))
              ((FracCodec.decode smallRadices V).getD (142 + (i - 139)) 0) = _
            rw [merkleLoBits_of_ne hk, show 142 + (i - 139) = 4 + (i - 1) by omega, decode_small_hi V (by omega), hw]
          · rw [if_neg h179]
            have h179' : i = 179 := by omega
            subst h179'
            have e : narrNodeOf p 179 = p.merkle ⟨GC_SLOT, by decide⟩ := by
              unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_neg h139, dif_pos hi]; rfl
            rw [e, hgc, show (182 : Nat) = 4 + 178 from rfl, decode_small_hi V (by norm_num)]
            rfl
  · intro l
    rw [hc l, decode_small_lo V (by have := l.isLt; unfold D_LAYERS at this; omega)]

/-- NARR node `179` is the top node's Merkle slot `GC_SLOT = 40`. -/
theorem narrNodeOf_179 (p : ParsedSig) : narrNodeOf p 179 = p.merkle ⟨GC_SLOT, by decide⟩ := rfl

/-- `narrNodeOf` of a filled view: only node `179` (Merkle slot `40`) changes. -/
theorem narrNodeOf_topFillSig (p : ParsedSig) (n : Node) (i : Nat) :
    narrNodeOf (topFillSig p n) i = if i = 179 then n else narrNodeOf p i := by
  by_cases h179 : i = 179
  · subst h179; rw [if_pos rfl]; rfl
  · rw [if_neg h179]
    unfold narrNodeOf
    split_ifs with h1 h2 h3 h4 <;> try rfl
    simp only [topFillSig]
    split_ifs with h5
    · exfalso; simp only [GC_SLOT] at h5; omega
    · rfl

/-- What `vf179n` leaves in `NARR[179]` and `HIDIG[178]` is the wire signature's pieces. -/
theorem wireTop_wireOf {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    wireTop (wireOf p) = wireTopOf sig ∧ (wireOf p).sq = hdig (sig.toNat % 2 ^ 1189) 178 := by
  obtain ⟨_, hwire, _⟩ := decodeSig_wire h
  have h179 := hwire 179 (by norm_num)
  rw [narrNodeOf_179, wireNode_179] at h179
  set V := sig.toNat % 2 ^ 1189
  have hd : hdig V 178 < 64 := by
    have := hdig_lt V 178; unfold hiRad at this
    rw [if_neg (by norm_num), if_neg (by norm_num)] at this; exact this
  have hN := ofParts_toNat (H := 64) (by norm_num) (sig.extractLsb' (wirePos 179) 42) hd
  rw [extractLsb'_toNat_sigWin] at hN
  have hs := sigWin_lt sig (wirePos 179) 42
  have hmod : (sigWin sig (wirePos 179) 42 + hdig V 178 * 2 ^ 42) % 2 ^ 42 = sigWin sig (wirePos 179) 42 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hdiv : (sigWin sig (wirePos 179) 42 + hdig V 178 * 2 ^ 42) / 2 ^ 42 = hdig V 178 := by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hs, Nat.zero_add]
  refine ⟨?_, ?_⟩
  · unfold wireTop wireTopOf wireOf; dsimp only; rw [h179, hN, hmod]
  · unfold wireOf; dsimp only; rw [h179, hN, hdiv]

/-! ### `unpack_sig` ↔ `decodeSig` -/

/-- Steps / cycles of `unpack_sig` on the accept path (reject paths: `SMALL ≥ ∏` `16,452 / 27,090`; pad bit set
    `27,952 / 38,590`). -/
def US_STEPS : Nat := 27953
def US_CYCLES : Nat := 38591

set_option maxHeartbeats 400000 in
/-- **`unpack_sig` spec** (verify image, called with `ra` and an `SpOK` stack): with the signature bits at
    `SIG = 80` and `HT_PARAMS[l] + 64 = htMaxCtr l` (`CtrRadixAt`), `unpack_sig` returns to `ra` with `a0 = 1` iff
    `decodeSig sig = none`; on `decodeSig sig = some p` it returns `a0 = 0`, `NarrSigAt t (topFillSig p (wireTop
    (wireOf p)))` (node `179` = the top slot's `42` raw bits shifted up by the `16` gate bits, still zero),
    `HIDIG[178] = (wireOf p).sq` and `CTRS[1 + l] = p.ctrsHt l` (the full counters), in exactly `27,953` steps /
    `38,591` cycles (always `≤`). Only `usMem sp` (`CTRS[1..4]`, `NARR`, `LIMBS`/`HIDIG`, its `16`-byte stack slot) and
    `unpackSigClob` change. -/
theorem unpackSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s sig) (ht : CtrRadixAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧
        NarrSigAt t (topFillSig p (wireTop (wireOf p))) ∧ SqAt t (wireOf p).sq ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) := by
  set V := sig.toNat % 2 ^ 1189 with hV
  have hregs : ∀ v : MachineState, v.getReg .x1 = s.getReg .x1 → v.getReg .x2 = s.getReg .x2 →
      RegsPreserved usClob s v → RegsPreserved unpackSigClob s v := by
    intro v h1 h2 hr r hr'
    by_cases e1 : r = .x1
    · subst e1; exact h1
    · by_cases e2 : r = .x2
      · subst e2; exact h2
      · exact hr r (by simp only [usClob, unpackSigClob, List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢
                       tauto)
  have hmemF : ∀ u v : MachineState, UsFrame s u → (∀ a, v.getMem a = u.getMem a) →
      MemEqOutside (usMem (s.getReg .x2)) s v := fun u v hf hm a ha => (hm a).trans (hf.mem a ha)
  obtain ⟨t0, hs0, hpc0, hfr0⟩ := us_p0 s (by rw [hpc]; decide) hsp
  obtain ⟨t1, hs1, hpc1, h9, hl1, hfr1⟩ := us_p1 s hsp sig hsig t0 hpc0 hfr0
  have hV1189 : V < 2 ^ 1189 := Nat.mod_lt _ (by positivity)
  have hinv2 : CtrInv s V 0 t1 := by
    refine ⟨h9, ⟨limbsOfNat 38 V, limbsOfNat_length 38 V, limbsOfNat_ok 38 V, hl1, ?_⟩, fun k hk => by omega,
      hfr1⟩
    rw [limbsOfNat_ofLimbs, Nat.mod_eq_of_lt (lt_trans hV1189 (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]
    simp [ctrProd]
  obtain ⟨t2, hs2, hpc2, hinv2'⟩ := us_ctr_loop s hsp ht V 4 0 rfl (by norm_num) t1 hpc1 hinv2
  obtain ⟨t5, hs5, hpc5, ⟨ls5, hlen5, hok5, hla5, hval5⟩, hhd5, hct5, hfr5⟩ :=
    us_chunks s hsp V t2 hpc2 hinv2'
  obtain ⟨t6, hs6, hpc6, hm6, hr6, hfr6⟩ := us_zq s hsp ls5 hlen5 t5 hpc5 hla5 hfr5
  have hzero : FracCodec.ofLimbs ls5 = 0 ↔ V < smallRadices.prod := by
    rw [hval5, Nat.div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exfalso; have := FracCodec.prod_pos smallRadices_pos; omega
      · exact h
    · intro h; exact Or.inr h
  by_cases hz : FracCodec.ofLimbs ls5 = 0
  · rw [if_pos hz] at hpc6
    obtain ⟨t7, hs7, hpc7, hinv7⟩ := us_walk s hsp sig hsig V t6 hpc6
      (fun j hj => by rw [getByte_congr hm6]; exact hhd5 j hj) (fun l hl => by rw [hm6]; exact hct5 l hl) hfr6
    obtain ⟨t, k8, hs8, hpc8, hx1, hx2, hr8, hmem8, hset, hclr⟩ := us_tail179 s hsp sig hsig V t7 hpc7 hinv7
    have hlt := hzero.mp hz
    cases hb : sig.getLsbD 22991
    · obtain ⟨hk8, hx10, hct8, hhd8, hn8, h179⟩ := hclr hb
      subst hk8
      have hall := (hs0.trans hs1).trans hs2 |>.trans hs5 |>.trans hs6 |>.trans hs7 |>.trans hs8
      refine ⟨t, US_STEPS, US_CYCLES, Steps.of_eq hall rfl rfl, le_rfl, le_rfl, hpc8, hregs t hx1 hx2 hr8,
        hmem8, ?_, ?_⟩
      · intro hnone
        exfalso
        unfold decodeSig at hnone
        rw [hb] at hnone
        simp only [Bool.false_eq_true, ↓reduceIte] at hnone
        rw [extract0_toNat, ← hV] at hnone
        cases hd : FracCodec.decodeChecked smallRadices V with
        | none => have := FracCodec.decodeChecked_eq_none.mp hd; omega
        | some ds => rw [hd] at hnone; simp at hnone
      · intro p hp
        obtain ⟨_, hwire, hctrs⟩ := decodeSig_wire hp
        obtain ⟨hwt, hsq⟩ := wireTop_wireOf hp
        refine ⟨rfl, rfl, hx10, fun i hi => ?_, ?_, fun l => ?_⟩
        · rw [narrNodeOf_topFillSig]
          by_cases h179' : i = 179
          · subst h179'; rw [if_pos rfl, hwt]; exact h179
          · rw [if_neg h179', hwire i (by unfold N_NARR at hi; omega)]
            exact hn8 i (by unfold N_NARR at hi; omega)
        · unfold SqAt; rw [hsq]; exact hhd8 178 (by norm_num)
        · rw [hct8 l.val (by have := l.isLt; unfold D_LAYERS at this; omega), hctrs l]
    · obtain ⟨hk8, hx10⟩ := hset hb
      subst hk8
      have hall := (hs0.trans hs1).trans hs2 |>.trans hs5 |>.trans hs6 |>.trans hs7 |>.trans hs8
      have hnone : decodeSig sig = none := decodeSig_padset hb
      refine ⟨t, 27952, 38590, Steps.of_eq hall rfl rfl, by unfold US_STEPS; norm_num,
        by unfold US_CYCLES; norm_num, hpc8, hregs t hx1 hx2 hr8, hmem8, fun _ => hx10, ?_⟩
      intro p hp; rw [hnone] at hp; cases hp
  · rw [if_neg hz] at hpc6
    obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hm8⟩ := us_ret_fail s hsp t6 hpc6 hfr6
    have hnone : decodeSig sig = none := decodeSig_big (by have := mt hzero.mpr hz; omega)
    have hall := (hs0.trans hs1).trans hs2 |>.trans hs5 |>.trans hs6 |>.trans hs8
    refine ⟨t, 16452, 27090, Steps.of_eq hall rfl rfl, by unfold US_STEPS; norm_num, by unfold US_CYCLES; norm_num,
      hpc8, hregs t hx1 hx2 hr8, hmemF t6 t hfr6 hm8, fun _ => hx10, ?_⟩
    intro p hp; rw [hnone] at hp; cases hp

/-- `unpackSig_spec` from the loader's byte view of the signature (`SigBytesAt`). -/
theorem unpackSig_spec_bytes (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBytesAt s sig) (ht : CtrRadixAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧
        NarrSigAt t (topFillSig p (wireTop (wireOf p))) ∧ SqAt t (wireOf p).sq ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) :=
  unpackSig_spec s hpc sig (SigBitsAt.of_bytes hsig) ht hsp

end ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
