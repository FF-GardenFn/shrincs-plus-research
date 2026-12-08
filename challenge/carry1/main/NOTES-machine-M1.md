Working notes from the build of the Carry1 decoder group and table initialization; kept for their technical detail.

# Carry1 machine package M1 (decoder group, `cinit`): exported statements

Files (overlay `carry1/main/lean/ShrincsGolfCandidate/Bgs4/Machine/`): `Base.lean`
(leader's copy + the six group aliases), `UnrankWots.lean` (donor port), `TablesAndCtrs.lean` (leader's copy +
`cinit`). Import graph: `Base` <- `UnrankWots` <- `TablesAndCtrs` (TablesAndCtrs imports UnrankWots; UnrankWots does
NOT import TablesAndCtrs). Importing `TablesAndCtrs` gives everything below.

The statements below are proved; the final section gives the build receipt and cycle bounds.

## Base.lean (`namespace ShrincsGolfCandidate.Bgs4.Machine.Base`)

`checkHwotsCarryCode`, `wotsBuildDpCode`, `divmod128_64Code`, `unrankHalf0Code`, `unrankHalf1Code`,
`wotsUnrankCode` (= `AutoLayout.SG_CODE_<routine>`), and `codeAt_<alias>_sign : CodeAt signImage
AutoLayout.SG_PC_<routine> <alias>Code`, `codeAt_<alias>_verify : CodeAt verifyImage AutoLayout.VR_PC_<routine>
<alias>Code` for the six. Built: `BUILD_EXIT=0`. Everything else in L's `Base.lean` is unchanged.

## UnrankWots.lean (`namespace ShrincsGolfCandidate.Bgs4.Machine.UnrankWots`)

Opens: `Bgs4`, `Bgs4.Codebook`, `Bgs4.Scheme` (for `step1Idx`), `Carry1`. The ideal names are the Carry1 ones:
`Carry1.unrankWots l r` (2 arguments; NOT the leader's `Codebook.unrankWots l x0 x1`), `Carry1.hwX`,
`Carry1.hwCap`, `Carry1.htDigitRadix`, `Carry1.decodePairC`.

```lean
/-- HT_PARAMS rank fields, written by `cinit`. -/
def HtRankParamsAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem (b + 32#64) = BitVec.ofNat 64 (N_HTX l) ∧
    s.getMem (b + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
    s.getMem (b + 48#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 72) ∧
    s.getMem (b + 56#64) = BitVec.ofNat 64 (WOTS_HIT_K * htDigitRadix l) ∧
    s.getMem (b + 112#64) = BitVec.ofNat 64 (htDigitRadix l)

def checkHwotsCarryClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def hwotsCarryOk (l : Nat) (ans : BitVec 256) : Prop :=
  hwX ans < WOTS_HIT_K * htDigitRadix l * N_HTX l          -- = Carry1.hwCap l (by unfolding)

theorem decodePairC_isSome_iff_ok (l : Nat) (ans : BitVec 256) :
    (decodePairC l ans).isSome = true ↔ hwotsCarryOk l ans

theorem checkHwotsCarry_spec {image : Image} {base : Word}
    (hcode : CodeAt image base checkHwotsCarryCode)
    (l : Nat) (hl : l < 4) (ans : BitVec 256) (s : MachineState)
    (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l)
    (hht : HtRankParamsAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ (if hwotsCarryOk l ans then 44 else 33) ∧
      c ≤ (if hwotsCarryOk l ans then 62 else 48) ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if hwotsCarryOk l ans then 1#64 else 0#64) ∧
      (hwotsCarryOk l ans →
        let rank := hwX ans % N_HTX l
        let carry := (hwX ans / N_HTX l) % htDigitRadix l
        t.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 carry ∧
        t.getReg .x13 = BitVec.ofNat 64 (rank / 2 ^ 64)) ∧
      RegsPreserved checkHwotsCarryClob s t ∧
      (∀ a, t.getMem a = s.getMem a)
```
(With `codeAt_checkHwotsCarry_sign` / `_verify` from `Base` as `hcode`. No `_sign`/`_verify` wrappers needed:
the statement is generic in the image.) On accept, `decodePairC l ans = some (Carry1.unrankWots l rank, carry)`
(`Carry1.decodePairC_eq_some_iff`).

Tables:
```lean
def wotsGrpH (g) := if g = 0 then 10 else 11;   wotsGrpW := 65 / 43;  wotsGrpB := 63 / 41
def wotsGrpV (g) := if g = 0 then 521 else 402; wotsGrpNHalf := 261 / 202; wotsGrpQMax := 524 / 404
def wotsGrpDpBase := 0x40000 / 0x50000; wotsGrpDpPad := 520 / 344; wotsGrpStride := 5120 / 4096
def wotsGrpPrefBase := 0x4e000 / 0x5c000; wotsGrpEnd := 0x4f060 / 0x5ccb0
def wotsGrpOfLayer (l : Nat) : Nat := if l < 2 then 0 else 1
def SpWotsOk (sp : Word) : Prop := 0x200000 ≤ sp.toNat ∧ sp.toNat ≤ SEL_LO ∧ sp.toNat % 8 = 0
def WotsDpZeroed (g : Nat) (s : MachineState) : Prop :=
  ∀ a : Word, wotsGrpDpBase g ≤ a.toNat → a.toNat < wotsGrpEnd g → a.toNat % 8 = 0 → s.getMem a = 0#64
def WotsDpTableAt (g : Nat) (s : MachineState) : Prop    -- dpCnt rows, zero pads, mitmPref half prefix
theorem WotsDpTableAt.of_getMem_eq, WotsDpTableAt.of_memEqOutside    -- frame lemmas (donor's)
def wotsBuildDpMaxCycles (g) := if g = 0 then 34955 else 28011
def wotsBuildDpMaxSteps (g)  := if g = 0 then 31997 else 25667
theorem wotsBuildDp_spec {image base} (hcode : CodeAt image base wotsBuildDpCode)
    (g : Nat) (hg : g < 2) (s) (hpc : s.pc = base) (ha0 : s.getReg .x10 = BitVec.ofNat 64 g)
    (hsp : SpWotsOk (s.getReg .x2)) (hzero : WotsDpZeroed g s) :
    ∃ k c t, k ≤ wotsBuildDpMaxSteps g ∧ c ≤ wotsBuildDpMaxCycles g ∧ Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ WotsDpTableAt g t ∧
      RegsPreserved wotsBuildDpClob s t ∧ MemEqOutside (wotsBuildDpMem g (s.getReg .x2)) s t
```
(Downstream code needs `wotsBuildDp_spec` only through `cinit_spec`.)

Unrank:
```lean
def wotsUnrankClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
def SpWotsUnrankOk (sp : Word) : Prop := 0x1f0040 ≤ sp.toNat ∧ sp.toNat ≤ SEL_LO ∧ sp.toNat % 8 = 0
def wotsUnrankMaxCycles (l : Nat) : Nat := if l < 2 then 4985 else 4192
theorem wotsUnrank_cycles_le_donor (l) : wotsUnrankMaxCycles l ≤ if l < 2 then 5200 else 4400

theorem wotsUnrank_spec_sign (l rank : Nat) (hl : l < 4) (hrank : rank < N_HTX l)
    (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_wots_unrank)
    (hdp : WotsDpTableAt (wotsGrpOfLayer l) s) (hsp : SpWotsUnrankOk (s.getReg .x2))
    (hmNlo : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 32#64) = BitVec.ofNat 64 (N_HTX l))
    (hmNhi : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64)) :
    ∃ steps cyc t,
      steps ≤ wotsUnrankMaxCycles l ∧
      cyc ≤ wotsUnrankMaxCycles l ∧
      Steps signImage s steps cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (step1Idx l (Carry1.unrankWots l rank)) ∧
      RegsPreserved wotsUnrankClob s t ∧
      MemEqOutside [(0x1300, 0x1318), ((s.getReg .x2).toNat - 96, (s.getReg .x2).toNat)] s t ∧
      (∀ i (hi : i < htL l),
        t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) =
          BitVec.ofNat 8 (Carry1.unrankWots l rank ⟨i, by have := htL_le_24 l; omega⟩).val)
-- wotsUnrank_spec_verify: the same with verifyImage and AutoLayout.VR_PC_wots_unrank.
-- wotsUnrank_spec: the same, generic in (image, base) with CodeAt of the four routines at base, base - 284,
-- base - 224, base - 144 (the donor's statement).
```
`hmNlo` / `hmNhi` are the first two conjuncts of `HtRankParamsAt s l hl`.

## TablesAndCtrs.lean (`namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs`)

Unchanged from L: `CCapTableAt`, `HtParamsTableAt` (the leader's 12 fields; true after `init_tables`, FALSE after
`cinit`: +32..+56 are overwritten), `initTablesClob`, `initTablesMem`, `initTables_spec`,
`testBit_add_mul_two_pow`, `testBit_of_lt_two_pow`.

New (`cinit` runs at word 1 of both programs, right after `init_tables`):
```lean
/-- The leader's HT_PARAMS fields cinit leaves untouched. -/
def HtParamsKeepAt (s : MachineState) : Prop :=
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
/-- HT_PARAMS after `cinit`; the invariant every later phase uses in place of `HtParamsTableAt`. -/
def HtParamsCarryAt (s : MachineState) : Prop := HtParamsKeepAt s ∧ UnrankWots.HtRankParamsAt s

theorem HtParamsTableAt.keep (h : HtParamsTableAt s) : HtParamsKeepAt s
theorem HtParamsKeepAt.of_frame (hu : HtParamsKeepAt u)
    (h : ∀ a : Word, 0x2c00 ≤ a.toNat → a.toNat < 0x2e00 →
      (∀ r ∈ cinitRankMem, a.toNat < r.1 ∨ r.2 ≤ a.toNat) → v.getMem a = u.getMem a) : HtParamsKeepAt v
theorem UnrankWots.HtRankParamsAt.of_frame (hu : HtRankParamsAt u)        -- dot notation works
    (h : ∀ a : Word, 0x2c00 ≤ a.toNat → a.toNat < 0x2e00 → v.getMem a = u.getMem a) : HtRankParamsAt v
theorem HtParamsCarryAt.of_frame (hu : HtParamsCarryAt u)
    (h : ∀ a : Word, 0x2c00 ≤ a.toNat → a.toNat < 0x2e00 → v.getMem a = u.getMem a) : HtParamsCarryAt v
theorem HtParamsCarryAt.of_memEqOutside (hu : HtParamsCarryAt u) (hm : MemEqOutside rs u v)
    (hdisj : ∀ r ∈ rs, r.2 ≤ 0x2c00 ∨ 0x2e00 ≤ r.1) : HtParamsCarryAt v
theorem CCapTableAt.of_frame (hu : CCapTableAt u)
    (h : ∀ a : Word, a.toNat = 0x1320 → v.getMem a = u.getMem a) : CCapTableAt v

def cinitRankMem : List (Nat × Nat) :=   -- the 8 rank-field ranges cinit's store block writes
  [(0x2c20, 0x2c40), (0x2c70, 0x2c78), (0x2ca0, 0x2cc0), (0x2cf0, 0x2cf8),
   (0x2d20, 0x2d40), (0x2d70, 0x2d78), (0x2da0, 0x2dc0), (0x2df0, 0x2df8)]
def cinitClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
/-- `bgs_build_dp`'s contract as `cinit` uses it (= CodebookHelpers' `bgsBuildDpClob` / `bgsBuildDpMem`). -/
def cinitBdpClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31]
def cinitBdpMem : List (Nat × Nat) := [(0x1400, 0x1600)]
def cinitMem (sp : Word) : List (Nat × Nat) :=
  [(0x1400, 0x1600), (0x2c00, 0x2e00), (0x40000, 0x4f060), (0x50000, 0x5ccb0), (sp.toNat - 64, sp.toNat)]
def SpCinitOk (sp : Word) : Prop := 0x200010 ≤ sp.toNat ∧ sp.toNat ≤ SEL_LO ∧ sp.toNat % 8 = 0
def CINIT_STEPS : Nat := 70 + wotsBuildDpMaxSteps 0 + wotsBuildDpMaxSteps 1     -- 57,734
def CINIT_CYCLES : Nat := 76 + wotsBuildDpMaxCycles 0 + wotsBuildDpMaxCycles 1  -- 63,042

theorem cinit_spec_sign (P : MachineState → Prop) (K C : Nat)
    (hbdp : ∀ s1 : MachineState, s1.pc = AutoLayout.SG_PC_bgs_build_dp → CCapTableAt s1 →
      ∃ (k c : Nat) (t : MachineState), k ≤ K ∧ c ≤ C ∧ Steps signImage s1 k c t ∧
        t.pc = s1.getReg .x1 &&& ~~~1#64 ∧ P t ∧
        RegsPreserved cinitBdpClob s1 t ∧ MemEqOutside cinitBdpMem s1 t)
    (hP : ∀ u v : MachineState, P u →
      (∀ a : Word, 0x1400 ≤ a.toNat → a.toNat < 0x1600 → v.getMem a = u.getMem a) → P v)
    (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_cinit)
    (hccap : CCapTableAt s) (hht : HtParamsTableAt s) (hsp : SpCinitOk (s.getReg .x2))
    (hz0 : WotsDpZeroed 0 s) (hz1 : WotsDpZeroed 1 s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ K + CINIT_STEPS ∧ c ≤ C + CINIT_CYCLES ∧
      Steps signImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      P t ∧ CCapTableAt t ∧ HtParamsCarryAt t ∧
      WotsDpTableAt 0 t ∧ WotsDpTableAt 1 t ∧
      RegsPreserved cinitClob s t ∧
      MemEqOutside (cinitMem (s.getReg .x2)) s t
-- cinit_spec_verify: the same with verifyImage, AutoLayout.VR_PC_bgs_build_dp, AutoLayout.VR_PC_cinit.
```
Use: `hbdp := fun s1 h1 h2 => bgsBuildDp_spec codeAt_bgsBuildDp_sign s1 h1 h2`, `P := BgsDpTableAt`, `K = C =
11103` (CodebookHelpers imports TablesAndCtrs, so `cinit_spec` cannot call `bgsBuildDp_spec` itself; the callee is
a hypothesis). `ra`, `sp`, `s0..s11`, `gp`, `tp` are preserved; the stack below `sp` is written down to `sp - 64`.

## Proof results

All three files compile, no `sorry`: `vmbuild.sh m-unrank ShrincsGolfCandidate.Bgs4.Machine.UnrankWots
ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs` -> `BUILD_EXIT=0 LOG=m-unrank-20261206T023342.log`
(UnrankWots alone: 348 s). `#print axioms` (end of `TablesAndCtrs.lean`) of `checkHwotsCarry_spec`,
`wotsBuildDp_spec`, `divmod128_64_spec`, `unrankHalf0_spec`, `unrankHalf1_spec`, `wotsUnrank_spec_sign`,
`wotsUnrank_spec_verify`, `initTables_spec`, `cinit_spec_sign`, `cinit_spec_verify`: `[propext, Classical.choice,
Quot.sound]` each.

Cycle bounds proved: check `≤ 62` accepted / `≤ 48` rejected (`≤ 44` / `≤ 33` steps); DP build `≤ 34,955` (g 0) /
`≤ 28,011` (g 1) cycles, `≤ 31,997` / `≤ 25,667` steps (the cycle bounds equal the measured, deterministic counts);
divide and half unranks as the donor's; full unrank `≤ 4,985` (layers 0, 1) / `≤ 4,192` (layers 2, 3) cycles and steps
(measured maxima 4,807 / 3,995; the donor's 5,200 / 4,400, `wotsUnrank_cycles_le_donor`); `cinit` `≤ K + 57,734`
steps and `≤ C + 63,042` cycles (with `bgs_build_dp`'s `K = C = 11,103`: `≤ 74,145`; measured 69,701).
