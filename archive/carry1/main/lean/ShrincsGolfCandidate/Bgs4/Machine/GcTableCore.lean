import ShrincsGolfCandidate.Bgs4.Machine.GcTable
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSkip

/-!
# Gate carry (`S = 2,881 B`): the top-table build proof, image-generic core (`GcTableCore.lean`)

Carry1 (`S = 2,874 B`): patched copy of the accepted 2,881-byte leader's file (the organizer's repository, Apache
License 2.0). The only change is the call site: sign word `30` is now `jal tsetup`, and `ttab` is called from
`tsetup` (sign word `1786`, pc `0x2be8`, `jal ra, ttab`, returning to `0x2bec`) with `sp = TT_SP = SEL_BASE - 16`
(`tsetup`'s frame); every `SEL_BASE` / `SEL_LO` of the leader's proof reads `TT_SP` / `TT_LO`, `0x1078` / `0x107c`
read `0x2be8` / `0x2bec`, and the three `HT_PARAMS[3]` fields `ttab` reads come in as `TtParamsAt` (the decoder
group's `cinit` rewrites other `HT_PARAMS` fields).

Port of ercument's (c681a42f) `GcTableProof.lean` onto the `9L5` machine, stated for any image carrying the code
(`TtCode image`: `ht_build_tree`'s layout, `hout_red`, `ttab` at `0x2918`, `gleaft` at `0x2a28`, `jal ttab` at
`0x1078`). `tableBuild_of hc` : the routine `ttab` lockstep-simulates `Scheme.topTableM`;
`GcTableProof.tableBuild_spec` instantiates it for `signImage`.

Costs (`htN 3 = 418`): `418` WOTS leaves (`55,022` steps / `314,022` cycles each, call overhead included), `94` pad
leaves (`722` / `2,022`), `510` merges (`80` / `220`), `+45`: `23,107,909 ≤ TTAB_STEPS`, `131,563,509 ≤ TTAB_CYCLES`.
Compressions: `418 · 941 + 94 · 7 + 510 = 394,506` (the keygen tree minus the root).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.GcTableProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolfCandidate.Bgs4.Machine.GcTable
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase (SkSeedAt)

set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ### 1. Code slices and symbolic blocks -/

abbrev TT : Word := 0x2918#64
abbrev GLB : Word := 0x2a28#64
abbrev pcT (k : Nat) : Word := TT + BitVec.ofNat 64 (4 * k)

/-- The code the table build runs on: `ht_build_tree` (its leaf body, climb exit and epilogue), `hout_red`, the
    `ttab` / `gleaft` stubs and the `jal ttab` hook at word `30`. Holds for `image` (`GcTableProof.ttCode_sign`). -/
structure TtCode (image : Image) : Prop where
  lay : HtBuildTreeLayout image AutoLayout.SG_PC_ht_build_tree AutoLayout.SG_PC_run_chain
    AutoLayout.SG_PC_write_sig_node AutoLayout.SG_PC_hout_red
  tt : CodeAt image TT ttLit
  gl : CodeAt image GLB glLit
  call : CodeAt image 0x2be8#64 [tsCallWord]

def ttB (i n : Nat) : List (BitVec 32) := (ttLit.drop i).take n

def ttBpro : List (BitVec 32) := ttB 0 11
def ttBl0 : List (BitVec 32) := ttB 11 1
def ttBl1 : List (BitVec 32) := ttB 13 2
def ttBst : List (BitVec 32) := ttB 15 9
def ttBpar : List (BitVec 32) := ttB 24 2
def ttBk8 : List (BitVec 32) := ttB 26 2
def ttBmg : List (BitVec 32) := ttB 28 29
def ttBinc : List (BitVec 32) := ttB 60 2
def ttBnext : List (BitVec 32) := ttB 62 3
def ttBex : List (BitVec 32) := ttB 65 2

shrincs_block ttSpro := symRun {} ttBpro 0x1000#64 16
shrincs_block ttSl0 := symRun {} ttBl0 0x1000#64 5
shrincs_block ttSl1 := symRun {} ttBl1 0x1000#64 6
shrincs_block ttSst := symRun {} ttBst 0x1000#64 13
shrincs_block ttSpar := symRun {} ttBpar 0x1000#64 6
shrincs_block ttSk8 := symRun {} ttBk8 0x1000#64 6
shrincs_block ttSmg := symRun {} ttBmg 0x1000#64 33
shrincs_block ttSinc := symRun {} ttBinc 0x1000#64 6
shrincs_block ttSnext := symRun {} ttBnext 0x1000#64 7
shrincs_block ttSex := symRun {} ttBex 0x1000#64 6
shrincs_block glS := symRun {} glLit 0x1000#64 13

theorem ttIpro : allPcIndep ttBpro = true := rfl
theorem ttIl0 : allPcIndep ttBl0 = true := rfl
theorem ttIl1 : allPcIndep ttBl1 = true := rfl
theorem ttIst : allPcIndep ttBst = true := rfl
theorem ttIpar : allPcIndep ttBpar = true := rfl
theorem ttIk8 : allPcIndep ttBk8 = true := rfl
theorem ttImg : allPcIndep ttBmg = true := rfl
theorem ttIinc : allPcIndep ttBinc = true := rfl
theorem ttInext : allPcIndep ttBnext = true := rfl
theorem ttIex : allPcIndep ttBex = true := rfl
theorem glI : allPcIndep glLit = true := rfl

theorem ttPpro : regFilePreserved [.x5, .x9, .x18, .x20, .x21, .x23, .x24, .x26, .x27] ttSpro.res.st.regs = true := by
  decide
theorem ttPl0 : regFilePreserved [.x22] ttSl0.res.st.regs = true := by decide
theorem ttPl1 : regFilePreserved [.x19, .x25] ttSl1.res.st.regs = true := by decide
theorem ttPst : regFilePreserved [.x5, .x6] ttSst.res.st.regs = true := by decide
theorem ttPpar : regFilePreserved [.x6] ttSpar.res.st.regs = true := by decide
theorem ttPk8 : regFilePreserved [.x6] ttSk8.res.st.regs = true := by decide
theorem ttPmg : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x25, .x28, .x29, .x30] ttSmg.res.st.regs = true := by
  decide
theorem ttPinc : regFilePreserved [.x19] ttSinc.res.st.regs = true := by decide
theorem ttPnext : regFilePreserved [.x5, .x23] ttSnext.res.st.regs = true := by decide
theorem ttPex : regFilePreserved [.x9, .x21] ttSex.res.st.regs = true := by decide
theorem glP : regFilePreserved [.x2, .x17, .x19] glS.res.st.regs = true := by decide

theorem ttMpro : ttSpro.res.st.mem = [] := rfl
theorem ttMl0 : ttSl0.res.st.mem = [] := rfl
theorem ttMl1 : ttSl1.res.st.mem = [] := rfl
theorem ttMpar : ttSpar.res.st.mem = [] := rfl
theorem ttMk8 : ttSk8.res.st.mem = [] := rfl
theorem ttMinc : ttSinc.res.st.mem = [] := rfl
theorem ttMnext : ttSnext.res.st.mem = [] := rfl
theorem ttMex : ttSex.res.st.mem = [] := rfl



/-! ### 2. Arithmetic on the table layout -/

theorem pow9_le {k : Nat} (hk : k < 9) : 2 ^ (9 - k) ≤ 512 := by
  calc 2 ^ (9 - k) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 512 := by norm_num

theorem tblW_toNat {k j o : Nat} (hk : k < 9) (hj : j < 2 ^ (9 - k)) (ho : o < 32) :
    (tblW k j o).toNat = 0x20000 + 32 * (2 ^ (9 - k) + j) + o := by
  have := pow9_le hk
  unfold tblW TBL_BASE
  rw [bv_ofNat_toNat_of_lt (by omega)]

theorem tblW_bounds {k j o : Nat} (hk : k < 9) (hj : j < 2 ^ (9 - k)) (ho : o < 32) :
    0x20000 ≤ (tblW k j o).toNat ∧ (tblW k j o).toNat < 0x28000 := by
  rw [tblW_toNat hk hj ho]; have := pow9_le hk; omega

theorem heap_inj {k j k' j' : Nat} (hk : k < 9) (hj : j < 2 ^ (9 - k)) (hk' : k' < 9)
    (hj' : j' < 2 ^ (9 - k')) (h : 2 ^ (9 - k) + j = 2 ^ (9 - k') + j') : k = k' ∧ j = j' := by
  have hkk : k = k' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h2 : 2 * 2 ^ (9 - k') ≤ 2 ^ (9 - k) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have h2 : 2 * 2 ^ (9 - k) ≤ 2 ^ (9 - k') := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  subst hkk; exact ⟨rfl, by omega⟩

theorem tblW_ne {k j k' j' o o' : Nat} (hk : k < 9) (hj : j < 2 ^ (9 - k)) (hk' : k' < 9)
    (hj' : j' < 2 ^ (9 - k')) (ho : o < 32) (ho' : o' < 32) (hne : ¬ (k = k' ∧ j = j' ∧ o = o')) :
    tblW k j o ≠ tblW k' j' o' := by
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [tblW_toNat hk hj ho, tblW_toNat hk' hj' ho'] at h
  have h1 : 2 ^ (9 - k) + j = 2 ^ (9 - k') + j' := by omega
  have h2 : o = o' := by omega
  obtain ⟨rfl, rfl⟩ := heap_inj hk hj hk' hj' h1
  exact hne ⟨rfl, rfl, h2⟩

theorem tblW_ne_slot {k j k' j' o o' : Nat} (hk : k < 9) (hj : j < 2 ^ (9 - k)) (hk' : k' < 9)
    (hj' : j' < 2 ^ (9 - k')) (ho : o < 32) (ho' : o' < 32) (hne : ¬ (k = k' ∧ j = j')) :
    tblW k j o ≠ tblW k' j' o' :=
  tblW_ne hk hj hk' hj' ho ho' (fun h => hne ⟨h.1, h.2.1⟩)

theorem tblW_ne_off {k j o o' : Nat} (hk : k < 9) (hj : j < 2 ^ (9 - k)) (ho : o < 32) (ho' : o' < 32)
    (hne : o ≠ o') : tblW k j o ≠ tblW k j o' :=
  tblW_ne hk hj hk hj ho ho' (fun h => hne h.2.2)

/-- Every node of the subtree below `(H, base)` is in range. -/
theorem sub_range {H base k j : Nat} (hk : k ≤ H) (hH : (base + 1) * 2 ^ H ≤ 512)
    (hj : j / 2 ^ (H - k) = base) : j < 2 ^ (9 - k) := by
  have hP : 2 ^ H ≤ 512 := le_trans (Nat.le_mul_of_pos_left (2 ^ H) (by omega)) hH
  have hH9 : H ≤ 9 := by
    by_contra h
    have : 2 ^ 10 ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h1 : j < 2 ^ (H - k) * (base + 1) := by
    have := Nat.lt_mul_div_succ j (Nat.two_pow_pos (H - k)); rw [hj] at this; exact this
  have e1 : 2 ^ (H - k) * 2 ^ k = 2 ^ H := by rw [← pow_add, Nat.sub_add_cancel hk]
  have e2 : 2 ^ (9 - k) * 2 ^ k = 512 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]; norm_num
  have h2 : 2 ^ (H - k) * (base + 1) * 2 ^ k ≤ 2 ^ (9 - k) * 2 ^ k := by
    rw [e2, show 2 ^ (H - k) * (base + 1) * 2 ^ k = (base + 1) * (2 ^ (H - k) * 2 ^ k) by ring, e1]
    exact hH
  exact lt_of_lt_of_le h1 (Nat.le_of_mul_le_mul_right h2 (Nat.two_pow_pos k))

/-! ### 3. Frame predicates -/

/-- Scratch written by the build (besides the table): `HBUF` (`7` leaf blocks), `HOUT`, `EBUF`, the odd-seed /
    child cells and the `48`-byte `gleaft` frame below `sp = TT_SP`. -/
def ttScr : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a80), (TT_LO - 48, TT_LO)]

/-- The whole footprint of the build: scratch plus `TBL`. -/
def ttFoot : List (Nat × Nat) := ttScr ++ [(0x20000, 0x28000)]

def OutScr (a : Word) : Prop := ∀ rng ∈ ttScr, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat

/-- `a` avoids the table slots of every node strictly below `(H, base)`. -/
def OffSub (H base : Nat) (a : Word) : Prop :=
  ∀ k j, k < H → j / 2 ^ (H - k) = base → j < 2 ^ (9 - k) →
    a ≠ tblW k j 0 ∧ a ≠ tblW k j 8 ∧ a ≠ tblW k j 16

/-- A subtree run writes only scratch and the slots of the nodes strictly below its root. -/
def SubFrame (H base : Nat) (u t : MachineState) : Prop :=
  ∀ a, OutScr a → OffSub H base a → t.getMem a = u.getMem a

/-- Table slot `(k, j)` holds `merkleNodeOf v`. -/
def TEnt (u : MachineState) (k j : Nat) (v : BitVec 256) : Prop :=
  u.getMem (tblW k j 0) = nodeLo0 (merkleNodeOf v) ∧ u.getMem (tblW k j 8) = nodeLo1 (merkleNodeOf v) ∧
  u.getMem (tblW k j 16) = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf v))

/-- `a4..a6` hold `merkleNodeOf v`. -/
def RegOut (u : MachineState) (v : BitVec 256) : Prop :=
  u.getReg .x14 = nodeLo0 (merkleNodeOf v) ∧ u.getReg .x15 = nodeLo1 (merkleNodeOf v) ∧
  u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf v))

theorem tblW_outScr {k j o : Nat} (hk : k < 9) (hj : j < 2 ^ (9 - k)) (ho : o < 32) :
    OutScr (tblW k j o) := by
  have := tblW_bounds hk hj ho
  intro rng hr
  simp only [ttScr, TT_LO, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega

theorem offSub_of_lt {H base : Nat} (hH : H ≤ 9) {a : Word} (ha : a.toNat < 0x20000) : OffSub H base a := by
  intro k j hk _ hj
  have hb0 := (tblW_bounds (o := 0) (by omega) hj (by norm_num)).1
  have hb8 := (tblW_bounds (o := 8) (by omega) hj (by norm_num)).1
  have hb16 := (tblW_bounds (o := 16) (by omega) hj (by norm_num)).1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> omega

theorem TEnt.of_mem {u t : MachineState} {k j : Nat} {v : BitVec 256} (h : TEnt u k j v)
    (h0 : t.getMem (tblW k j 0) = u.getMem (tblW k j 0)) (h8 : t.getMem (tblW k j 8) = u.getMem (tblW k j 8))
    (h16 : t.getMem (tblW k j 16) = u.getMem (tblW k j 16)) : TEnt t k j v :=
  ⟨h0.trans h.1, h8.trans h.2.1, h16.trans h.2.2⟩

theorem memEq_outScr {R : List (Nat × Nat)} {u t : MachineState} (h : MemEqOutside R u t)
    (hR : ∀ r ∈ R, ∃ r' ∈ ttScr, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2) {a : Word} (ha : OutScr a) :
    t.getMem a = u.getMem a :=
  h a (fun r hr => by obtain ⟨r', hr', h1, h2⟩ := hR r hr; rcases ha r' hr' with h3 | h3 <;> omega)

theorem outScr_lt {a : Word} (ha : a.toNat < 0x1000) : OutScr a := by
  intro rng hr
  simp only [ttScr, TT_LO, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega

theorem outScr_htN : OutScr (htNAddr 3) := by
  intro rng hr
  rw [htNAddr_toNat 3 (by norm_num)]
  simp only [ttScr, TT_LO, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega

/-! ### 4. The loop environment -/

/-- Registers / cells the build only reads (`s0` = the state at `jal ttab`). -/
structure TtEnv (skSeed : BitVec 128) (s0 u : MachineState) : Prop where
  r2 : u.getReg .x2 = TT_SP
  r8 : u.getReg .x8 = s0.getReg .x8
  r9 : u.getReg .x9 = BitVec.ofNat 64 3
  r18 : u.getReg .x18 = BitVec.ofNat 64 0
  r20 : u.getReg .x20 = targetLeafWord none
  r21 : u.getReg .x21 = s0.getReg .x9
  r24 : u.getReg .x24 = 0x2bec#64
  r26 : u.getReg .x26 = BitVec.ofNat 64 (htL 3)
  r27 : u.getReg .x27 = BitVec.ofNat 64 (htW 3 - 1)
  sk0 : u.getMem 16#64 = skSeed.extractLsb' 0 64
  sk1 : u.getMem 24#64 = skSeed.extractLsb' 64 64
  hN : u.getMem (htNAddr 3) = BitVec.ofNat 64 (htN 3)

def envRegs : List Reg := [.x2, .x8, .x9, .x18, .x20, .x21, .x24, .x26, .x27]

theorem TtEnv.of {skSeed : BitVec 128} {s0 u t : MachineState} (h : TtEnv skSeed s0 u)
    {clob : List Reg} (hr : RegsPreserved clob u t) (hc : ∀ r ∈ envRegs, r ∉ clob)
    (hm : ∀ a : Word, a.toNat < 0x20000 → OutScr a → t.getMem a = u.getMem a) : TtEnv skSeed s0 t where
  r2 := (hr .x2 (hc .x2 (by simp [envRegs]))).trans h.r2
  r8 := (hr .x8 (hc .x8 (by simp [envRegs]))).trans h.r8
  r9 := (hr .x9 (hc .x9 (by simp [envRegs]))).trans h.r9
  r18 := (hr .x18 (hc .x18 (by simp [envRegs]))).trans h.r18
  r20 := (hr .x20 (hc .x20 (by simp [envRegs]))).trans h.r20
  r21 := (hr .x21 (hc .x21 (by simp [envRegs]))).trans h.r21
  r24 := (hr .x24 (hc .x24 (by simp [envRegs]))).trans h.r24
  r26 := (hr .x26 (hc .x26 (by simp [envRegs]))).trans h.r26
  r27 := (hr .x27 (hc .x27 (by simp [envRegs]))).trans h.r27
  sk0 := (hm 16#64 (by decide) (outScr_lt (by decide))).trans h.sk0
  sk1 := (hm 24#64 (by decide) (outScr_lt (by decide))).trans h.sk1
  hN := (hm (htNAddr 3) (by rw [htNAddr_toNat 3 (by norm_num)]; norm_num) outScr_htN).trans h.hN

/-! ### 5. Cost bounds -/

def leafSteps (i : Nat) : Nat := (if i < htN 3 then 55000 else 700) + 22
def leafCyc (i : Nat) : Nat := (if i < htN 3 then 314000 else 2000) + 22
def MG_STEPS : Nat := 80
def MG_CYC : Nat := 220

/-- Steps of the height-`H` subtree at `base` (same recursion as `topTblM`). -/
def ttSteps : Nat → Nat → Nat
  | 0, b => leafSteps b
  | H + 1, b => ttSteps H (2 * b) + ttSteps H (2 * b + 1) + MG_STEPS

/-- Cycles of the height-`H` subtree at `base`. -/
def ttCyc : Nat → Nat → Nat
  | 0, b => leafCyc b
  | H + 1, b => ttCyc H (2 * b) + ttCyc H (2 * b + 1) + MG_CYC

def TTAB_STEPS : Nat := 23110000
def TTAB_CYCLES : Nat := 131570000

theorem ttab_steps_le : ttSteps 8 0 + ttSteps 8 1 + 45 ≤ TTAB_STEPS := by decide
theorem ttab_cycles_le : ttCyc 8 0 + ttCyc 8 1 + 45 ≤ TTAB_CYCLES := by decide


/-! ### 6. More frame helpers -/

theorem ne_tblW_of_out {a : Word} (ha : a.toNat < 0x20000 ∨ 0x28000 ≤ a.toNat) {k j o : Nat} (hk : k < 9)
    (hj : j < 2 ^ (9 - k)) (ho : o < 32) : a ≠ tblW k j o := fun h => by
  have := tblW_bounds hk hj ho; rw [← h] at this; omega

theorem offSub_of_out {H base : Nat} (hH : H ≤ 9) {a : Word} (ha : a.toNat < 0x20000 ∨ 0x28000 ≤ a.toNat) :
    OffSub H base a := fun k j hk _ hj =>
  ⟨ne_tblW_of_out ha (by omega) hj (by norm_num), ne_tblW_of_out ha (by omega) hj (by norm_num),
    ne_tblW_of_out ha (by omega) hj (by norm_num)⟩

theorem SubFrame.slot {H b : Nat} {u t : MachineState} (hf : SubFrame H b u t) (hH : H ≤ 9) {k j o : Nat}
    (hk : k < 9) (hj : j < 2 ^ (9 - k)) (ho : o < 32)
    (hnot : ∀ k' j', k' < H → j' / 2 ^ (H - k') = b → ¬ (k = k' ∧ j = j')) :
    t.getMem (tblW k j o) = u.getMem (tblW k j o) := by
  apply hf _ (tblW_outScr hk hj ho)
  intro k' j' hk' hj'b hj'r
  have hk'9 : k' < 9 := by omega
  exact ⟨tblW_ne_slot hk hj hk'9 hj'r ho (by norm_num) (hnot k' j' hk' hj'b),
    tblW_ne_slot hk hj hk'9 hj'r ho (by norm_num) (hnot k' j' hk' hj'b),
    tblW_ne_slot hk hj hk'9 hj'r ho (by norm_num) (hnot k' j' hk' hj'b)⟩

theorem TEnt.of_eq {u t : MachineState} {k j : Nat} {v : BitVec 256} (h : TEnt u k j v)
    (hm : ∀ a, t.getMem a = u.getMem a) : TEnt t k j v :=
  h.of_mem (hm _) (hm _) (hm _)

theorem TEnt.of_sub {H b : Nat} {u t : MachineState} {k j : Nat} {v : BitVec 256} (h : TEnt u k j v)
    (hf : SubFrame H b u t) (hH : H ≤ 9) (hk : k < 9) (hj : j < 2 ^ (9 - k))
    (hnot : ∀ k' j', k' < H → j' / 2 ^ (H - k') = b → ¬ (k = k' ∧ j = j')) : TEnt t k j v :=
  h.of_mem (hf.slot hH hk hj (by norm_num) hnot) (hf.slot hH hk hj (by norm_num) hnot)
    (hf.slot hH hk hj (by norm_num) hnot)

theorem TEnt.of_st {u t : MachineState} {k j k' j' : Nat} {v : BitVec 256} (h : TEnt u k j v)
    (hfr : ∀ a, a ≠ tblW k' j' 0 → a ≠ tblW k' j' 8 → a ≠ tblW k' j' 16 → t.getMem a = u.getMem a)
    (hk : k < 9) (hj : j < 2 ^ (9 - k)) (hk' : k' < 9) (hj' : j' < 2 ^ (9 - k')) (hne : ¬ (k = k' ∧ j = j')) :
    TEnt t k j v := by
  refine h.of_mem ?_ ?_ ?_ <;>
    exact hfr _ (tblW_ne_slot hk hj hk' hj' (by norm_num) (by norm_num) hne)
      (tblW_ne_slot hk hj hk' hj' (by norm_num) (by norm_num) hne)
      (tblW_ne_slot hk hj hk' hj' (by norm_num) (by norm_num) hne)

theorem TEnt.of_scr {R : List (Nat × Nat)} {u t : MachineState} {k j : Nat} {v : BitVec 256} (h : TEnt u k j v)
    (hm : MemEqOutside R u t) (hR : ∀ r ∈ R, ∃ r' ∈ ttScr, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2) (hk : k < 9)
    (hj : j < 2 ^ (9 - k)) : TEnt t k j v :=
  h.of_mem (memEq_outScr hm hR (tblW_outScr hk hj (by norm_num))) (memEq_outScr hm hR (tblW_outScr hk hj (by norm_num)))
    (memEq_outScr hm hR (tblW_outScr hk hj (by norm_num)))

theorem TEnt.of_store {u t : MachineState} {k j : Nat} {v : BitVec 256} (hR : RegOut u v)
    (h0 : t.getMem (tblW k j 0) = u.getReg .x14) (h8 : t.getMem (tblW k j 8) = u.getReg .x15)
    (h16 : t.getMem (tblW k j 16) = u.getReg .x16) : TEnt t k j v :=
  ⟨h0.trans hR.1, h8.trans hR.2.1, h16.trans hR.2.2⟩

theorem RegOut.of_regs {u t : MachineState} {v : BitVec 256} (h : RegOut u v) {clob : List Reg}
    (hr : RegsPreserved clob u t) (h14 : .x14 ∉ clob) (h15 : .x15 ∉ clob) (h16 : .x16 ∉ clob) : RegOut t v :=
  ⟨(hr .x14 h14).trans h.1, (hr .x15 h15).trans h.2.1, (hr .x16 h16).trans h.2.2⟩

theorem mgR_sub : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
    ∃ r' ∈ ttScr, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [ttScr], le_rfl, by norm_num⟩
  · exact ⟨(0x1200, 0x1220), by simp [ttScr], le_rfl, le_rfl⟩

/-! ### 7. Component step lemmas -/

/-! ### C1: the leaf call (`ttleaf` → `gleaft` → `hbt_leaf_loop` → … → `ttst`) -/

theorem bv_ofNat_toNat_self (x : Word) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem memEq_mono {R1 R2 : List (Nat × Nat)} {u t : MachineState} (h : MemEqOutside R1 u t)
    (hsub : ∀ r ∈ R1, ∃ r' ∈ R2, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2) : MemEqOutside R2 u t :=
  fun a ha => h a (fun r hr => by obtain ⟨r', hr', h1, h2⟩ := hsub r hr; rcases ha r' hr' with h3 | h3 <;> omega)

theorem memEq_of_high_narr {R : List (Nat × Nat)} {W : Nat → Prop} {u t : MachineState}
    (hh : HighMemEqOutside R u t) (hn : NarrEqExcept W u t) (hW : ∀ j, ¬ W j) : MemEqOutside R u t := by
  intro a ha
  by_cases hna : 0x3000 ≤ a.toNat ∧ a.toNat < 0x46c0
  · exact hn a hna.1 hna.2 (fun j hj => absurd hj (hW j))
  · exact hh a (by omega) ha

theorem memEq_trans {R : List (Nat × Nat)} {u v t : MachineState} (h1 : MemEqOutside R u v)
    (h2 : MemEqOutside R v t) : MemEqOutside R u t := fun a ha => (h2 a ha).trans (h1 a ha)

/-- What the leaf body may write (as `hbtLeaf_spec` states it, `sp = TT_SP`). -/
def leafR : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10), (TT_SP.toNat - 8, TT_SP.toNat)]

theorem leafR_sub : ∀ r ∈ leafR, ∃ r' ∈ ttScr, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr
  simp only [leafR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [ttScr], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [ttScr], le_rfl, le_rfl⟩
  · exact ⟨(0x2800, 0x2980), by simp [ttScr], le_rfl, le_rfl⟩
  · exact ⟨(0x2a00, 0x2a80), by simp [ttScr], le_rfl, by norm_num⟩
  · exact ⟨(TT_LO - 48, TT_LO), by simp [ttScr], by decide, by decide⟩

/-- The entry conditions of the `hbt` leaf body at `rel 10`. -/
structure LeafIn (skSeed : BitVec 128) (i : Nat) (u : MachineState) : Prop where
  pc : u.pc = AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 10)
  r2 : u.getReg .x2 = TT_SP - 48#64
  r9 : u.getReg .x9 = BitVec.ofNat 64 3
  r18 : u.getReg .x18 = BitVec.ofNat 64 0
  r20 : u.getReg .x20 = targetLeafWord none
  r22 : u.getReg .x22 = BitVec.ofNat 64 i
  r26 : u.getReg .x26 = BitVec.ofNat 64 (htL 3)
  r27 : u.getReg .x27 = BitVec.ofNat 64 (htW 3 - 1)
  r17 : u.getReg .x17 = 1#64
  sk0 : u.getMem 16#64 = skSeed.extractLsb' 0 64
  sk1 : u.getMem 24#64 = skSeed.extractLsb' 64 64
  hN : u.getMem (htNAddr 3) = BitVec.ofNat 64 (htN 3)

theorem gl_rd (u : MachineState) (pc : Word) (c : Word) (e : E)
    (h : readMem {} ⟨some (.reg .x2), c⟩ glS.res.st.mem = some (e, [])) :
    (glS.res.st.toState u pc).getMem (u.getReg .x2 + c) = e.eval u :=
  readMem_sound h u (fun o ho => by simp at ho)

/-- `rel 11` (`s6 = s7`), `jal gleaft`, and the `gleaft` prologue: the `hbt` leaf body is entered at `rel 10`. -/
theorem leafHead_spec {image : Image} (hc : TtCode image) (u : MachineState) (hpc : u.pc = pcT 11) (h2 : u.getReg .x2 = TT_SP) (i : Nat)
    (h23 : u.getReg .x23 = BitVec.ofNat 64 i) :
    ∃ u3, Steps image u 11 11 u3 ∧ u3.pc = AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 10) ∧
      u3.getReg .x2 = TT_SP - 48#64 ∧ u3.getReg .x17 = 1#64 ∧ u3.getReg .x19 = BitVec.ofNat 64 0 ∧
      u3.getReg .x22 = BitVec.ofNat 64 i ∧
      u3.getMem (TT_SP - 48#64) = pcT 13 ∧ u3.getMem (TT_SP - 48#64 + 16#64) = BitVec.ofNat 64 i ∧
      u3.getMem (TT_SP - 48#64 + 24#64) = u.getReg .x24 ∧
      RegsPreserved [.x1, .x2, .x17, .x19, .x22] u u3 ∧ MemEqOutside [(TT_LO - 48, TT_LO)] u u3 := by
  -- `rel 11`: `addi s6, s7, 0`
  have hs1 := symRun_reloc ttSl0 ttIl0 (CodeAt.sub hc.tt 11 1 (by decide)) u hpc trivial
  generalize hu1 : ttSl0.res.st.toState u (ttSl0.res.pc.eval u + (pcT 11 - 0x1000#64)) = u1 at hs1
  have h1pc : u1.pc = pcT 12 := by rw [← hu1]; simp only [SymState.toState_pc, ttSl0.res, E.eval]; decide
  have h1r : RegsPreserved [.x22] u u1 := by rw [← hu1]; exact SymState.regsPreserved ttPl0 u _
  have h1m : ∀ a, u1.getMem a = u.getMem a := by rw [← hu1]; exact SymState.memEq_of_nil ttMl0 u _
  have h1_22 : u1.getReg .x22 = BitVec.ofNat 64 i := by
    rw [← hu1]; simp only [SymState.toState_getReg, ttSl0.res, RegFile.get, E.eval, h23]
  -- `rel 12`: `jal ra, gleaft`
  have hj := jal_step_of_word (retPc := pcT 13) (target := GLB) (CodeAt.fetch_at hc.tt 12 _ rfl u1 h1pc) rfl
    h1pc (by decide) (by decide)
  generalize hu2 : (u1.setReg .x1 (pcT 13)).setPC GLB = u2 at hj
  have h2pc : u2.pc = GLB := by rw [← hu2]; rfl
  have h2r : ∀ r, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
    rw [← hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne u1 .x1 r _ (Ne.symm hr)]
  have h2_1 : u2.getReg .x1 = pcT 13 := by
    rw [← hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have h2m : ∀ a, u2.getMem a = u1.getMem a := fun a => by
    rw [← hu2, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have h2_2 : u2.getReg .x2 = TT_SP := by rw [h2r .x2 (by decide), h1r .x2 (by decide), h2]
  have h2_22 : u2.getReg .x22 = BitVec.ofNat 64 i := by rw [h2r .x22 (by decide), h1_22]
  have h2_23 : u2.getReg .x23 = BitVec.ofNat 64 i := by rw [h2r .x23 (by decide), h1r .x23 (by decide), h23]
  have h2_24 : u2.getReg .x24 = u.getReg .x24 := by rw [h2r .x24 (by decide), h1r .x24 (by decide)]
  -- `gleaft`: push `ra, s6..s9`, `a7 = 1`, `s3 = 0`, `j hbt_leaf_loop`
  have hobl : glS.res.obligs u2 := by
    simp only [Result.obligs, glS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2_2]
    decide
  have hs3 := symRun_reloc glS glI hc.gl u2 h2pc hobl
  generalize hu3 : glS.res.st.toState u2 (glS.res.pc.eval u2 + (GLB - 0x1000#64)) = u3 at hs3
  have h3r : RegsPreserved [.x2, .x17, .x19] u2 u3 := by rw [← hu3]; exact SymState.regsPreserved glP u2 _
  refine ⟨u3, Steps.of_eq ((hs1.trans hj).trans hs3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hu3]; simp only [SymState.toState_pc, glS.res, E.eval]; decide
  · rw [← hu3]; simp only [SymState.toState_getReg, glS.res, RegFile.get, E.eval, BinOp.eval, h2_2]; decide
  · rw [← hu3]; simp only [SymState.toState_getReg, glS.res, RegFile.get, E.eval]
  · rw [← hu3]; simp only [SymState.toState_getReg, glS.res, RegFile.get, E.eval] <;> rfl
  · rw [h3r .x22 (by decide), h2_22]
  · rw [← hu3, show TT_SP - 48#64 = u2.getReg .x2 + 18446744073709551568#64 by rw [h2_2]; decide,
      gl_rd u2 _ 18446744073709551568#64 _ rfl]
    exact h2_1
  · rw [← hu3, show TT_SP - 48#64 + 16#64 = u2.getReg .x2 + 18446744073709551584#64 by rw [h2_2]; decide,
      gl_rd u2 _ 18446744073709551584#64 _ rfl]
    exact h2_23
  · rw [← hu3, show TT_SP - 48#64 + 24#64 = u2.getReg .x2 + 18446744073709551592#64 by rw [h2_2]; decide,
      gl_rd u2 _ 18446744073709551592#64 _ rfl]
    exact h2_24
  · intro r hr
    rw [h3r r (fun h => hr (by simp at h ⊢; tauto)), h2r r (fun h => hr (by simp [h])),
      h1r r (fun h => hr (by simp at h ⊢; tauto))]
  · intro a ha
    have hfr : MemEqOutside [(TT_LO - 48, TT_LO)] u2 u3 := by
      rw [← hu3]
      apply SymState.memEqOutside u2 _
      intro kv hkv b hb
      have h1 := hb (TT_LO - 48, TT_LO) (by simp)
      simp only [glS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Addr.eval, E.eval, h2_2]; intro heq; rw [heq] at h1; revert h1; decide)
    rw [hfr a ha, h2m a, h1m a]

/-- Leaf tail: `rel 152` (`blt s4, zero`), `rel 159` (`hbtTreeDone`, height `0`), the epilogue back to `ttab`,
    and `rel 13..14` (`s9 = s7`, `s3 = 0`), arriving at `ttst`. -/
theorem leafTail_spec {image : Image} (hc : TtCode image) (u4 : MachineState)
    (hpc : u4.pc = AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 152))
    (h2 : u4.getReg .x2 = TT_SP - 48#64) (h19 : u4.getReg .x19 = BitVec.ofNat 64 0)
    (h20 : u4.getReg .x20 = targetLeafWord none) (h24 : u4.getReg .x24 = 0#64)
    (hret : u4.getMem (TT_SP - 48#64) = pcT 13) :
    ∃ u8, Steps image u4 11 11 u8 ∧ u8.pc = pcT 15 ∧ u8.getReg .x2 = TT_SP ∧
      u8.getReg .x19 = BitVec.ofNat 64 0 ∧
      u8.getReg .x23 = u4.getMem (TT_SP - 48#64 + 16#64) ∧ u8.getReg .x25 = u4.getMem (TT_SP - 48#64 + 16#64) ∧
      u8.getReg .x24 = u4.getMem (TT_SP - 48#64 + 24#64) ∧
      RegsPreserved [.x1, .x2, .x19, .x22, .x23, .x24, .x25] u4 u8 ∧ (∀ a, u8.getMem a = u4.getMem a) := by
  have lay := hc.lay
  have hst5 := symRun_reloc hbtSymClimb0 hbtIndepClimb0 (lay.seg5_sub 6 1 (by decide)) u4 (by rw [hpc]) trivial
  generalize hu5 : hbtSymClimb0.res.st.toState u4 (hbtSymClimb0.res.pc.eval u4 +
    (AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * (146 + 6)) - 0x1000#64)) = u5 at hst5
  have h5r : RegsPreserved [] u4 u5 := by rw [← hu5]; exact SymState.regsPreserved hbtPresClimb0 u4 _
  have h5m : ∀ a, u5.getMem a = u4.getMem a := by rw [← hu5]; exact SymState.memEq_of_nil hbtMemNilClimb0 u4 _
  have h5pc : u5.pc = AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 159) := by
    rw [← hu5]
    simp only [SymState.toState_pc, hbtSymClimb0.res, E.eval, CmpOp.eval, h20, targetLeafWord,
      show BitVec.slt 0xffffffffffffffff#64 0#64 = true by decide, ↓reduceIte]
    exact bv_reloc_idx _ (146 + 6) 7
  obtain ⟨u6, hst6, h6pc, h6r, h6m⟩ := hbtTreeDone_spec lay 0 u5 h5pc
    (by rw [h5r .x19 (by simp), h19]) (by rw [h5r .x24 (by simp), h24])
  obtain ⟨u7, hst7, h7pc, h7_1, h7_2, h7_22, h7_23, h7_24, h7_25, h7r, h7m⟩ :=
    hbtEpilogue_spec lay TT_SP (by decide) (by decide) (by decide) u6 h6pc
      (by rw [h6r .x2 (by simp), h5r .x2 (by simp), h2])
  have h7pc' : u7.pc = pcT 13 := by
    rw [h7pc, h6m, h5m, hret]; decide
  have hst8 := symRun_reloc ttSl1 ttIl1 (CodeAt.sub hc.tt 13 2 (by decide)) u7 h7pc' trivial
  generalize hu8 : ttSl1.res.st.toState u7 (ttSl1.res.pc.eval u7 + (pcT 13 - 0x1000#64)) = u8 at hst8
  have h8r : RegsPreserved [.x19, .x25] u7 u8 := by rw [← hu8]; exact SymState.regsPreserved ttPl1 u7 _
  have h8m : ∀ a, u8.getMem a = u7.getMem a := by rw [← hu8]; exact SymState.memEq_of_nil ttMl1 u7 _
  have hm : ∀ a, u7.getMem a = u4.getMem a := fun a => by rw [h7m, h6m, h5m]
  refine ⟨u8, Steps.of_eq (((hst5.trans hst6).trans hst7).trans hst8) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hu8]; simp only [SymState.toState_pc, ttSl1.res, E.eval]; decide
  · rw [h8r .x2 (by decide), h7_2]
  · rw [← hu8]; simp only [SymState.toState_getReg, ttSl1.res, RegFile.get, E.eval] <;> rfl
  · rw [h8r .x23 (by decide), h7_23, h6m, h5m]
  · rw [← hu8]; simp only [SymState.toState_getReg, ttSl1.res, RegFile.get, E.eval]; rw [h7_23, h6m, h5m]
  · rw [h8r .x24 (by decide), h7_24, h6m, h5m]
  · intro r hr
    have h1 : r ∉ [.x19, .x25] := fun h => hr (by simp at h ⊢; tauto)
    have h2' : r ∉ [.x1, .x2, .x22, .x23, .x24, .x25] := fun h => hr (by simp at h ⊢; tauto)
    rw [h8r r h1, h7r r h2', h6r r (by simp), h5r r (by simp)]
  · intro a; rw [h8m, hm]

theorem leafCall_of {image : Image} (hc : TtCode image) {β : Type} (skSeed : BitVec 128) (s0 : MachineState) (i : Nat)
    (L : OracleComp HashSpec β) (nodeOf : β → BitVec 256) (ms mc : Nat)
    (hL : ∀ u3, LeafIn skSeed i u3 → SimRun image u3 L ms (fun t r c =>
      t.pc = AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 152) ∧ RegOut t (nodeOf r) ∧
      t.getReg .x24 = 0#64 ∧ RegsPreserved hbtBodyClob u3 t ∧ MemEqOutside leafR u3 t ∧
      c.steps ≤ ms ∧ c.cycles ≤ mc))
    (u : MachineState) (hpc : u.pc = pcT 11) (henv : TtEnv skSeed s0 u)
    (h23 : u.getReg .x23 = BitVec.ofNat 64 i) :
    SimRun image u (L >>= fun r => pure (nodeOf r, fun _ _ => nodeOf r)) (11 + (ms + 11))
      (fun t res c => t.pc = pcT 15 ∧ TtEnv skSeed s0 t ∧
        t.getReg .x19 = BitVec.ofNat 64 0 ∧ t.getReg .x23 = BitVec.ofNat 64 i ∧
        t.getReg .x25 = BitVec.ofNat 64 i ∧ RegOut t res.1 ∧ res.2 0 i = res.1 ∧
        MemEqOutside ttScr u t ∧ c.steps ≤ ms + 22 ∧ c.cycles ≤ mc + 22) := by
  obtain ⟨u3, hs3, h3pc, h3_2, h3_17, h3_19, h3_22, h3m0, h3m16, h3m24, h3r, h3m⟩ :=
    leafHead_spec hc u hpc henv.r2 i h23
  have hmFr : ∀ a : Word, a.toNat < TT_LO - 48 → u3.getMem a = u.getMem a := fun a ha =>
    h3m a (fun r hr => by simp at hr; rw [hr]; left; exact ha)
  have hin : LeafIn skSeed i u3 :=
    { pc := h3pc, r2 := h3_2,
      r9 := by rw [h3r .x9 (by decide), henv.r9],
      r18 := by rw [h3r .x18 (by decide), henv.r18],
      r20 := by rw [h3r .x20 (by decide), henv.r20],
      r22 := h3_22,
      r26 := by rw [h3r .x26 (by decide), henv.r26],
      r27 := by rw [h3r .x27 (by decide), henv.r27],
      r17 := h3_17,
      sk0 := by rw [hmFr 16#64 (by decide), henv.sk0],
      sk1 := by rw [hmFr 24#64 (by decide), henv.sk1],
      hN := by rw [hmFr (htNAddr 3) (by rw [htNAddr_toNat 3 (by norm_num)]; decide), henv.hN] }
  refine (SimRun.steps_then hs3 (SimRun.bind (m₂ := 11)
    (P₂ := fun _ _ _ t (res : BitVec 256 × (Nat → Nat → BitVec 256)) c =>
      t.pc = pcT 15 ∧ TtEnv skSeed s0 t ∧ t.getReg .x19 = BitVec.ofNat 64 0 ∧
      t.getReg .x23 = BitVec.ofNat 64 i ∧ t.getReg .x25 = BitVec.ofNat 64 i ∧ RegOut t res.1 ∧
      res.2 0 i = res.1 ∧ MemEqOutside ttScr u t ∧ c.steps ≤ 11 ∧ c.cycles ≤ 11)
    (hL u3 hin) (fun u4 r c4 hp4 _ => ?cont))).conseq (by omega) ?himp
  case himp =>
    rintro t res c ⟨c', ⟨u4, r, c4, c8, ⟨_, _, _, _, _, hc4s, hc4c⟩, _,
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, hc8s, hc8c⟩, _, rfl⟩, _, rfl⟩ _
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
  case cont =>
  obtain ⟨h4pc, h4out, h4_24, h4r, h4m, h4cs, h4cc⟩ := hp4
  have hout : ∀ a : Word, (∀ rng ∈ leafR, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → u4.getMem a = u3.getMem a :=
    fun a ha => h4m a ha
  have hm0 : u4.getMem (TT_SP - 48#64) = u3.getMem (TT_SP - 48#64) := hout _ (by
    intro r hr; simp only [leafR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
  have hm16 : u4.getMem (TT_SP - 48#64 + 16#64) = u3.getMem (TT_SP - 48#64 + 16#64) := hout _ (by
    intro r hr; simp only [leafR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
  have hm24 : u4.getMem (TT_SP - 48#64 + 24#64) = u3.getMem (TT_SP - 48#64 + 24#64) := hout _ (by
    intro r hr; simp only [leafR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
  have hlo : ∀ a : Word, a.toNat < 0x1000 → u4.getMem a = u.getMem a := fun a ha => by
    rw [hout a (by
      intro r hr; simp only [leafR, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> (left; dsimp only; first | omega | (rw [TT_SP_toNat]; unfold TT_LO; omega))),
      hmFr a (by unfold TT_LO; omega)]
  have hN4 : u4.getMem (htNAddr 3) = u.getMem (htNAddr 3) := by
    rw [hout _ (by
      intro r hr; rw [htNAddr_toNat 3 (by norm_num)]
      simp only [leafR, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; first | omega | (rw [TT_SP_toNat]; unfold TT_LO; omega))),
      hmFr _ (by rw [htNAddr_toNat 3 (by norm_num)]; unfold TT_LO; omega)]
  obtain ⟨u8, hs8, h8pc, h8_2, h8_19, h8_23, h8_25, h8_24, h8r, h8m⟩ := leafTail_spec hc u4 h4pc
    (by rw [h4r .x2 (by decide), h3_2]) (by rw [h4r .x19 (by decide), h3_19])
    (by rw [h4r .x20 (by decide), hin.r20]) h4_24 (by rw [hm0, h3m0])
  refine (SimRun.of_steps_val (nodeOf r, fun _ _ => nodeOf r) hs8).conseq le_rfl ?_
  rintro t res c ⟨ht, hres, hc⟩ _
  rw [ht, hres, hc]
  have hR : ∀ r, r ∉ hbtBodyClob → r ∉ [.x1, .x2, .x17, .x19, .x22] → r ∉ [.x1, .x2, .x19, .x22, .x23, .x24, .x25] →
      u8.getReg r = u.getReg r := fun r h1 h2 h3 => by rw [h8r r h3, h4r r h1, h3r r h2]
  refine ⟨h8pc, ?_, h8_19, by rw [h8_23, hm16, h3m16], by rw [h8_25, hm16, h3m16],
    ⟨by rw [h8r .x14 (by decide), h4out.1], by rw [h8r .x15 (by decide), h4out.2.1],
      by rw [h8r .x16 (by decide), h4out.2.2]⟩, rfl, ?_, le_rfl, le_rfl⟩
  · refine ⟨h8_2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hR .x8 (by decide) (by decide) (by decide), henv.r8]
    · rw [hR .x9 (by decide) (by decide) (by decide), henv.r9]
    · rw [hR .x18 (by decide) (by decide) (by decide), henv.r18]
    · rw [hR .x20 (by decide) (by decide) (by decide), henv.r20]
    · rw [hR .x21 (by decide) (by decide) (by decide), henv.r21]
    · rw [h8_24, hm24, h3m24, henv.r24]
    · rw [hR .x26 (by decide) (by decide) (by decide), henv.r26]
    · rw [hR .x27 (by decide) (by decide) (by decide), henv.r27]
    · rw [h8m, hlo 16#64 (by decide), henv.sk0]
    · rw [h8m, hlo 24#64 (by decide), henv.sk1]
    · rw [h8m, hN4, henv.hN]
  · intro a ha
    rw [h8m a, memEq_mono h4m leafR_sub a ha, h3m a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; exact ha _ (by simp [ttScr]))]

/-- (C1) One leaf: from `ttleaf` (`s7 = i`) to `ttst` with `a4..a6 = merkleNodeOf (node (0, i))`. -/
theorem leafCall_spec {image : Image} (hc : TtCode image) (skSeed : BitVec 128) (s0 : MachineState) (i : Nat) (hi : i < 512)
    (u : MachineState) (hpc : u.pc = pcT 11) (henv : TtEnv skSeed s0 u)
    (h23 : u.getReg .x23 = BitVec.ofNat 64 i) :
    SimRun image u (topTblM skSeed 0 i) (leafSteps i)
      (fun t res c => t.pc = pcT 15 ∧ TtEnv skSeed s0 t ∧
        t.getReg .x19 = BitVec.ofNat 64 0 ∧ t.getReg .x23 = BitVec.ofNat 64 i ∧
        t.getReg .x25 = BitVec.ofNat 64 i ∧ RegOut t res.1 ∧ res.2 0 i = res.1 ∧
        MemEqOutside ttScr u t ∧ c.steps ≤ leafSteps i ∧ c.cycles ≤ leafCyc i) := by
  rw [topTblM.eq_1]
  by_cases hpres : i < htN 3
  · rw [if_pos hpres]
    refine (leafCall_of hc skSeed s0 i (leafM skSeed 3 0 i none) (fun r => r.1) 55000 314000 ?_ u hpc henv
      h23).conseq (by simp only [leafSteps, if_pos hpres]; omega) ?_
    · intro u3 hin
      refine (hbtLeaf_spec hc.lay skSeed 3 0 i (u3.getReg .x21).toNat 0 none none TT_SP
        (by norm_num) (by omega) (fun x hx => by cases hx) (fun h => by cases h) hpres
        (by decide) (by decide) (by decide) u3 hin.pc hin.r2 hin.r9 hin.r18 hin.r20 (bv_ofNat_toNat_self _).symm
        hin.r22 hin.r26 hin.r27 hin.r17 hin.sk0 hin.sk1 hin.hN (fun h => by cases h)).conseq le_rfl ?_
      rintro t r c ⟨hpc4, _, h14, h15, h16, _, _, h24, _, hr, hhigh, hnarr, _, hcs, hcc⟩ _
      exact ⟨hpc4, ⟨h14, h15, h16⟩, h24, hr, memEq_of_high_narr hhigh hnarr (fun j hj => by cases hj.1), hcs, hcc⟩
    · rintro t res c ⟨h1, h2, h3, h4, h5, h6, h7, h8, hcs, hcc⟩ _
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simp only [leafSteps, if_pos hpres]; omega,
        by simp only [leafCyc, if_pos hpres]; omega⟩
  · rw [if_neg hpres]
    refine (leafCall_of hc skSeed s0 i (padLeafM skSeed 3 0 i) (fun nd => nd) 700 2000 ?_ u hpc henv
      h23).conseq (by simp only [leafSteps, if_neg hpres]; omega) ?_
    · intro u3 hin
      refine (hbtPadLeaf_spec hc.lay skSeed 3 0 i (by norm_num) (by omega) hpres u3 hin.pc hin.r9
        hin.r18 hin.r22 hin.r26 hin.sk0 hin.sk1 hin.hN).conseq le_rfl ?_
      rintro t r c ⟨hpc4, h14, h15, h16, _, _, h24, _, hr, hm, hcs, hcc⟩ _
      refine ⟨hpc4, ⟨h14, h15, h16⟩, h24, hr, memEq_mono hm (fun r hr => ⟨r, ?_, le_rfl, le_rfl⟩), hcs, hcc⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [leafR, List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · rintro t res c ⟨h1, h2, h3, h4, h5, h6, h7, h8, hcs, hcc⟩ _
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simp only [leafSteps, if_neg hpres]; omega,
        by simp only [leafCyc, if_neg hpres]; omega⟩

theorem tt_addr {k j : Nat} (hk : k < 9) (o : Nat) (ho : o < 32) :
    (512#64 >>> k + BitVec.ofNat 64 j) <<< 5 + BitVec.ofNat 64 (131072 + o) = tblW k j o := by
  have hdiv : 512 / 2 ^ k = 2 ^ (9 - k) := by
    rw [show (512 : Nat) = 2 ^ 9 by norm_num, Nat.pow_div (by omega) (by norm_num)]
  rw [show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, bv_ofNat_shr (by norm_num), hdiv,
    bv_ofNat_add, bv_ofNat_shl, bv_ofNat_add]
  unfold tblW TBL_BASE
  congr 1; ring

theorem tt_addr0 {k j : Nat} (hk : k < 9) :
    (512#64 >>> k + BitVec.ofNat 64 j) <<< 5 + 131072#64 = tblW k j 0 := tt_addr hk 0 (by norm_num)
theorem tt_addr8 {k j : Nat} (hk : k < 9) :
    (512#64 >>> k + BitVec.ofNat 64 j) <<< 5 + 131080#64 = tblW k j 8 := tt_addr hk 8 (by norm_num)
theorem tt_addr16 {k j : Nat} (hk : k < 9) :
    (512#64 >>> k + BitVec.ofNat 64 j) <<< 5 + 131088#64 = tblW k j 16 := tt_addr hk 16 (by norm_num)

theorem tblW_valid {k j o : Nat} (hk : k < 9) (hj : j < 2 ^ (9 - k)) (ho : o < 32) (h8 : o % 8 = 0) :
    accessValid (tblW k j o) 8 = true :=
  accessValid_of_nat _ 8 (by rw [tblW_toNat hk hj ho]; have := pow9_le hk; unfold MEMORY_BYTES; omega)
    (by rw [tblW_toNat hk hj ho]; omega)

/-- (C2) `ttst` store (`rel 15..23`). -/
theorem st_spec {image : Image} (hc : TtCode image) (u : MachineState) (hpc : u.pc = pcT 15) {k j : Nat} (hk : k < 9) (hj : j < 2 ^ (9 - k))
    (h19 : u.getReg .x19 = BitVec.ofNat 64 k) (h25 : u.getReg .x25 = BitVec.ofNat 64 j) :
    ∃ t, Steps image u 9 9 t ∧ t.pc = pcT 24 ∧ t.getReg .x5 = tblW k j 0 ∧
      t.getMem (tblW k j 0) = u.getReg .x14 ∧ t.getMem (tblW k j 8) = u.getReg .x15 ∧
      t.getMem (tblW k j 16) = u.getReg .x16 ∧
      (∀ a, a ≠ tblW k j 0 → a ≠ tblW k j 8 → a ≠ tblW k j 16 → t.getMem a = u.getMem a) ∧
      RegsPreserved [.x5, .x6] u t := by
  have hk64 : (BitVec.ofNat 64 k).toNat % 64 = k := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have a0 := tt_addr0 (j := j) hk
  have a8 := tt_addr8 (j := j) hk
  have a16 := tt_addr16 (j := j) hk
  have hobl : ttSst.res.obligs u := by
    simp only [Result.obligs, ttSst.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h19, h25,
      hk64, hsh5, a0, a8, a16]
    exact ⟨tblW_valid hk hj (by norm_num) (by norm_num), tblW_valid hk hj (by norm_num) (by norm_num),
      tblW_valid hk hj (by norm_num) (by norm_num)⟩
  have hst := symRun_reloc ttSst ttIst (CodeAt.sub hc.tt 15 9 (by decide)) u hpc hobl
  have n0_8 : tblW k j 0 ≠ tblW k j 8 := tblW_ne_off hk hj (by norm_num) (by norm_num) (by norm_num)
  have n0_16 : tblW k j 0 ≠ tblW k j 16 := tblW_ne_off hk hj (by norm_num) (by norm_num) (by norm_num)
  have n8_16 : tblW k j 8 ≠ tblW k j 16 := tblW_ne_off hk hj (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved ttPst u _⟩
  · simp only [SymState.toState_pc, ttSst.res, E.eval]; decide
  · simp only [SymState.toState_getReg, ttSst.res, RegFile.get, E.eval, BinOp.eval, h19, h25, hk64, hsh5, a0]
  · simp only [SymState.toState_getMem, ttSst.res, memEval, Addr.eval, E.eval, BinOp.eval, h19, h25, hk64, hsh5,
      a0, a8, a16, n0_16, n0_8, ↓reduceIte]
  · simp only [SymState.toState_getMem, ttSst.res, memEval, Addr.eval, E.eval, BinOp.eval, h19, h25, hk64, hsh5,
      a0, a8, a16, n8_16, ↓reduceIte]
  · simp only [SymState.toState_getMem, ttSst.res, memEval, Addr.eval, E.eval, BinOp.eval, h19, h25, hk64, hsh5,
      a0, a8, a16, ↓reduceIte]
  · intro a h0 h8 h16
    simp only [SymState.toState_getMem, ttSst.res, memEval, Addr.eval, E.eval, BinOp.eval, h19, h25, hk64, hsh5,
      a0, a8, a16, h0, h8, h16, ↓reduceIte]

/-- (C3) parity test (`rel 24..25`). -/
theorem par_spec {image : Image} (hc : TtCode image) (u : MachineState) (hpc : u.pc = pcT 24) (j : Nat) (hj : j < 2 ^ 32)
    (h25 : u.getReg .x25 = BitVec.ofNat 64 j) :
    ∃ t, Steps image u 2 2 t ∧ t.pc = (if j % 2 = 0 then pcT 62 else pcT 26) ∧
      RegsPreserved [.x6] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst := symRun_reloc ttSpar ttIpar (CodeAt.sub hc.tt 24 2 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, SymState.regsPreserved ttPpar u _, SymState.memEq_of_nil ttMpar u _⟩
  have hand : (BitVec.ofNat 64 j &&& 1#64) = BitVec.ofNat 64 (j % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.and_one_is_mod j
  simp only [SymState.toState_pc, ttSpar.res, E.eval, CmpOp.eval, BinOp.eval, h25, hand]
  rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

/-- (C4) `k = 8` test (`rel 26..27`). -/
theorem k8_spec {image : Image} (hc : TtCode image) (u : MachineState) (hpc : u.pc = pcT 26) (k : Nat) (hk : k < 9)
    (h19 : u.getReg .x19 = BitVec.ofNat 64 k) :
    ∃ t, Steps image u 2 2 t ∧ t.pc = (if k = 8 then pcT 62 else pcT 28) ∧
      RegsPreserved [.x6] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst := symRun_reloc ttSk8 ttIk8 (CodeAt.sub hc.tt 26 2 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, SymState.regsPreserved ttPk8 u _, SymState.memEq_of_nil ttMk8 u _⟩
  simp only [SymState.toState_pc, ttSk8.res, E.eval, CmpOp.eval, h19]
  interval_cases k <;> decide

/-- (C5) `ttnext` (`rel 62..64`). -/
theorem next_spec {image : Image} (hc : TtCode image) (u : MachineState) (hpc : u.pc = pcT 62) (i : Nat) (hi : i < 512)
    (h23 : u.getReg .x23 = BitVec.ofNat 64 i) :
    ∃ t, Steps image u 3 3 t ∧ t.pc = (if i + 1 < 512 then pcT 11 else pcT 65) ∧
      t.getReg .x23 = BitVec.ofNat 64 (i + 1) ∧ RegsPreserved [.x5, .x23] u t ∧
      (∀ a, t.getMem a = u.getMem a) := by
  have hst := symRun_reloc ttSnext ttInext (CodeAt.sub hc.tt 62 3 (by decide)) u hpc trivial
  have hadd : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hslt : BitVec.slt (BitVec.ofNat 64 (i + 1)) 512#64 = decide (i + 1 < 512) := by
    rw [show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, bv_ofNat_slt_small (by omega) (by norm_num)]
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved ttPnext u _, SymState.memEq_of_nil ttMnext u _⟩
  · simp only [SymState.toState_pc, ttSnext.res, E.eval, CmpOp.eval, BinOp.eval, h23, hadd, hslt]
    by_cases hlt : i + 1 < 512
    · simp only [hlt, decide_true, ↓reduceIte]; decide
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [SymState.toState_getReg, ttSnext.res, RegFile.get, E.eval, BinOp.eval, h23, hadd]

theorem tt_left {k j : Nat} (hk : k < 9) (hj : j + 1 < 2 ^ (9 - k)) (o : Nat) (ho : o < 32) :
    tblW k (j + 1) 0 + BitVec.ofNat 64 (2 ^ 64 - 32 + o) = tblW k j o := by
  have := pow9_le hk
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, tblW_toNat hk hj (by norm_num), tblW_toNat hk (by omega) ho,
    bv_ofNat_toNat_of_lt (by omega)]
  omega

set_option maxRecDepth 8000 in
theorem tt_red56 {image : Image} (hc : TtCode image) : CodeAt image (TT + BitVec.ofNat 64 (4 * (57 + 1))) hbtBlkRed56 := by
  have h := CodeAt.sub hc.tt 58 1 (by decide)
  have e : (ttLit.drop 58).take 1 = hbtBlkRed56 := by decide
  rw [e] at h; exact h

theorem tt_call59 {image : Image} (hc : TtCode image) (v : MachineState) (hv : v.pc = TT + BitVec.ofNat 64 (4 * (57 + 2))) :
    Steps image v 1 1 ((v.setReg .x1 (TT + BitVec.ofNat 64 (4 * (57 + 3)))).setPC AutoLayout.SG_PC_hout_red) := by
  have hf : fetch image v = some (.base (.JAL .x1 (0x1ff248#21))) := by
    rw [CodeAt.fetch_at hc.tt 59 _ rfl v hv]; rfl
  have h := Steps.of_jal_ra hf
  rw [hv] at h
  rwa [show TT + BitVec.ofNat 64 (4 * (57 + 2)) + 4#64 = TT + BitVec.ofNat 64 (4 * (57 + 3)) by decide,
    show TT + BitVec.ofNat 64 (4 * (57 + 2)) + signExtend21 (0x1ff248#21) = AutoLayout.SG_PC_hout_red by decide] at h

theorem mg_rd (u : MachineState) (pc : Word) (c : Word) (e : E)
    (h : readMem {} ⟨none, c⟩ ttSmg.res.st.mem = some (e, [])) :
    (ttSmg.res.st.toState u pc).getMem c = e.eval u :=
  readMem_sound h u (fun o ho => by simp at ho)

theorem mg_query (u : MachineState) (pc : Word) {k b : Nat} (hk : k < 8) (hj : 2 * b + 1 < 2 ^ (9 - k))
    (lv rv : BitVec 256)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 3) (h18 : u.getReg .x18 = BitVec.ofNat 64 0)
    (h19 : u.getReg .x19 = BitVec.ofNat 64 k) (h25 : u.getReg .x25 = BitVec.ofNat 64 (2 * b + 1))
    (h5 : u.getReg .x5 = tblW k (2 * b + 1) 0) (hR : RegOut u rv) (hL : TEnt u k (2 * b) lv) :
    hashInput (ttSmg.res.st.toState u pc) = wireH 3 0 b k (merkleNodeOf lv) (merkleNodeOf rv) := by
  have hk9 : k < 9 := by omega
  have hP9 := pow9_le hk9
  have hl0 : tblW k (2 * b + 1) 0 + 18446744073709551584#64 = tblW k (2 * b) 0 := tt_left hk9 hj 0 (by norm_num)
  have hl8 : tblW k (2 * b + 1) 0 + 18446744073709551592#64 = tblW k (2 * b) 8 := tt_left hk9 hj 8 (by norm_num)
  have hl16 : tblW k (2 * b + 1) 0 + 18446744073709551600#64 = tblW k (2 * b) 16 :=
    tt_left hk9 hj 16 (by norm_num)
  have hshr : BitVec.ofNat 64 (2 * b + 1) >>> 1 = BitVec.ofNat 64 b := by
    rw [bv_ofNat_shr (by omega)]; congr 1; omega
  have hs3_10 : (ttSmg.res.st.toState u pc).getReg .x10 = ADDR_HBUF := by
    simp [ttSmg.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3_11 : (ttSmg.res.st.toState u pc).getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    simp [ttSmg.res, RegFile.get, E.eval]
  rw [hashInput_eq_mkQuery _ ADDR_HBUF 1 le_rfl hs3_10 hs3_11 (by decide) (by decide)]
  unfold wireH wireCircuit
  apply mkQuery_congr; intro jj hjj
  have hcases : jj = 0 ∨ jj = 1 ∨ jj = 2 ∨ jj = 3 ∨ jj = 4 ∨ jj = 5 ∨ jj = 6 ∨ jj = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 4096#64 by decide, mg_rd u pc 4096#64 _ rfl]
    simp only [E.eval, BinOp.eval, h9, h19, h25, h5, hl16, ↓reduceIte]
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
    have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
    have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
    rw [hsh1, hsh12, hsh16, hsh28, hsh40, hsh41, hshr, hL.2.2, hR.2.2]
    exact packHdr0_H_ht 3 b k (merkleNodeOf lv) (merkleNodeOf rv) (by norm_num) (by omega) (by omega)
  · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 4104#64 by decide, mg_rd u pc 4104#64 _ rfl]
    simp [E.eval, h18]
  · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 4112#64 by decide, mg_rd u pc 4112#64 _ rfl]
    simp [E.eval, BinOp.eval, h5, hl0, hL.1, nodesPayloadWord]
  · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 4120#64 by decide, mg_rd u pc 4120#64 _ rfl]
    simp [E.eval, BinOp.eval, h5, hl8, hL.2.1, nodesPayloadWord]
  · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 4128#64 by decide, mg_rd u pc 4128#64 _ rfl]
    simp [E.eval, hR.1, nodesPayloadWord]
  · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 4136#64 by decide, mg_rd u pc 4136#64 _ rfl]
    simp [E.eval, hR.2.1, nodesPayloadWord]
  · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 4144#64 by decide, mg_rd u pc 4144#64 _ rfl]
    simp [E.eval, nodesPayloadWord]
  · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 4152#64 by decide, mg_rd u pc 4152#64 _ rfl]
    simp [E.eval, nodesPayloadWord]

theorem mg_mem (u : MachineState) (pc : Word) : MemEqOutside [(0x1000, 0x1040)] u (ttSmg.res.st.toState u pc) := by
  apply SymState.memEqOutside u _
  intro kv hkv a ha; have h1 := ha (0x1000, 0x1040) (by simp)
  simp only [ttSmg.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)

theorem mg_regs (u : MachineState) (pc : Word) :
    (ttSmg.res.st.toState u pc).getReg .x5 = 0#64 ∧ (ttSmg.res.st.toState u pc).getReg .x10 = ADDR_HBUF ∧
    (ttSmg.res.st.toState u pc).getReg .x11 = BitVec.ofNat 64 (64 * 1) ∧
    (ttSmg.res.st.toState u pc).getReg .x12 = ADDR_HOUT ∧
    (ttSmg.res.st.toState u pc).getReg .x25 = u.getReg .x25 >>> 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [ttSmg.res, RegFile.get, E.eval, BinOp.eval, ADDR_HBUF, ADDR_HOUT]

/-- (C6) merge (`rel 28..61`): left sibling from the table, `wireH`, `hout_red`, `k += 1`, back to `ttst`. -/
theorem mg_spec {image : Image} (hc : TtCode image) (u : MachineState) (hpc : u.pc = pcT 28) {k b : Nat} (hk : k < 8)
    (hj : 2 * b + 1 < 2 ^ (9 - k)) (lv rv : BitVec 256)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 3) (h18 : u.getReg .x18 = BitVec.ofNat 64 0)
    (h19 : u.getReg .x19 = BitVec.ofNat 64 k) (h25 : u.getReg .x25 = BitVec.ofNat 64 (2 * b + 1))
    (h5 : u.getReg .x5 = tblW k (2 * b + 1) 0) (hR : RegOut u rv) (hL : TEnt u k (2 * b) lv) :
    SimRun image u (hQuery (wireH 3 0 b k (merkleNodeOf lv) (merkleNodeOf rv))) 49
      (fun t ans c => t.pc = pcT 15 ∧ RegOut t ans ∧ t.getReg .x19 = BitVec.ofNat 64 (k + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 b ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x19, .x25, .x28, .x29, .x30] u t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u t ∧ c.steps ≤ 49 ∧ c.cycles ≤ 181) := by
  have hk9 : k < 9 := by omega
  have hP9 := pow9_le hk9
  have hjL : 2 * b < 2 ^ (9 - k) := by omega
  have hl0 : tblW k (2 * b + 1) 0 + 18446744073709551584#64 = tblW k (2 * b) 0 := tt_left hk9 hj 0 (by norm_num)
  have hl8 : tblW k (2 * b + 1) 0 + 18446744073709551592#64 = tblW k (2 * b) 8 := tt_left hk9 hj 8 (by norm_num)
  have hl16 : tblW k (2 * b + 1) 0 + 18446744073709551600#64 = tblW k (2 * b) 16 :=
    tt_left hk9 hj 16 (by norm_num)
  have hobl : ttSmg.res.obligs u := by
    simp only [Result.obligs, ttSmg.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, hl0, hl8, hl16]
    exact ⟨tblW_valid hk9 hjL (by norm_num) (by norm_num), tblW_valid hk9 hjL (by norm_num) (by norm_num),
      tblW_valid hk9 hjL (by norm_num) (by norm_num)⟩
  have hst := symRun_reloc ttSmg ttImg (CodeAt.sub hc.tt 28 29 (by decide)) u hpc hobl
  generalize hs3 : ttSmg.res.st.toState u (ttSmg.res.pc.eval u + (pcT 28 - 0x1000#64)) = s3 at hst
  have hpc3 : s3.pc = pcT 57 := by rw [← hs3]; simp only [SymState.toState_pc, ttSmg.res, E.eval]; decide
  have hregsMg : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x25, .x28, .x29, .x30] u s3 := by
    rw [← hs3]; exact SymState.regsPreserved ttPmg u _
  have hmemMg : MemEqOutside [(0x1000, 0x1040)] u s3 := by rw [← hs3]; exact mg_mem u _
  obtain ⟨hs3_5, hs3_10, hs3_11, hs3_12, hs3_25⟩ := hs3 ▸ mg_regs u (ttSmg.res.pc.eval u + (pcT 28 - 0x1000#64))
  have hq : hashInput s3 = wireH 3 0 b k (merkleNodeOf lv) (merkleNodeOf rv) := by
    rw [← hs3]; exact mg_query u _ hk hj lv rv h9 h18 h19 h25 h5 hR hL
  have hfEc : fetch image s3 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hc.tt 57 _ rfl s3 hpc3]; rfl
  have hval : hashArgumentsValid s3 = true :=
    hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_10 hs3_11 hs3_12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hshr : BitVec.ofNat 64 (2 * b + 1) >>> 1 = BitVec.ofNat 64 b := by
    rw [bv_ofNat_shr (by omega)]; congr 1; omega
  have hHR := hbtHashRed56_spec (image := image) (base := TT) (hrBase := AutoLayout.SG_PC_hout_red)
    (by decide) 57 hc.lay.hHoutRed (tt_red56 hc) (tt_call59 hc) s3 hpc3 hfEc hs3_5 hval hq hs3_12
  have hst' : Steps image u 29 29 s3 := Steps.of_eq hst rfl rfl
  have hpost := (SimRun.steps_then hst' hHR).then_steps
    (f := fun v => ttSinc.res.st.toState v (ttSinc.res.pc.eval v + (pcT 60 - 0x1000#64))) (k := 2) (cyc := 2)
    (fun v _ _ ⟨_, ⟨hvpc, _⟩, _, _⟩ _ =>
      Steps.of_eq (symRun_reloc ttSinc ttIinc (CodeAt.sub hc.tt 60 2 (by decide)) v (by rw [hvpc]) trivial)
        rfl rfl)
  refine hpost.conseq (by norm_num) ?_
  rintro t ans c ⟨v, c', ⟨c'', ⟨hvpc, h14, h15, h16, hhout, hr, hm, hcs, hcc⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hregsI : RegsPreserved [.x19] v (ttSinc.res.st.toState v (ttSinc.res.pc.eval v + (pcT 60 - 0x1000#64))) :=
    SymState.regsPreserved ttPinc v _
  have hmemI : ∀ a, (ttSinc.res.st.toState v (ttSinc.res.pc.eval v + (pcT 60 - 0x1000#64))).getMem a = v.getMem a :=
    SymState.memEq_of_nil ttMinc v _
  refine ⟨?_, ⟨by rw [hregsI .x14 (by decide), h14], by rw [hregsI .x15 (by decide), h15],
    by rw [hregsI .x16 (by decide), h16]⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, ttSinc.res, E.eval]; decide
  · simp only [SymState.toState_getReg, ttSinc.res, RegFile.get, E.eval, BinOp.eval,
      hr .x19 (by decide), hregsMg .x19 (by decide), h19]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [hregsI .x25 (by decide), hr .x25 (by decide), hs3_25, h25, hshr]
  · exact (hregsMg.trans hr (c := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x19, .x25, .x28, .x29,
      .x30]) (by decide) (by decide)).trans hregsI (by decide) (by decide)
  · intro a ha
    rw [hmemI a, hm a (fun r hr' => by simp at hr'; rw [hr']; exact ha _ (by simp)),
      hmemMg a (fun r hr' => by simp at hr'; rw [hr']; exact ha _ (by simp))]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, hcc, blocks_wireH, ORACLE_QUERY_RISCV_CYCLES]; omega

theorem step_jalr24 {image : Image} (hc : TtCode image) (v : MachineState) (hpc : v.pc = pcT 67) :
    Steps image v 1 1 (v.setPC (v.getReg .x24 &&& ~~~1#64)) := by
  have hf : fetch image v = some (.base (.JALR .x0 .x24 0#12)) := by
    rw [CodeAt.fetch_at hc.tt 67 _ rfl v hpc]; rfl
  have hs : ordinaryStep v (.base (.JALR .x0 .x24 0#12)) = some (v.setPC (v.getReg .x24 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

/-- (C7) exit (`rel 65..67`). -/
theorem exit_spec {image : Image} (hc : TtCode image) (u : MachineState) (hpc : u.pc = pcT 65) (h24 : u.getReg .x24 = 0x2bec#64) :
    ∃ t, Steps image u 3 3 t ∧ t.pc = 0x2bec#64 ∧ t.getReg .x9 = u.getReg .x21 ∧
      t.getReg .x21 = 0#64 ∧ RegsPreserved [.x9, .x21] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst := symRun_reloc ttSex ttIex (CodeAt.sub hc.tt 65 2 (by decide)) u hpc trivial
  set v := ttSex.res.st.toState u (ttSex.res.pc.eval u + (pcT 65 - 0x1000#64)) with hv
  have hvpc : v.pc = pcT 67 := by simp only [hv, SymState.toState_pc, ttSex.res, E.eval]; decide
  have hv24 : v.getReg .x24 = 0x2bec#64 := by
    simp only [hv, SymState.toState_getReg, ttSex.res, RegFile.get, E.eval, h24]
  refine ⟨_, Steps.of_eq (hst.trans (step_jalr24 hc v hvpc)) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show v.getReg .x24 &&& ~~~1#64 = 0x2bec#64
    rw [hv24]; decide
  · rw [MachineState.getReg_setPC]; simp only [hv, SymState.toState_getReg, ttSex.res, RegFile.get, E.eval]
  · rw [MachineState.getReg_setPC]; simp only [hv, SymState.toState_getReg, ttSex.res, RegFile.get, E.eval]
  · exact (SymState.regsPreserved ttPex u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil ttMex u _ a

/-- (C8) entry: `jal ttab` (sign word `30`) and the prologue (`rel 0..10`). -/
theorem entry_spec {image : Image} (hc : TtCode image) (skSeed : BitVec 128) (s : MachineState) (hpc : s.pc = 0x2be8#64)
    (hsp : s.getReg .x2 = TT_SP) (hsk : SkSeedAt s skSeed) (hhp : TtParamsAt s) :
    ∃ t, Steps image s 12 12 t ∧ t.pc = pcT 11 ∧ TtEnv skSeed s t ∧ t.getReg .x23 = BitVec.ofNat 64 0 ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hj := jal_step_of_word (image := image) (s := s) (pc := 0x2be8#64) (target := TT) (retPc := 0x2bec#64)
    (CodeAt.fetch_at hc.call 0 _ rfl s (by rw [hpc]; decide)) rfl hpc (by decide) (by decide)
  set s1 := (s.setReg .x1 0x2bec#64).setPC TT with hs1
  have hs1pc : s1.pc = pcT 0 := by show TT = pcT 0; decide
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 r _ (Ne.symm hr)]
  have hs1_1 : s1.getReg .x1 = 0x2bec#64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hst := symRun_reloc ttSpro ttIpro (CodeAt.sub hc.tt 0 11 (by decide)) s1 hs1pc trivial
  obtain ⟨h8, h16, h80⟩ := hhp
  have hL : s.getMem 11656#64 = BitVec.ofNat 64 (htL 3) := by
    rw [show (11656#64 : Word) = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 3) + 8#64 by decide]; exact h8
  have hW : s.getMem 11664#64 = BitVec.ofNat 64 (htW 3) := by
    rw [show (11664#64 : Word) = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 3) + 16#64 by decide]; exact h16
  have hN : s.getMem (htNAddr 3) = BitVec.ofNat 64 (htN 3) := by
    rw [show htNAddr 3 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 3) + 80#64 by decide]; exact h80
  set t := ttSpro.res.st.toState s1 (ttSpro.res.pc.eval s1 + (pcT 0 - 0x1000#64)) with ht
  have htm : ∀ a, t.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil ttMpro s1 _ a).trans (hs1m a)
  have htr : ∀ r, r ∉ [.x5, .x9, .x18, .x20, .x21, .x23, .x24, .x26, .x27] → t.getReg r = s1.getReg r :=
    SymState.regsPreserved ttPpro s1 _
  refine ⟨t, Steps.of_eq (hj.trans hst) rfl rfl, ?_, ?_, ?_, htm⟩
  · simp only [ht, SymState.toState_pc, ttSpro.res, E.eval]; decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htr .x2 (by decide), hs1r .x2 (by decide), hsp]
    · rw [htr .x8 (by decide), hs1r .x8 (by decide)]
    · simp only [ht, SymState.toState_getReg, ttSpro.res, RegFile.get, E.eval] <;> rfl
    · simp only [ht, SymState.toState_getReg, ttSpro.res, RegFile.get, E.eval] <;> rfl
    · simp only [ht, SymState.toState_getReg, ttSpro.res, RegFile.get, E.eval] <;> rfl
    · simp only [ht, SymState.toState_getReg, ttSpro.res, RegFile.get, E.eval]; exact hs1r .x9 (by decide)
    · simp only [ht, SymState.toState_getReg, ttSpro.res, RegFile.get, E.eval]; exact hs1_1
    · simp only [ht, SymState.toState_getReg, ttSpro.res, RegFile.get, E.eval]; rw [hs1m, hL]
    · simp only [ht, SymState.toState_getReg, ttSpro.res, RegFile.get, E.eval, BinOp.eval]; rw [hs1m, hW]; decide
    · rw [htm]; exact hsk.1
    · rw [htm]; exact hsk.2
    · rw [htm]; exact hN
  · simp only [ht, SymState.toState_getReg, ttSpro.res, RegFile.get, E.eval] <;> rfl

/-! ### 8. The subtree induction -/

def SubCore (skSeed : BitVec 128) (s0 : MachineState) (H base : Nat) (u t : MachineState)
    (res : BitVec 256 × (Nat → Nat → BitVec 256)) : Prop :=
  t.pc = pcT 15 ∧ TtEnv skSeed s0 t ∧ t.getReg .x19 = BitVec.ofNat 64 H ∧
  t.getReg .x25 = BitVec.ofNat 64 base ∧ t.getReg .x23 = BitVec.ofNat 64 ((base + 1) * 2 ^ H - 1) ∧
  RegOut t res.1 ∧ res.2 H base = res.1 ∧
  (∀ k j, k < H → j / 2 ^ (H - k) = base → TEnt t k j (res.2 k j)) ∧ SubFrame H base u t

set_option maxHeartbeats 4000000 in
theorem sub_spec {image : Image} (hc : TtCode image) (skSeed : BitVec 128) (s0 : MachineState) :
    ∀ (H base : Nat) (u : MachineState), H ≤ 8 → (base + 1) * 2 ^ H ≤ 512 →
      u.pc = pcT 11 → TtEnv skSeed s0 u → u.getReg .x23 = BitVec.ofNat 64 (base * 2 ^ H) →
      SimRun image u (topTblM skSeed H base) (ttSteps H base)
        (fun t res c => SubCore skSeed s0 H base u t res ∧ c.steps ≤ ttSteps H base ∧
          c.cycles ≤ ttCyc H base) := by
  intro H
  induction H with
  | zero =>
    intro base u _ hb hpc henv h23
    have hb' : base < 512 := by simp at hb; omega
    refine (leafCall_spec hc skSeed s0 base hb' u hpc henv (by simpa using h23)).conseq le_rfl ?_
    rintro t res c ⟨htpc, htenv, h19, h23', h25, hout, hroot, hmem, hcs, hcc⟩ _
    exact ⟨⟨htpc, htenv, h19, h25, by simpa using h23', hout, hroot,
      fun k j hk => absurd hk (Nat.not_lt_zero k),
      fun a ha _ => memEq_outScr hmem (fun r hr => ⟨r, hr, le_rfl, le_rfl⟩) ha⟩, hcs, hcc⟩
  | succ H ih =>
    intro base u hH hb hpc henv h23
    have hH8 : H < 8 := by omega
    have hP : 0 < 2 ^ H := Nat.two_pow_pos H
    have e1 : (base + 1) * 2 ^ (H + 1) = (2 * base + 2) * 2 ^ H := by rw [pow_succ]; ring
    have e2 : (2 * base + 1 + 1) * 2 ^ H = (2 * base + 1) * 2 ^ H + 2 ^ H := by ring
    have hbL : (2 * base + 1) * 2 ^ H ≤ 512 :=
      le_trans (Nat.mul_le_mul_right (2 ^ H) (show 2 * base + 1 ≤ 2 * base + 2 by omega)) (by rw [← e1]; exact hb)
    have hbR : (2 * base + 1 + 1) * 2 ^ H ≤ 512 := by
      rw [show 2 * base + 1 + 1 = 2 * base + 2 by ring, ← e1]; exact hb
    have hAlt : (2 * base + 1) * 2 ^ H < 512 := by omega
    have hApos : 0 < (2 * base + 1) * 2 ^ H := Nat.mul_pos (by omega) hP
    have hr2b : 2 * base < 2 ^ (9 - H) :=
      sub_range (by omega) hb (by rw [show H + 1 - H = 1 by omega, pow_one]; omega)
    have hr2b1 : 2 * base + 1 < 2 ^ (9 - H) :=
      sub_range (by omega) hb (by rw [show H + 1 - H = 1 by omega, pow_one]; omega)
    have hbase : 2 * base + 1 < 512 := lt_of_lt_of_le hr2b1 (pow9_le (by omega))
    have hleft := ih (2 * base) u (by omega) hbL hpc henv
      (by rw [h23, show base * 2 ^ (H + 1) = 2 * base * 2 ^ H by rw [pow_succ]; ring])
    rw [topTblM.eq_2]
    refine (SimRun.bind (m₂ := 14 + (ttSteps H (2 * base + 1) + 62))
      (P₂ := fun _ _ _ t (res : BitVec 256 × (Nat → Nat → BitVec 256)) c =>
        SubCore skSeed s0 (H + 1) base u t res ∧
        c.steps ≤ 14 + ttSteps H (2 * base + 1) + 62 ∧ c.cycles ≤ 14 + ttCyc H (2 * base + 1) + 194)
      hleft (fun t1 rl c1 hpL _ => ?cont)).conseq ?hm ?himp
    case hm => simp only [ttSteps, MG_STEPS]; omega
    case himp =>
      rintro t res c ⟨t1, rl, c1, c2, ⟨_, hc1s, hc1c⟩, _, ⟨hcore, hc2s, hc2c⟩, _, rfl⟩ _
      refine ⟨hcore, ?_, ?_⟩
      · simp only [ExecCost.add, ttSteps, MG_STEPS]; omega
      · simp only [ExecCost.add, ttCyc, MG_CYC]; omega
    case cont =>
    obtain ⟨⟨h1pc, h1env, h1_19, h1_25, h1_23, h1out, h1root, h1tab, h1fr⟩, h1cs, h1cc⟩ := hpL
    -- store `(H, 2b)`, parity (even), `ttnext`
    obtain ⟨t1a, hs1a, h1a_pc, h1a_5, h1a_m0, h1a_m8, h1a_m16, h1a_fr, h1a_r⟩ :=
      st_spec hc t1 h1pc (by omega) hr2b h1_19 h1_25
    obtain ⟨t1b, hs1b, h1b_pc, h1b_r, h1b_m⟩ :=
      par_spec hc t1a h1a_pc (2 * base) (by omega) (by rw [h1a_r .x25 (by decide), h1_25])
    rw [if_pos (by omega)] at h1b_pc
    obtain ⟨t1c, hs1c, h1c_pc, h1c_23, h1c_r, h1c_m⟩ :=
      next_spec hc t1b h1b_pc ((2 * base + 1) * 2 ^ H - 1) (by omega)
        (by rw [h1b_r .x23 (by decide), h1a_r .x23 (by decide), h1_23])
    rw [if_pos (by omega)] at h1c_pc
    have h1c_23' : t1c.getReg .x23 = BitVec.ofNat 64 ((2 * base + 1) * 2 ^ H) := by
      rw [h1c_23]; congr 1; omega
    have h1c_env : TtEnv skSeed s0 t1c := by
      refine ((h1env.of h1a_r (by decide) ?_).of h1b_r (by decide) ?_).of h1c_r (by decide) ?_
      · intro a ha _
        exact h1a_fr a (ne_tblW_of_out (Or.inl ha) (by omega) hr2b (by norm_num))
          (ne_tblW_of_out (Or.inl ha) (by omega) hr2b (by norm_num))
          (ne_tblW_of_out (Or.inl ha) (by omega) hr2b (by norm_num))
      · intro a _ _; exact h1b_m a
      · intro a _ _; exact h1c_m a
    have hright := ih (2 * base + 1) t1c (by omega) hbR h1c_pc h1c_env h1c_23'
    have hs1 : Steps image t1 14 14 t1c := Steps.of_eq ((hs1a.trans hs1b).trans hs1c) rfl rfl
    refine (SimRun.steps_then hs1 (SimRun.bind (m₂ := 62)
      (P₂ := fun _ _ _ t (res : BitVec 256 × (Nat → Nat → BitVec 256)) c =>
        SubCore skSeed s0 (H + 1) base u t res ∧ c.steps ≤ 62 ∧ c.cycles ≤ 194)
      hright (fun t2 rr c2 hpR _ => ?cont2))).conseq ?hm2 ?himp2
    case hm2 => omega
    case himp2 =>
      rintro t res c ⟨c', ⟨t2, rr, c2, c3, ⟨_, hc2s, hc2c⟩, _, ⟨hcore, hc3s, hc3c⟩, _, rfl⟩, _, rfl⟩ _
      refine ⟨hcore, ?_, ?_⟩
      · simp only [ExecCost.add]; omega
      · simp only [ExecCost.add]; omega
    case cont2 =>
    obtain ⟨⟨h2pc, h2env, h2_19, h2_25, h2_23, h2out, h2root, h2tab, h2fr⟩, h2cs, h2cc⟩ := hpR
    -- store `(H, 2b+1)`, parity (odd), `k ≠ 8`
    obtain ⟨t2a, hs2a, h2a_pc, h2a_5, h2a_m0, h2a_m8, h2a_m16, h2a_fr, h2a_r⟩ :=
      st_spec hc t2 h2pc (by omega) hr2b1 h2_19 h2_25
    obtain ⟨t2b, hs2b, h2b_pc, h2b_r, h2b_m⟩ :=
      par_spec hc t2a h2a_pc (2 * base + 1) (by omega) (by rw [h2a_r .x25 (by decide), h2_25])
    rw [if_neg (by omega)] at h2b_pc
    obtain ⟨t2c, hs2c, h2c_pc, h2c_r, h2c_m⟩ :=
      k8_spec hc t2b h2b_pc H (by omega) (by rw [h2b_r .x19 (by decide), h2a_r .x19 (by decide), h2_19])
    rw [if_neg (by omega)] at h2c_pc
    have h2c_env : TtEnv skSeed s0 t2c := by
      refine ((h2env.of h2a_r (by decide) ?_).of h2b_r (by decide) ?_).of h2c_r (by decide) ?_
      · intro a ha _
        exact h2a_fr a (ne_tblW_of_out (Or.inl ha) (by omega) hr2b1 (by norm_num))
          (ne_tblW_of_out (Or.inl ha) (by omega) hr2b1 (by norm_num))
          (ne_tblW_of_out (Or.inl ha) (by omega) hr2b1 (by norm_num))
      · intro a _ _; exact h2b_m a
      · intro a _ _; exact h2c_m a
    have h2c_5 : t2c.getReg .x5 = tblW H (2 * base + 1) 0 := by
      rw [h2c_r .x5 (by decide), h2b_r .x5 (by decide), h2a_5]
    have h2c_19 : t2c.getReg .x19 = BitVec.ofNat 64 H := by
      rw [h2c_r .x19 (by decide), h2b_r .x19 (by decide), h2a_r .x19 (by decide), h2_19]
    have h2c_25 : t2c.getReg .x25 = BitVec.ofNat 64 (2 * base + 1) := by
      rw [h2c_r .x25 (by decide), h2b_r .x25 (by decide), h2a_r .x25 (by decide), h2_25]
    have h2c_out : RegOut t2c rr.1 :=
      ((h2out.of_regs h2a_r (by decide) (by decide) (by decide)).of_regs h2b_r (by decide) (by decide)
        (by decide)).of_regs h2c_r (by decide) (by decide) (by decide)
    -- the left sibling `(H, 2b)` stored at `t1a` is still in the table at `t2c`
    have hLroot2c : TEnt t2c H (2 * base) rl.1 :=
      ((((((TEnt.of_store h1out h1a_m0 h1a_m8 h1a_m16).of_eq h1b_m).of_eq h1c_m).of_sub h2fr (by omega)
        (by omega) hr2b (fun k' j' hk' _ h => by omega)).of_st h2a_fr (by omega) hr2b (by omega) hr2b1
        (fun h => by omega)).of_eq h2b_m).of_eq h2c_m
    have hmg := mg_spec hc t2c h2c_pc (k := H) (b := base) hH8 hr2b1 rl.1 rr.1 h2c_env.r9 h2c_env.r18
      h2c_19 h2c_25 h2c_5 h2c_out hLroot2c
    have hs2 : Steps image t2 13 13 t2c := Steps.of_eq ((hs2a.trans hs2b).trans hs2c) rfl rfl
    refine (SimRun.steps_then hs2 (SimRun.bind hmg (fun t3 ans _ _ _ => SimRun.of_steps_val
      (ans, fun k j => if k = H + 1 then ans else if j / 2 ^ (H - k) = 2 * base then rl.2 k j else rr.2 k j)
      (Steps.refl t3)))).conseq ?hm3 ?himp3
    case hm3 => omega
    case himp3 =>
    rintro t res c ⟨c', ⟨t3, ans, c3, c4, ⟨h3pc, h3out, h3_19, h3_25, h3r, h3m, h3cs, h3cc⟩, _,
      ⟨rfl, rfl, rfl⟩, _, rfl⟩, _, rfl⟩ _
    refine ⟨?_, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
    have h3env : TtEnv skSeed s0 t :=
      h2c_env.of h3r (by decide) (fun a _ ha => memEq_outScr h3m mgR_sub ha)
    refine ⟨h3pc, h3env, h3_19, h3_25, ?_, h3out, by simp, ?_, ?_⟩
    · rw [h3r .x23 (by decide), h2c_r .x23 (by decide), h2b_r .x23 (by decide), h2a_r .x23 (by decide), h2_23,
        e1, show 2 * base + 1 + 1 = 2 * base + 2 by ring]
    · intro k j hk hj
      show TEnt t k j (if k = H + 1 then ans else if j / 2 ^ (H - k) = 2 * base then rl.2 k j else rr.2 k j)
      rw [if_neg (by omega)]
      have hq : j / 2 ^ (H - k) / 2 = base := by
        rw [← div_pow_succ, show H - k + 1 = H + 1 - k by omega]; exact hj
      have hjr : j < 2 ^ (9 - k) := sub_range (by omega) hb hj
      by_cases hkH : k = H
      · rw [hkH] at hq hjr ⊢
        rw [Nat.sub_self, pow_zero, Nat.div_one] at hq ⊢
        by_cases hjL : j = 2 * base
        · rw [if_pos hjL, hjL, h1root]
          rw [hjL] at hjr
          exact (((hLroot2c.of_scr h3m mgR_sub (by omega) hr2b)))
        · rw [if_neg hjL]
          have hjR : j = 2 * base + 1 := by omega
          rw [hjR, h2root]
          exact (((TEnt.of_store h2out h2a_m0 h2a_m8 h2a_m16).of_eq h2b_m).of_eq h2c_m).of_scr h3m mgR_sub
            (by omega) hr2b1
      · have hkH' : k < H := by omega
        by_cases hqL : j / 2 ^ (H - k) = 2 * base
        · rw [if_pos hqL]
          exact (((((((h1tab k j hkH' hqL).of_st h1a_fr (by omega) hjr (by omega) hr2b (fun h => by omega)).of_eq
            h1b_m).of_eq h1c_m).of_sub h2fr (by omega) (by omega) hjr
            (fun k' j' hk' hj' h => by obtain ⟨rfl, rfl⟩ := h; omega)).of_st h2a_fr (by omega) hjr (by omega) hr2b1
            (fun h => by omega)).of_eq h2b_m).of_eq h2c_m |>.of_scr h3m mgR_sub (by omega) hjr
        · rw [if_neg hqL]
          have hqR : j / 2 ^ (H - k) = 2 * base + 1 := by omega
          exact ((((h2tab k j hkH' hqR).of_st h2a_fr (by omega) hjr (by omega) hr2b1 (fun h => by omega)).of_eq
            h2b_m).of_eq h2c_m).of_scr h3m mgR_sub (by omega) hjr
    · intro a ha hoff
      have hoffL : OffSub H (2 * base) a := fun k' j' hk' hj' hjr => hoff k' j' (by omega)
        (by rw [show H + 1 - k' = H - k' + 1 by omega, div_pow_succ, hj']; omega) hjr
      have hoffR : OffSub H (2 * base + 1) a := fun k' j' hk' hj' hjr => hoff k' j' (by omega)
        (by rw [show H + 1 - k' = H - k' + 1 by omega, div_pow_succ, hj']; omega) hjr
      have hnL := hoff H (2 * base) (by omega) (by rw [show H + 1 - H = 1 by omega, pow_one]; omega) hr2b
      have hnR := hoff H (2 * base + 1) (by omega) (by rw [show H + 1 - H = 1 by omega, pow_one]; omega) hr2b1
      calc t.getMem a = t2c.getMem a := memEq_outScr h3m mgR_sub ha
        _ = t2b.getMem a := h2c_m a
        _ = t2a.getMem a := h2b_m a
        _ = t2.getMem a := h2a_fr a hnR.1 hnR.2.1 hnR.2.2
        _ = t1c.getMem a := h2fr a ha hoffR
        _ = t1b.getMem a := h1c_m a
        _ = t1a.getMem a := h1b_m a
        _ = t1.getMem a := h1a_fr a hnL.1 hnL.2.1 hnL.2.2
        _ = u.getMem a := h1fr a ha hoffL


/-! ### 9. The top table -/

set_option maxHeartbeats 4000000 in
theorem tableBuild_core {image : Image} (hc : TtCode image) (skSeed : BitVec 128) (s : MachineState) (hpc : s.pc = 0x2be8#64)
    (hsp : s.getReg .x2 = TT_SP) (hsk : SkSeedAt s skSeed) (hhp : TtParamsAt s) :
    SimRun image s (topTableM skSeed) TTAB_STEPS
      (fun t tbl c => t.pc = 0x2bec#64 ∧ TblAt t tbl ∧
        t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
        t.getReg .x21 = 0#64 ∧ MemEqOutside ttFoot s t ∧ c.steps ≤ TTAB_STEPS ∧ c.cycles ≤ TTAB_CYCLES) := by
  obtain ⟨u0, hs0, h0pc, h0env, h0_23, h0m⟩ := entry_spec hc skSeed s hpc hsp hsk hhp
  have h8 : htHeight 3 - 1 = 8 := by decide
  unfold topTableM
  rw [h8]
  have hL := sub_spec hc skSeed s 8 0 u0 le_rfl (by norm_num) h0pc h0env (by simpa using h0_23)
  refine (SimRun.steps_then hs0 (SimRun.bind (m₂ := 14 + (ttSteps 8 1 + 19))
    (P₂ := fun _ _ _ t (tbl : Nat → Nat → BitVec 256) c =>
      t.pc = 0x2bec#64 ∧ TblAt t tbl ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x8 = s.getReg .x8 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x21 = 0#64 ∧ MemEqOutside ttFoot s t ∧
      c.steps ≤ 14 + ttSteps 8 1 + 19 ∧ c.cycles ≤ 14 + ttCyc 8 1 + 19)
    hL (fun t1 rl c1 hpL _ => ?cont))).conseq ?hm ?himp
  case hm => have := ttab_steps_le; omega
  case himp =>
    rintro t tbl c ⟨c', ⟨t1, rl, c1, c2, ⟨_, hc1s, hc1c⟩, _, ⟨h1, h2, h3, h4, h5, h6, h7, hc2s, hc2c⟩, _, rfl⟩,
      _, rfl⟩ _
    have hs := ttab_steps_le; have hc := ttab_cycles_le
    exact ⟨h1, h2, h3, h4, h5, h6, h7, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
  case cont =>
  obtain ⟨⟨h1pc, h1env, h1_19, h1_25, h1_23, h1out, h1root, h1tab, h1fr⟩, h1cs, h1cc⟩ := hpL
  -- store `(8, 0)`, parity (even), `ttnext` (`255 → 256`)
  obtain ⟨t1a, hs1a, h1a_pc, h1a_5, h1a_m0, h1a_m8, h1a_m16, h1a_fr, h1a_r⟩ :=
    st_spec hc t1 h1pc (k := 8) (j := 0) (by norm_num) (by norm_num) h1_19 h1_25
  obtain ⟨t1b, hs1b, h1b_pc, h1b_r, h1b_m⟩ :=
    par_spec hc t1a h1a_pc 0 (by norm_num) (by rw [h1a_r .x25 (by decide), h1_25])
  rw [if_pos (by norm_num)] at h1b_pc
  obtain ⟨t1c, hs1c, h1c_pc, h1c_23, h1c_r, h1c_m⟩ :=
    next_spec hc t1b h1b_pc 255 (by norm_num) (by rw [h1b_r .x23 (by decide), h1a_r .x23 (by decide), h1_23]; rfl)
  rw [if_pos (by norm_num)] at h1c_pc
  have h1c_env : TtEnv skSeed s t1c := by
    refine ((h1env.of h1a_r (by decide) ?_).of h1b_r (by decide) ?_).of h1c_r (by decide) ?_
    · intro a ha _
      exact h1a_fr a (ne_tblW_of_out (Or.inl ha) (by norm_num) (by norm_num) (by norm_num))
        (ne_tblW_of_out (Or.inl ha) (by norm_num) (by norm_num) (by norm_num))
        (ne_tblW_of_out (Or.inl ha) (by norm_num) (by norm_num) (by norm_num))
    · intro a _ _; exact h1b_m a
    · intro a _ _; exact h1c_m a
  have hR := sub_spec hc skSeed s 8 1 t1c le_rfl (by norm_num) h1c_pc h1c_env (by rw [h1c_23]; rfl)
  have hs1 : Steps image t1 14 14 t1c := Steps.of_eq ((hs1a.trans hs1b).trans hs1c) rfl rfl
  refine (SimRun.steps_then hs1 (SimRun.bind (m₂ := 19)
    (P₂ := fun _ _ _ t (tbl : Nat → Nat → BitVec 256) c =>
      t.pc = 0x2bec#64 ∧ TblAt t tbl ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x8 = s.getReg .x8 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x21 = 0#64 ∧ MemEqOutside ttFoot s t ∧
      c.steps ≤ 19 ∧ c.cycles ≤ 19)
    hR (fun t2 rr c2 hpR _ => ?cont2))).conseq ?hm2 ?himp2
  case hm2 => omega
  case himp2 =>
    rintro t tbl c ⟨c', ⟨t2, rr, c2, c3, ⟨_, hc2s, hc2c⟩, _, ⟨h1, h2, h3, h4, h5, h6, h7, hc3s, hc3c⟩, _, rfl⟩,
      _, rfl⟩ _
    exact ⟨h1, h2, h3, h4, h5, h6, h7, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
  case cont2 =>
  obtain ⟨⟨h2pc, h2env, h2_19, h2_25, h2_23, h2out, h2root, h2tab, h2fr⟩, h2cs, h2cc⟩ := hpR
  -- store `(8, 1)`, parity (odd), `k = 8`, `ttnext` (`511 → 512`), exit
  obtain ⟨t2a, hs2a, h2a_pc, h2a_5, h2a_m0, h2a_m8, h2a_m16, h2a_fr, h2a_r⟩ :=
    st_spec hc t2 h2pc (k := 8) (j := 1) (by norm_num) (by norm_num) h2_19 h2_25
  obtain ⟨t2b, hs2b, h2b_pc, h2b_r, h2b_m⟩ :=
    par_spec hc t2a h2a_pc 1 (by norm_num) (by rw [h2a_r .x25 (by decide), h2_25])
  rw [if_neg (by norm_num)] at h2b_pc
  obtain ⟨t2c, hs2c, h2c_pc, h2c_r, h2c_m⟩ :=
    k8_spec hc t2b h2b_pc 8 (by norm_num) (by rw [h2b_r .x19 (by decide), h2a_r .x19 (by decide), h2_19])
  rw [if_pos rfl] at h2c_pc
  obtain ⟨t2d, hs2d, h2d_pc, h2d_23, h2d_r, h2d_m⟩ :=
    next_spec hc t2c h2c_pc 511 (by norm_num)
      (by rw [h2c_r .x23 (by decide), h2b_r .x23 (by decide), h2a_r .x23 (by decide), h2_23]; rfl)
  rw [if_neg (by norm_num)] at h2d_pc
  obtain ⟨t2e, hs2e, h2e_pc, h2e_9, h2e_21, h2e_r, h2e_m⟩ :=
    exit_spec hc t2d h2d_pc (by rw [h2d_r .x24 (by decide), h2c_r .x24 (by decide), h2b_r .x24 (by decide),
      h2a_r .x24 (by decide), h2env.r24])
  have hs2 : Steps image t2 19 19 t2e :=
    Steps.of_eq ((((hs2a.trans hs2b).trans hs2c).trans hs2d).trans hs2e) rfl rfl
  refine (SimRun.of_steps_val (fun k j => if j / 2 ^ (8 - k) = 0 then rl.2 k j else rr.2 k j) hs2).conseq le_rfl ?_
  rintro t tbl c ⟨ht, htbl, hc⟩ _
  rw [ht, htbl, hc]
  have hr2e : RegsPreserved [.x5, .x6, .x9, .x21, .x23] t2 t2e :=
    (((h2a_r.trans (c := [.x5, .x6, .x9, .x21, .x23]) h2b_r (by decide) (by decide)).trans
      (c := [.x5, .x6, .x9, .x21, .x23]) h2c_r (by decide) (by decide)).trans
      (c := [.x5, .x6, .x9, .x21, .x23]) h2d_r (by decide) (by decide)).trans
      (c := [.x5, .x6, .x9, .x21, .x23]) h2e_r (by decide) (by decide)
  have hm2e : ∀ a, t2e.getMem a = t2a.getMem a := fun a => by
    rw [h2e_m a, h2d_m a, h2c_m a, h2b_m a]
  refine ⟨h2e_pc, ?_, ?_, ?_, ?_, h2e_21, ?_, le_rfl, le_rfl⟩
  · intro k j hk hj
    show TEnt t2e k j (if j / 2 ^ (8 - k) = 0 then rl.2 k j else rr.2 k j)
    by_cases hk8 : k = 8
    · subst hk8
      have hj2 : j < 2 := by simpa using hj
      interval_cases j
      · rw [if_pos (by norm_num), h1root]
        exact ((((((TEnt.of_store h1out h1a_m0 h1a_m8 h1a_m16).of_eq h1b_m).of_eq h1c_m).of_sub h2fr
          (by norm_num) (by norm_num) (by norm_num) (fun k' j' hk' _ h => by omega)).of_st h2a_fr (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (fun h => by omega))).of_eq hm2e
      · rw [if_neg (by norm_num), h2root]
        exact (TEnt.of_store h2out h2a_m0 h2a_m8 h2a_m16).of_eq hm2e
    · have hk8' : k < 8 := by omega
      have hq2 : j / 2 ^ (8 - k) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        calc j < 2 ^ (9 - k) := hj
          _ = 2 * 2 ^ (8 - k) := by rw [← pow_succ']; congr 1; omega
      by_cases hq : j / 2 ^ (8 - k) = 0
      · rw [if_pos hq]
        exact ((((((h1tab k j hk8' hq).of_st h1a_fr (by omega) hj (by norm_num) (by norm_num)
          (fun h => by omega)).of_eq h1b_m).of_eq h1c_m).of_sub h2fr (by norm_num) (by omega) hj
          (fun k' j' hk' hj' h => by obtain ⟨rfl, rfl⟩ := h; omega)).of_st h2a_fr (by omega) hj (by norm_num)
          (by norm_num) (fun h => by omega)).of_eq hm2e
      · rw [if_neg hq]
        have hq1 : j / 2 ^ (8 - k) = 1 := by
          generalize j / 2 ^ (8 - k) = q at hq hq2 ⊢; omega
        exact ((h2tab k j hk8' hq1).of_st h2a_fr (by omega) hj (by norm_num) (by norm_num)
          (fun h => by omega)).of_eq hm2e
  · rw [hr2e .x2 (by decide), h2env.r2, hsp]
  · rw [hr2e .x8 (by decide), h2env.r8]
  · rw [h2e_9, h2d_r .x21 (by decide), h2c_r .x21 (by decide), h2b_r .x21 (by decide),
      h2a_r .x21 (by decide), h2env.r21]
  · intro a ha
    have hscr : OutScr a := fun r hr => ha r (List.mem_append_left _ hr)
    have htbl : a.toNat < 0x20000 ∨ 0x28000 ≤ a.toNat := ha (0x20000, 0x28000) (by simp [ttFoot])
    calc t2e.getMem a = t2a.getMem a := hm2e a
      _ = t2.getMem a := h2a_fr a (ne_tblW_of_out htbl (by norm_num) (by norm_num) (by norm_num))
          (ne_tblW_of_out htbl (by norm_num) (by norm_num) (by norm_num))
          (ne_tblW_of_out htbl (by norm_num) (by norm_num) (by norm_num))
      _ = t1c.getMem a := h2fr a hscr (offSub_of_out (by norm_num) htbl)
      _ = t1b.getMem a := h1c_m a
      _ = t1a.getMem a := h1b_m a
      _ = t1.getMem a := h1a_fr a (ne_tblW_of_out htbl (by norm_num) (by norm_num) (by norm_num))
          (ne_tblW_of_out htbl (by norm_num) (by norm_num) (by norm_num))
          (ne_tblW_of_out htbl (by norm_num) (by norm_num) (by norm_num))
      _ = u0.getMem a := h1fr a hscr (offSub_of_out (by norm_num) htbl)
      _ = s.getMem a := h0m a

/-- **The table build on any image carrying the code** (`TableBuildHyp` up to the image). -/
theorem tableBuild_of {image : Image} (hc : TtCode image) (skSeed : BitVec 128) (s : MachineState)
    (hpc : s.pc = 0x2be8#64) (hsp : s.getReg .x2 = TT_SP) (hsk : SkSeedAt s skSeed) (hhp : TtParamsAt s) :
    SimRun image s (topTableM skSeed) TTAB_STEPS
      (fun t tbl c => t.pc = 0x2bec#64 ∧ TblAt t tbl ∧
        t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
        t.getReg .x21 = 0#64 ∧ MemEqOutside ttabMem s t ∧ c.steps ≤ TTAB_STEPS ∧ c.cycles ≤ TTAB_CYCLES) := by
  refine (tableBuild_core hc skSeed s hpc hsp hsk hhp).conseq le_rfl ?_
  rintro t tbl c ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ _
  exact ⟨h1, h2, h3, h4, h5, h6, fun a ha => h7 a (fun r hr => ha r (by simpa [ttFoot, ttScr, ttabMem] using hr)),
    h8, h9⟩

end ShrincsGolfCandidate.Bgs4.Machine.GcTableProof
