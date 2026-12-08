import ShrincsGolfCandidate.F5_2871.Machine.BgsBuildOwnerProof

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

namespace ShrincsGolfCandidate.F5_2871.Machine.BgsSignProof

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
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.BgsVerifyProof
open ShrincsGolfCandidate.F5_2871.Machine.BgsBuildOwnerProof

/-!
# RV64IM Proof for `bgs_sign` (`SG_CODE_bgs_sign`, `0x1f54#64`, 151 instructions)

Proves `bgsSign_spec`, establishing that `SG_CODE_bgs_sign` refines `bgsSignIdeal`:
- Runs 12 BGS rounds (`ri = 11` down to `0`) calling `bgs_build_owner`, alternating
  `ADDR_ROW_A` (`0x4000`) and `ADDR_ROW_B` (`0x6000`), and tapping guard/edge nodes
  into `NARR[0..48]` at the active owner `(bgsOwner d ri).addr` of each round.
- Copies `uPath0 = bgsTopLeafC (uInit ^^^ 1)` into `NARR[134]` (`0x30c0`).
- Builds the 6-level BGS top Merkle tree into `ADDR_TOP` (`0x8000`), tapping
  `uPath[0..4]` into `NARR[135..139]`.
- Copies the 256-bit `bgsRoot256F` from `ADDR_HOUT` to `ADDR_CLAIM` (`0x1080`).
- Exact compression cost `BGS_SIGN_BLOCKS = 580,991`, steps `≤ 73,000,000`, cycles `≤ 350,000,000`.
-/

private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

abbrev SG_BS_BASE : Word := 0x1f80#64
abbrev BGS_SIGN_BLOCKS : Nat := 637183

def bsLeafNext (ri : Fin 12) (ow : Nat) (nextRow : Nat → NodeC) (lf : Nat) : NodeC :=
  if ri.val = 11 then zeroNodeC else nextRow ((ow % 16) * 16 + lf)

def defaultBgsOwnerRes : BgsOwnerRes :=
  { root := zeroNodeC, guard := zeroNodeC, edges := fun _ => zeroNodeC }

structure BgsSignRes where
  root : BitVec 256
  uPath0 : NodeC
  uPath : Fin 4 → NodeM
  roundRes : Fin 12 → BgsOwnerRes

def bgsRoundNarrLo (ri : Fin 12) : Nat :=
  if rowHasGuard ri.val then bgsEdgeBase ri - 1 else bgsEdgeBase ri

def bgsRoundNarrHi (ri : Fin 12) : Nat :=
  bgsEdgeBase ri + rowDepth ri.val

theorem bgsRoundNarr_mono {r1 r2 : Fin 12} (h : r1.val < r2.val) :
    bgsRoundNarrHi r1 ≤ bgsRoundNarrLo r2 := by
  fin_cases r1 <;> fin_cases r2 <;> simp_all [bgsRoundNarrLo, bgsRoundNarrHi, bgsEdgeBase, rowHasGuard, rowDepth]

theorem bgsRoundNarr_bounds (ri : Fin 12) :
    bgsRoundNarrLo ri ≤ bgsRoundNarrHi ri ∧ bgsRoundNarrHi ri ≤ 49 := by
  fin_cases ri <;> decide

def TopBufHolds (s : MachineState) (n : Nat) (f : Nat → NodeM) : Prop :=
  ∀ i, i < n →
    s.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i)) = (f i).1 ∧
    s.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + 8)) = (f i).2.1.zeroExtend 64 ∧
    s.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + 16)) = quint64 (f i).2.2

theorem TopBufHolds.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {n : Nat} {f : Nat → NodeM} (ht : TopBufHolds s n f) (hm : MemEqOutside ranges s t)
    (hn : n ≤ 32)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ ADDR_TOP.toNat ∨ ADDR_TOP.toNat + 32 * n ≤ rng.1) :
    TopBufHolds t n f := fun i hi => by
  have hget : ∀ off : Nat, off < 24 →
      t.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + off)) =
        s.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + off)) := fun off hoff =>
    hm _ (fun rng hrng => by
      have : (ADDR_TOP + BitVec.ofNat 64 (32 * i + off)).toNat = ADDR_TOP.toNat + 32 * i + off := by
        simp only [ADDR_TOP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [this]; rcases hdisj rng hrng with h | h <;> omega)
  exact ⟨(hget 0 (by decide)).trans (ht i hi).1,
         (hget 8 (by decide)).trans (ht i hi).2.1,
         (hget 16 (by decide)).trans (ht i hi).2.2⟩

def ClaimInMem (s : MachineState) (v : BitVec 256) : Prop :=
  s.getMem ADDR_CLAIM = v.extractLsb' 0 64 ∧
  s.getMem (ADDR_CLAIM + 8#64) = v.extractLsb' 64 64 ∧
  s.getMem (ADDR_CLAIM + 16#64) = v.extractLsb' 128 64 ∧
  s.getMem (ADDR_CLAIM + 24#64) = v.extractLsb' 192 64

def BgsRoundNarr (s : MachineState) (ri : Fin 12) (res : BgsOwnerRes) : Prop :=
  (rowHasGuard ri.val = true → NarrNodeC s (bgsEdgeBase ri - 1) res.guard) ∧
  (∀ j : Fin 4, j.val < rowDepth ri.val → NarrNodeC s (bgsEdgeBase ri + j.val) (res.edges j))

theorem BgsRoundNarr.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {ri : Fin 12} {res : BgsOwnerRes} (hb : BgsRoundNarr s ri res) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges,
      rng.2 ≤ ADDR_NARR.toNat + 32 * bgsRoundNarrLo ri ∨
      ADDR_NARR.toNat + 32 * bgsRoundNarrHi ri ≤ rng.1) :
    BgsRoundNarr t ri res := by
  have hget : ∀ idx : Nat, bgsRoundNarrLo ri ≤ idx → idx < bgsRoundNarrHi ri → ∀ off : Nat, off < 24 →
      t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)) =
        s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)) := fun idx h1 h2 off hoff =>
    hm _ (fun rng hrng => by
      have h49 := (bgsRoundNarr_bounds ri).2
      have : (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)).toNat = ADDR_NARR.toNat + 32 * idx + off := by
        simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [this]; rcases hdisj rng hrng with h | h <;> omega)
  refine ⟨fun hrg => ?_, fun j hj => ?_⟩
  · have hlo : bgsRoundNarrLo ri = bgsEdgeBase ri - 1 := by simp [bgsRoundNarrLo, hrg]
    have hlt : bgsEdgeBase ri - 1 < bgsRoundNarrHi ri := by
      have : 0 < rowDepth ri.val := by unfold rowDepth; split <;> decide
      unfold bgsRoundNarrHi; omega
    have hn := hb.1 hrg
    exact ⟨(hget _ (by omega) hlt 0 (by decide)).trans hn.1,
           (hget _ (by omega) hlt 8 (by decide)).trans hn.2.1,
           (hget _ (by omega) hlt 16 (by decide)).trans hn.2.2⟩
  · have hlo : bgsRoundNarrLo ri ≤ bgsEdgeBase ri + j.val := by
      unfold bgsRoundNarrLo; split <;> omega
    have hlt : bgsEdgeBase ri + j.val < bgsRoundNarrHi ri := by unfold bgsRoundNarrHi; omega
    have hn := hb.2 j hj
    exact ⟨(hget _ hlo hlt 0 (by decide)).trans hn.1,
           (hget _ hlo hlt 8 (by decide)).trans hn.2.1,
           (hget _ hlo hlt 16 (by decide)).trans hn.2.2⟩

theorem narrNodeC_of_memEqOutside {u1 u2 : MachineState} {ranges : List (Nat × Nat)}
    {nidx : Nat} {node : NodeC}
    (hn : NarrNodeC u1 nidx node) (hm : MemEqOutside ranges u1 u2) (hlt : nidx < 178)
    (hd : ∀ rng ∈ ranges, rng.2 ≤ ADDR_NARR.toNat + 32 * nidx ∨ ADDR_NARR.toNat + 32 * (nidx + 1) ≤ rng.1) :
    NarrNodeC u2 nidx node := by
  have hget : ∀ off : Nat, off < 24 →
      u2.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * nidx + off)) =
        u1.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * nidx + off)) := fun off hoff =>
    hm _ (fun rng hrng => by
      have : (ADDR_NARR + BitVec.ofNat 64 (32 * nidx + off)).toNat = ADDR_NARR.toNat + 32 * nidx + off := by
        simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [this]; rcases hd rng hrng with h1 | h2 <;> omega)
  exact ⟨(hget 0 (by decide)).trans hn.1, (hget 8 (by decide)).trans hn.2.1, (hget 16 (by decide)).trans hn.2.2⟩

theorem narrNodeM_of_memEqOutside {u1 u2 : MachineState} {ranges : List (Nat × Nat)}
    {nidx : Nat} {node : NodeM}
    (hn : NarrNodeM u1 nidx node) (hm : MemEqOutside ranges u1 u2) (hlt : nidx < 178)
    (hd : ∀ rng ∈ ranges, rng.2 ≤ ADDR_NARR.toNat + 32 * nidx ∨ ADDR_NARR.toNat + 32 * (nidx + 1) ≤ rng.1) :
    NarrNodeM u2 nidx node := by
  have hget : ∀ off : Nat, off < 24 →
      u2.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * nidx + off)) =
        u1.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * nidx + off)) := fun off hoff =>
    hm _ (fun rng hrng => by
      have : (ADDR_NARR + BitVec.ofNat 64 (32 * nidx + off)).toNat = ADDR_NARR.toNat + 32 * nidx + off := by
        simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [this]; rcases hd rng hrng with h1 | h2 <;> omega)
  exact ⟨(hget 0 (by decide)).trans hn.1, (hget 8 (by decide)).trans hn.2.1, (hget 16 (by decide)).trans hn.2.2⟩

def bgsSignClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def bgsSignMemRanges : List (Nat × Nat) :=
  [(0x1000, 0x1060),
   (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32),
   (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 128),
   (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * 49),
   (ADDR_NARR.toNat + 32 * 135, ADDR_NARR.toNat + 32 * 140),
   (ADDR_ROW_A.toNat, ADDR_TOP.toNat + 32 * 32),
   (BO_SP_FRAME.toNat, DATA_BASE.toNat)]

/-! ### Section 1: Ideal OracleComputations & Algebraic Equivalences -/

def bgsSignOwnersIdeal (skSeed : Node) (d : HMsgDecoded) (ri : Fin 12)
    (nextRow : Nat → NodeC) : (rem ow : Nat) →
    OracleComp HashSpec ((Nat → NodeC) × Option BgsOwnerRes)
  | 0, _ => pure (fun _ => zeroNodeC, none)
  | rem + 1, ow => do
    let tap := decide (ow = (bgsOwner d ri).addr)
    let r ← bgsBuildOwnerIdeal skSeed (BitVec.ofNat 64 d.pos.val) ri ow
      (bsLeafNext ri ow nextRow) tap (bgsRoundLf d ri) (bgsRoundDig d ri)
    let rest ← bgsSignOwnersIdeal skSeed d ri nextRow rem (ow + 1)
    pure (fun idx => if idx = ow then r.root else rest.1 idx,
          if tap then some r else rest.2)

def bgsSignRoundsIdeal (skSeed : Node) (d : HMsgDecoded) :
    (rem : Nat) → rem ≤ 12 → (Nat → NodeC) → (Fin 12 → BgsOwnerRes) →
    OracleComp HashSpec ((Nat → NodeC) × (Fin 12 → BgsOwnerRes))
  | 0, _, curRow, acc => pure (curRow, acc)
  | rem + 1, hrem, prevRow, acc => do
    let ri : Fin 12 := ⟨rem, by omega⟩
    let cnt := if rem = 0 then 32 else 256
    let res ← bgsSignOwnersIdeal skSeed d ri prevRow cnt 0
    let acc' : Fin 12 → BgsOwnerRes := fun r =>
      if r = ri then res.2.getD defaultBgsOwnerRes else acc r
    bgsSignRoundsIdeal skSeed d rem (by omega) res.1 acc'

def bgsTop5Ideal (tIdx : Word) (leaves : Nat → NodeC) :
    (rem p : Nat) → OracleComp HashSpec (Nat → NodeM)
  | 0, _ => pure (fun _ => zeroNodeM)
  | rem + 1, p => do
    let ans ← qQuery (reqBgsTopMerge5 p tIdx (leaves (2 * p)) (leaves (2 * p + 1)))
    let rest ← bgsTop5Ideal tIdx leaves rem (p + 1)
    pure (fun idx => if idx = p then loNodeM ans else rest idx)

def bgsTopPairIdeal (tIdx : Word) (lvl : Nat) (cur : Nat → NodeM) :
    (rem p : Nat) → OracleComp HashSpec (Nat → NodeM)
  | 0, _ => pure (fun _ => zeroNodeM)
  | rem + 1, p => do
    let ans ← qQuery (reqBgsTopMerge lvl p tIdx (cur (2 * p)) (cur (2 * p + 1)))
    let rest ← bgsTopPairIdeal tIdx lvl cur rem (p + 1)
    pure (fun idx => if idx = p then loNodeM ans else rest idx)

def bgsTopClimbIdeal (tIdx : Word) (uInit : Nat) :
    (rem : Nat) → rem ≤ 3 → (Nat → NodeM) → (Fin 4 → NodeM) →
    OracleComp HashSpec (BitVec 256 × (Fin 4 → NodeM))
  | 0, _, cur, uPath => do
    let uPath' : Fin 4 → NodeM := fun j => if j.val = 3 then cur ((uInit / 2 ^ 4) ^^^ 1) else uPath j
    let ans ← qQuery (reqBgsTopMerge 0 0 tIdx (cur 0) (cur 1))
    pure (ans, uPath')
  | rem + 1, hrem, cur, uPath => do
    let s0 := 3 - (rem + 1)
    let uPath' : Fin 4 → NodeM := fun j => if j.val = s0 then cur ((uInit / 2 ^ (s0 + 1)) ^^^ 1) else uPath j
    let next ← bgsTopPairIdeal tIdx (rem + 1) cur (2 ^ (rem + 1)) 0
    bgsTopClimbIdeal tIdx uInit rem (by omega) next uPath'

def bgsSignIdeal (skSeed : Node) (d : HMsgDecoded) : OracleComp HashSpec BgsSignRes := do
  let (row0, roundRes) ← bgsSignRoundsIdeal skSeed d 12 (by decide) (fun _ => zeroNodeC) (fun _ => defaultBgsOwnerRes)
  let tIdx := BitVec.ofNat 64 d.pos.val
  let uPath0 := row0 (d.uInit.val ^^^ 1)
  let top0 ← bgsTop5Ideal tIdx row0 16 0
  let (root, uPath) ← bgsTopClimbIdeal tIdx d.uInit.val 3 (by decide) top0 (fun _ => zeroNodeM)
  pure { root, uPath0, uPath, roundRes }

attribute [irreducible] bgsSignIdeal

theorem bgsSignIdeal_eq (skSeed : Node) (d : HMsgDecoded) :
    bgsSignIdeal skSeed d =
      (do
        let (row0, roundRes) ← bgsSignRoundsIdeal skSeed d 12 (by decide) (fun _ => zeroNodeC) (fun _ => defaultBgsOwnerRes)
        let tIdx := BitVec.ofNat 64 d.pos.val
        let uPath0 := row0 (d.uInit.val ^^^ 1)
        let top0 ← bgsTop5Ideal tIdx row0 16 0
        let (root, uPath) ← bgsTopClimbIdeal tIdx d.uInit.val 3 (by decide) top0 (fun _ => zeroNodeM)
        pure { root, uPath0, uPath, roundRes }) := by
  unfold bgsSignIdeal; rfl

theorem bgsSignOwnersIdeal_bounded (skSeed : Node) (d : HMsgDecoded) (ri : Fin 12)
    (nextRow : Nat → NodeC) :
    ∀ rem ow, AllQueriesBounded (bgsSignOwnersIdeal skSeed d ri nextRow rem ow) := by
  intro rem; induction rem with
  | zero => intro _; exact trivial
  | succ rem ih =>
    intro ow
    exact allQueriesBounded_bind (bgsBuildOwnerIdeal_bounded ..) fun _ =>
      allQueriesBounded_bind (ih _) fun _ => trivial

theorem bgsSignRoundsIdeal_bounded (skSeed : Node) (d : HMsgDecoded) :
    ∀ rem (hrem : rem ≤ 12) prevRow acc,
      AllQueriesBounded (bgsSignRoundsIdeal skSeed d rem hrem prevRow acc) := by
  intro rem; induction rem with
  | zero => intro _ _ _; exact trivial
  | succ rem ih =>
    intro hrem prevRow acc
    exact allQueriesBounded_bind (bgsSignOwnersIdeal_bounded ..) fun _ => ih (by omega) _ _

theorem bgsTop5Ideal_bounded (tIdx : Word) (leaves : Nat → NodeC) :
    ∀ rem p, AllQueriesBounded (bgsTop5Ideal tIdx leaves rem p) := by
  intro rem; induction rem with
  | zero => intro _; exact trivial
  | succ rem ih =>
    intro p
    exact allQueriesBounded_bind ⟨show (0 : Nat) < 6 by decide, fun _ => trivial⟩ fun _ =>
      allQueriesBounded_bind (ih _) fun _ => trivial

theorem bgsTopPairIdeal_bounded (tIdx : Word) (lvl : Nat) (cur : Nat → NodeM) :
    ∀ rem p, AllQueriesBounded (bgsTopPairIdeal tIdx lvl cur rem p) := by
  intro rem; induction rem with
  | zero => intro _; exact trivial
  | succ rem ih =>
    intro p
    exact allQueriesBounded_bind ⟨show (0 : Nat) < 6 by decide, fun _ => trivial⟩ fun _ =>
      allQueriesBounded_bind (ih _) fun _ => trivial

theorem bgsTopClimbIdeal_bounded (tIdx : Word) (uInit : Nat) :
    ∀ rem (hrem : rem ≤ 3) cur uPath, AllQueriesBounded (bgsTopClimbIdeal tIdx uInit rem hrem cur uPath) := by
  intro rem; induction rem with
  | zero =>
    intro _ _ _
    exact allQueriesBounded_bind ⟨show (0 : Nat) < 6 by decide, fun _ => trivial⟩ fun _ => trivial
  | succ rem ih =>
    intro hrem cur uPath
    exact allQueriesBounded_bind (bgsTopPairIdeal_bounded ..) fun _ => ih (by omega) _ _

theorem bgsSignIdeal_bounded (skSeed : Node) (d : HMsgDecoded) :
    AllQueriesBounded (bgsSignIdeal skSeed d) := by
  rw [bgsSignIdeal_eq]
  exact allQueriesBounded_bind (bgsSignRoundsIdeal_bounded ..) fun _ =>
    allQueriesBounded_bind (bgsTop5Ideal_bounded ..) fun _ =>
      allQueriesBounded_bind (bgsTopClimbIdeal_bounded ..) fun _ => trivial

/-- Exact compression-block count of `bgsSignRoundsIdeal`. -/
def bgsRoundsBlocks : Nat → Nat
  | 0 => 0
  | rem + 1 =>
    let ri : Fin 12 := ⟨rem % 12, Nat.mod_lt _ (by decide)⟩
    (if rem = 0 then 32 else 256) * bgsOwnerBlocks ri + bgsRoundsBlocks rem

theorem bgsRoundsBlocks_12 : bgsRoundsBlocks 12 + 31 = BGS_SIGN_BLOCKS := by decide

theorem qBlocks_bgsSignOwnersIdeal (h : Hash) (skSeed : Node) (d : HMsgDecoded) (ri : Fin 12)
    (nextRow : Nat → NodeC) :
    ∀ rem ow, qBlocks h (bgsSignOwnersIdeal skSeed d ri nextRow rem ow) = rem * bgsOwnerBlocks ri := by
  intro rem; induction rem with
  | zero => intro _; simp [bgsSignOwnersIdeal]
  | succ rem ih =>
    intro ow
    unfold bgsSignOwnersIdeal; dsimp only
    rw [qBlocks_bind, qBlocks_bind, qBlocks_pure, bgsBuildOwnerIdeal_eq,
      qBlocks_bgsOwnerSubtreeIdeal h _ _ ri ow _ _ _ _ (bgsRoundDig_le_cap d ri) (rowDepth ri.val) 0 le_rfl,
      ih (ow + 1)]
    change bgsOwnerBlocks ri + (rem * bgsOwnerBlocks ri + 0) = (rem + 1) * bgsOwnerBlocks ri
    ring

theorem qBlocks_bgsSignRoundsIdeal (h : Hash) (skSeed : Node) (d : HMsgDecoded) :
    ∀ rem (hrem : rem ≤ 12) prevRow acc,
      qBlocks h (bgsSignRoundsIdeal skSeed d rem hrem prevRow acc) = bgsRoundsBlocks rem := by
  intro rem; induction rem with
  | zero => intro _ _ _; simp [bgsSignRoundsIdeal, bgsRoundsBlocks]
  | succ rem ih =>
    intro hrem prevRow acc
    unfold bgsSignRoundsIdeal bgsRoundsBlocks; dsimp only
    rw [qBlocks_bind, qBlocks_bgsSignOwnersIdeal, ih (by omega)]
    have hfin : (⟨rem, by omega⟩ : Fin 12) = ⟨rem % 12, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    rw [hfin]

theorem qBlocks_bgsTop5Ideal (h : Hash) (tIdx : Word) (leaves : Nat → NodeC) :
    ∀ rem p, qBlocks h (bgsTop5Ideal tIdx leaves rem p) = rem := by
  intro rem; induction rem with
  | zero => intro _; simp [bgsTop5Ideal]
  | succ rem ih =>
    intro p; unfold bgsTop5Ideal
    rw [qBlocks_bind, qBlocks_qQuery, qBlocks_bind, ih, qBlocks_pure]
    simp [reqBgsTopMerge5, qBlock1, Query.blocks]; omega

theorem qBlocks_bgsTopPairIdeal (h : Hash) (tIdx : Word) (lvl : Nat) (cur : Nat → NodeM) :
    ∀ rem p, qBlocks h (bgsTopPairIdeal tIdx lvl cur rem p) = rem := by
  intro rem; induction rem with
  | zero => intro _; simp [bgsTopPairIdeal]
  | succ rem ih =>
    intro p; unfold bgsTopPairIdeal
    rw [qBlocks_bind, qBlocks_qQuery, qBlocks_bind, ih, qBlocks_pure]
    simp [reqBgsTopMerge, qBlock1, Query.blocks]; omega

theorem qBlocks_bgsTopClimbIdeal (h : Hash) (tIdx : Word) (uInit : Nat) :
    ∀ rem (hrem : rem ≤ 3) cur uPath,
      qBlocks h (bgsTopClimbIdeal tIdx uInit rem hrem cur uPath) = 2 ^ (rem + 1) - 1 := by
  intro rem; induction rem with
  | zero =>
    intro _ _ _
    unfold bgsTopClimbIdeal; dsimp only
    rw [qBlocks_bind, qBlocks_qQuery, qBlocks_pure]
    simp [reqBgsTopMerge, qBlock1, Query.blocks]
  | succ rem ih =>
    intro hrem cur uPath
    unfold bgsTopClimbIdeal; dsimp only
    rw [qBlocks_bind, qBlocks_bgsTopPairIdeal, ih (by omega)]
    have hpow : 1 ≤ 2 ^ (rem + 1) := Nat.one_le_pow _ 2 (by decide)
    have hpow2 : 2 ^ (rem + 2) = 2 ^ (rem + 1) + 2 ^ (rem + 1) := by ring
    omega

theorem qBlocks_bgsSignIdeal (h : Hash) (skSeed : Node) (d : HMsgDecoded) :
    qBlocks h (bgsSignIdeal skSeed d) = BGS_SIGN_BLOCKS := by
  rw [bgsSignIdeal_eq]
  simp only [qBlocks_bind, qBlocks_pure, qBlocks_bgsSignRoundsIdeal, qBlocks_bgsTop5Ideal,
    qBlocks_bgsTopClimbIdeal]
  have := bgsRoundsBlocks_12
  omega

/-! #### Functional Evaluation Theorems Matching `Spec.lean` -/

theorem bgsOwner_addr_lt (d : HMsgDecoded) (ri : Fin 12) :
    (bgsOwner d ri).addr < (if ri.val = 0 then 32 else 256) := by
  by_cases h0 : ri.val = 0
  · have hri : ri = ⟨0, by decide⟩ := Fin.ext h0
    subst hri
    have hu := d.uInit.isLt; unfold BGS_U at hu
    simp only [↓reduceIte, bgsOwner_zero, initOwner, Owner.initial_addr]
    omega
  · simp only [h0, ↓reduceIte]
    have h1 := (bgsOwner d ri).older.isLt
    have h2 := (bgsOwner d ri).recent.isLt
    unfold Owner.addr; omega

theorem evalWithAnswerFn_bgsSignOwners_row (h : Hash) (skSeed : Node) (d : HMsgDecoded)
    (ri : Fin 12) (nextRow : Nat → NodeC) :
    ∀ rem ow idx, ow ≤ idx → idx < ow + rem →
      (evalWithAnswerFn h (bgsSignOwnersIdeal skSeed d ri nextRow rem ow)).1 idx =
        bgsSubtreeF h skSeed (BitVec.ofNat 64 d.pos.val) ri.val idx (bsLeafNext ri idx nextRow) (rowDepth ri.val) 0 := by
  intro rem; induction rem with
  | zero => intro ow idx h1 h2; omega
  | succ rem ih =>
    intro ow idx h1 h2
    unfold bgsSignOwnersIdeal; dsimp only
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    by_cases hEq : idx = ow
    · subst hEq; rw [if_pos rfl, bgsBuildOwnerIdeal_eq]
      exact evalWithAnswerFn_bgsOwnerSubtree_root h skSeed (BitVec.ofNat 64 d.pos.val) ri idx
        (bsLeafNext ri idx nextRow) _ (bgsRoundLf d ri) (bgsRoundDig d ri) (bgsRoundDig_le_cap d ri)
        (rowDepth ri.val) 0 le_rfl
    · rw [if_neg hEq]
      exact ih (ow + 1) idx (by omega) (by omega)

theorem evalWithAnswerFn_bgsSignOwners_tap (h : Hash) (skSeed : Node) (d : HMsgDecoded)
    (ri : Fin 12) (nextRow : Nat → NodeC) :
    ∀ rem ow, ow ≤ (bgsOwner d ri).addr → (bgsOwner d ri).addr < ow + rem →
      (evalWithAnswerFn h (bgsSignOwnersIdeal skSeed d ri nextRow rem ow)).2 =
        some (evalWithAnswerFn h (bgsBuildOwnerIdeal skSeed (BitVec.ofNat 64 d.pos.val) ri
          (bgsOwner d ri).addr (bsLeafNext ri (bgsOwner d ri).addr nextRow) true
          (bgsRoundLf d ri) (bgsRoundDig d ri))) := by
  intro rem; induction rem with
  | zero => intro ow h1 h2; omega
  | succ rem ih =>
    intro ow h1 h2
    unfold bgsSignOwnersIdeal; dsimp only
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    by_cases hEq : ow = (bgsOwner d ri).addr
    · subst hEq; simp only [decide_true, ↓reduceIte]
    · simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (ow + 1) (by omega) (by omega)

private theorem bgsSubtreeF_congr (h : Hash) (skSeed : Node) (tIdx : Word) (ri ow : Nat)
    {f g : Nat → NodeC} (k p : Nat) (hfg : ∀ lf, lf < 2 ^ k → f (p * 2 ^ k + lf) = g (p * 2 ^ k + lf)) :
    bgsSubtreeF h skSeed tIdx ri ow f k p = bgsSubtreeF h skSeed tIdx ri ow g k p := by
  induction k generalizing p with
  | zero =>
    unfold bgsSubtreeF
    have h0 := hfg 0 (by decide)
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero] at h0
    rw [h0]
  | succ k ih =>
    unfold bgsSubtreeF; dsimp only
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hL := ih (2 * p) (fun lf hlf => by
      have := hfg lf (by rw [hpow]; omega)
      simpa only [show p * 2 ^ (k + 1) + lf = (2 * p) * 2 ^ k + lf by rw [hpow]; ring] using this)
    have hR := ih (2 * p + 1) (fun lf hlf => by
      have := hfg (2 ^ k + lf) (by rw [hpow]; omega)
      simpa only [show p * 2 ^ (k + 1) + (2 ^ k + lf) = (2 * p + 1) * 2 ^ k + lf by rw [hpow]; ring] using this)
    rw [hL, hR]

theorem evalWithAnswerFn_bgsSignRounds (h : Hash) (skSeed : Node) (d : HMsgDecoded) :
    ∀ rem (hrem : rem ≤ 12) prevRow acc,
      (rem < 12 → ∀ ow, ow < 256 → prevRow ow = bgsRoundRootC h skSeed (BitVec.ofNat 64 d.pos.val) (11 - rem) ow) →
      (∀ r : Fin 12, rem ≤ r.val →
        acc r = evalWithAnswerFn h (bgsBuildOwnerIdeal skSeed (BitVec.ofNat 64 d.pos.val) r
          (bgsOwner d r).addr
          (if r.val = 11 then fun _ => zeroNodeC
           else fun lf => bgsRoundRootC h skSeed (BitVec.ofNat 64 d.pos.val) (10 - r.val)
             (((bgsOwner d r).addr % 16) * 16 + lf))
          true (bgsRoundLf d r) (bgsRoundDig d r))) →
      let out := evalWithAnswerFn h (bgsSignRoundsIdeal skSeed d rem hrem prevRow acc)
      (∀ u, u < 32 → out.1 u = bgsTopLeafC h skSeed (BitVec.ofNat 64 d.pos.val) u) ∧
      (∀ r : Fin 12,
        out.2 r = evalWithAnswerFn h (bgsBuildOwnerIdeal skSeed (BitVec.ofNat 64 d.pos.val) r
          (bgsOwner d r).addr
          (if r.val = 11 then fun _ => zeroNodeC
           else fun lf => bgsRoundRootC h skSeed (BitVec.ofNat 64 d.pos.val) (10 - r.val)
             (((bgsOwner d r).addr % 16) * 16 + lf))
          true (bgsRoundLf d r) (bgsRoundDig d r))) := by
  intro rem; induction rem with
  | zero =>
    intro _ prevRow acc hprev hacc
    unfold bgsSignRoundsIdeal; simp only [evalWithAnswerFn_pure]
    refine ⟨fun u hu => ?_, fun r => hacc r (Nat.zero_le _)⟩
    have hp := hprev (by decide) u (by omega)
    rw [hp]
    change bgsRoundRootC h skSeed (BitVec.ofNat 64 d.pos.val) 11 u = bgsTopLeafC h skSeed (BitVec.ofNat 64 d.pos.val) u
    rfl
  | succ rem ih =>
    intro hrem prevRow acc hprev hacc
    unfold bgsSignRoundsIdeal; dsimp only
    simp only [evalWithAnswerFn_bind]
    set ri : Fin 12 := ⟨rem, by omega⟩
    set cnt := if rem = 0 then 32 else 256
    set res := evalWithAnswerFn h (bgsSignOwnersIdeal skSeed d ri prevRow cnt 0)
    have hrow : ∀ ow, ow < cnt →
        res.1 ow = bgsRoundRootC h skSeed (BitVec.ofNat 64 d.pos.val) (11 - rem) ow := fun ow how => by
      have hev := evalWithAnswerFn_bgsSignOwners_row h skSeed d ri prevRow cnt 0 ow (Nat.zero_le _) (by omega)
      change res.1 ow = _
      rw [hev]
      by_cases h11 : rem = 11
      · subst h11
        change bgsSubtreeF h skSeed (BitVec.ofNat 64 d.pos.val) 11 ow (bsLeafNext ⟨11, by decide⟩ ow prevRow) 3 0 =
          bgsSubtreeF h skSeed (BitVec.ofNat 64 d.pos.val) 11 ow (fun _ => zeroNodeC) 3 0
        exact bgsSubtreeF_congr _ _ _ _ _ 3 0 (fun lf _ => by simp [bsLeafNext])
      · have hne11 : ri.val ≠ 11 := h11
        have hstep : 11 - rem = (11 - (rem + 1)) + 1 := by omega
        rw [hstep]
        unfold bgsRoundRootC; dsimp only
        have hsub : 11 - (11 - (rem + 1) + 1) = rem := by omega
        rw [hsub]
        have hd4 : rowDepth ri.val = 4 := by simp [rowDepth, ri, h11]
        rw [hd4]
        exact bgsSubtreeF_congr _ _ _ _ _ 4 0 (fun lf hlf => by
          simp only [Nat.zero_mul, Nat.zero_add, bsLeafNext, hne11, ↓reduceIte]
          exact hprev (by omega) _ (by have := Nat.mod_lt ow (by decide : 0 < 16); omega))
    have hnext_eq : ∀ ow,
        bsLeafNext ri ow prevRow =
          (if ri.val = 11 then fun _ => zeroNodeC
           else fun lf => bgsRoundRootC h skSeed (BitVec.ofNat 64 d.pos.val) (10 - ri.val)
             ((ow % 16) * 16 + lf)) →
        True := fun _ _ => trivial
    -- Prove `evalWithAnswerFn` of `bgsBuildOwnerIdeal` depends only on `nextLeaf` on `0 .. 2^(rowDepth ri) - 1`
    have htap_val : res.2 = some (evalWithAnswerFn h (bgsBuildOwnerIdeal skSeed (BitVec.ofNat 64 d.pos.val) ri
        (bgsOwner d ri).addr (bsLeafNext ri (bgsOwner d ri).addr prevRow) true
        (bgsRoundLf d ri) (bgsRoundDig d ri))) :=
      evalWithAnswerFn_bgsSignOwners_tap h skSeed d ri prevRow cnt 0 (Nat.zero_le _)
        (by simpa [cnt, ri] using bgsOwner_addr_lt d ri)
    have hnext_fn : ∀ lf, lf < 2 ^ rowDepth ri.val →
        bsLeafNext ri (bgsOwner d ri).addr prevRow lf =
          (if ri.val = 11 then zeroNodeC
           else bgsRoundRootC h skSeed (BitVec.ofNat 64 d.pos.val) (10 - ri.val)
             (((bgsOwner d ri).addr % 16) * 16 + lf)) := fun lf hlf => by
      by_cases h11 : rem = 11
      · simp [bsLeafNext, ri, h11]
      · simp only [bsLeafNext, ri, h11, ↓reduceIte]
        have hlt16 : lf < 16 := lt_of_lt_of_le hlf (by unfold rowDepth; split <;> decide)
        have := Nat.mod_lt (bgsOwner d ri).addr (by decide : 0 < 16)
        have hprev' := hprev (by omega) (((bgsOwner d ri).addr % 16) * 16 + lf) (by omega)
        rwa [show 11 - (rem + 1) = 10 - rem by omega] at hprev'
    have hbuild_congr :
        evalWithAnswerFn h (bgsBuildOwnerIdeal skSeed (BitVec.ofNat 64 d.pos.val) ri
          (bgsOwner d ri).addr (bsLeafNext ri (bgsOwner d ri).addr prevRow) true
          (bgsRoundLf d ri) (bgsRoundDig d ri)) =
        evalWithAnswerFn h (bgsBuildOwnerIdeal skSeed (BitVec.ofNat 64 d.pos.val) ri
          (bgsOwner d ri).addr
          (if ri.val = 11 then fun _ => zeroNodeC
           else fun lf => bgsRoundRootC h skSeed (BitVec.ofNat 64 d.pos.val) (10 - ri.val)
             (((bgsOwner d ri).addr % 16) * 16 + lf))
          true (bgsRoundLf d ri) (bgsRoundDig d ri)) := by
      have hcongr_sub : ∀ {f g : Nat → NodeC}, (∀ lf, lf < 2 ^ rowDepth ri.val → f lf = g lf) →
          ∀ k p, k ≤ rowDepth ri.val → (p + 1) * 2 ^ k ≤ 2 ^ rowDepth ri.val →
            evalWithAnswerFn h (bgsOwnerSubtreeIdeal skSeed (BitVec.ofNat 64 d.pos.val) ri
              (bgsOwner d ri).addr f true (bgsRoundLf d ri) (bgsRoundDig d ri) k p) =
            evalWithAnswerFn h (bgsOwnerSubtreeIdeal skSeed (BitVec.ofNat 64 d.pos.val) ri
              (bgsOwner d ri).addr g true (bgsRoundLf d ri) (bgsRoundDig d ri) k p) := by
        intro f g hfg k; induction k with
        | zero =>
          intro p _ hp
          unfold bgsOwnerSubtreeIdeal bgsOwnerLeafIdeal
          have hplt : p < 2 ^ rowDepth ri.val := by simpa using hp
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure, hfg p hplt]
        | succ k ihk =>
          intro p hk hp
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
          unfold bgsOwnerSubtreeIdeal; dsimp only
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
          rw [ihk (2 * p) (by omega) (by rw [hpow] at hp; nlinarith),
              ihk (2 * p + 1) (by omega) (by rw [hpow] at hp; nlinarith)]
      rw [bgsBuildOwnerIdeal_eq, bgsBuildOwnerIdeal_eq]
      exact hcongr_sub (fun lf hlf => by
        rw [hnext_fn lf hlf]; split <;> rfl) (rowDepth ri.val) 0 le_rfl (by simp)
    -- Special case `rem = 0` vs `rem > 0`
    cases rem with
    | zero =>
      unfold bgsSignRoundsIdeal; simp only [evalWithAnswerFn_pure]
      refine ⟨fun u hu => ?_, fun r => ?_⟩
      · have hr := hrow u (by simpa [cnt] using hu)
        rw [hr]; rfl
      · by_cases hEq : r = ri
        · subst hEq; simp only [↓reduceIte, htap_val, Option.getD_some]; exact hbuild_congr
        · simp only [hEq, ↓reduceIte]; exact hacc r (by have : r.val ≠ 0 := fun h0 => hEq (Fin.ext h0); omega)
    | succ rem' =>
      exact ih (by omega) res.1 _
        (fun _ ow how => hrow ow (by simpa [cnt] using how))
        (fun r hr => by
          by_cases hEq : r = ri
          · subst hEq; simp only [↓reduceIte, htap_val, Option.getD_some]; exact hbuild_congr
          · simp only [hEq, ↓reduceIte]; exact hacc r (by have : r.val ≠ rem' + 1 := fun h0 => hEq (Fin.ext h0); omega))

theorem evalWithAnswerFn_bgsTop5 (h : Hash) (skSeed : Node) (tIdx : Word) (leaves : Nat → NodeC)
    (hle : ∀ u, u < 32 → leaves u = bgsTopLeafC h skSeed tIdx u) :
    ∀ rem p idx, p ≤ idx → idx < p + rem → p + rem ≤ 16 →
      evalWithAnswerFn h (bgsTop5Ideal tIdx leaves rem p) idx =
        bgsTopNodeM h skSeed tIdx 0 idx := by
  intro rem; induction rem with
  | zero => intro p idx h1 h2 _; omega
  | succ rem ih =>
    intro p idx h1 h2 h3
    unfold bgsTop5Ideal
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
    by_cases hEq : idx = p
    · subst hEq; rw [if_pos rfl]
      unfold bgsTopNodeM; dsimp only
      rw [hle (2 * idx) (by omega), hle (2 * idx + 1) (by omega)]
    · rw [if_neg hEq]; exact ih (p + 1) idx (by omega) (by omega) (by omega)

theorem evalWithAnswerFn_bgsTopPair (h : Hash) (tIdx : Word) (skSeed : Node) (k : Nat)
    (cur : Nat → NodeM) (hcur : ∀ i, i < 2 ^ (4 - k) → cur i = bgsTopNodeM h skSeed tIdx k i)
    (hk : k < 3) :
    ∀ rem p idx, p ≤ idx → idx < p + rem → p + rem ≤ 2 ^ (3 - k) →
      evalWithAnswerFn h (bgsTopPairIdeal tIdx (3 - k) cur rem p) idx =
        bgsTopNodeM h skSeed tIdx (k + 1) idx := by
  intro rem; induction rem with
  | zero => intro p idx h1 h2 _; omega
  | succ rem ih =>
    intro p idx h1 h2 h3
    unfold bgsTopPairIdeal
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
    by_cases hEq : idx = p
    · subst hEq; rw [if_pos rfl]
      unfold bgsTopNodeM; dsimp only
      have hpow : 2 ^ (4 - k) = 2 * 2 ^ (3 - k) := by
        rw [show 4 - k = (3 - k) + 1 by omega]; ring
      rw [hcur (2 * idx) (by rw [hpow]; omega), hcur (2 * idx + 1) (by rw [hpow]; omega)]
      rw [show 4 - (k + 1) = 3 - k by omega]
    · rw [if_neg hEq]; exact ih (p + 1) idx (by omega) (by omega) (by omega)

theorem evalWithAnswerFn_bgsTopClimb (h : Hash) (skSeed : Node) (tIdx : Word) (uInit : Nat)
    (hu : uInit < 32) :
    ∀ rem (hrem : rem ≤ 3) cur uPath,
      (∀ i, i < 2 ^ (rem + 1) → cur i = bgsTopNodeM h skSeed tIdx (3 - rem) i) →
      (∀ j : Fin 4, j.val < 3 - rem → uPath j = bgsSignUPathF h skSeed tIdx uInit j) →
      let out := evalWithAnswerFn h (bgsTopClimbIdeal tIdx uInit rem hrem cur uPath)
      out.1 = bgsRoot256F h skSeed tIdx ∧
      (∀ j : Fin 4, out.2 j = bgsSignUPathF h skSeed tIdx uInit j) := by
  intro rem; induction rem with
  | zero =>
    intro _ cur uPath hcur hup
    unfold bgsTopClimbIdeal; dsimp only
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
    refine ⟨?_, fun j => ?_⟩
    · unfold bgsRoot256F; rw [hcur 0 (by decide), hcur 1 (by decide)]
    · by_cases h3 : j.val = 3
      · rw [if_pos h3]; unfold bgsSignUPathF
        have hlt2 : (uInit / 2 ^ 4) ^^^ 1 < 2 := by
          have : uInit / 2 ^ 4 < 2 := by omega
          exact Nat.xor_lt_two_pow (n := 1) this (by decide)
        rw [hcur _ (by simpa using hlt2), h3]
      · rw [if_neg h3]; exact hup j (by omega)
  | succ rem ih =>
    intro hrem cur uPath hcur hup
    unfold bgsTopClimbIdeal; dsimp only
    simp only [evalWithAnswerFn_bind]
    have hs0 : 3 - (rem + 1) < 3 := by omega
    have h4sub : 4 - (3 - (rem + 1)) = rem + 2 := by omega
    have h3sub : 3 - (3 - (rem + 1)) = rem + 1 := by omega
    have hnext : ∀ i, i < 2 ^ (rem + 1) →
        evalWithAnswerFn h (bgsTopPairIdeal tIdx (rem + 1) cur (2 ^ (rem + 1)) 0) i =
          bgsTopNodeM h skSeed tIdx (3 - rem) i := fun i hi => by
      have hev := evalWithAnswerFn_bgsTopPair h tIdx skSeed (3 - (rem + 1)) cur
        (by rw [h4sub]; exact hcur) hs0 (2 ^ (rem + 1)) 0 i (Nat.zero_le _) (by omega) (by rw [h3sub]; omega)
      rw [h3sub] at hev
      rwa [show 3 - (rem + 1) + 1 = 3 - rem by omega] at hev
    exact ih (by omega) _ _ hnext (fun j hj => by
      by_cases hEq : j.val = 3 - (rem + 1)
      · rw [if_pos hEq]; unfold bgsSignUPathF
        have hpow : 2 ^ (3 - (rem + 1) + 1) * 2 ^ (rem + 2) = 32 := by
          have : (3 - (rem + 1) + 1) + (rem + 2) = 5 := by omega
          rw [← Nat.pow_add, this]
        have hdiv : uInit / 2 ^ (3 - (rem + 1) + 1) < 2 ^ (rem + 2) :=
          Nat.div_lt_of_lt_mul (by omega)
        have hxor : (uInit / 2 ^ (3 - (rem + 1) + 1)) ^^^ 1 < 2 ^ (rem + 2) :=
          Nat.xor_lt_two_pow hdiv (Nat.one_lt_two_pow (by omega))
        rw [hcur _ hxor, hEq]
      · rw [if_neg hEq]; exact hup j (by omega))

theorem evalWithAnswerFn_bgsSignIdeal (h : Hash) (skSeed : Node) (d : HMsgDecoded) :
    let tIdx := BitVec.ofNat 64 d.pos.val
    let res := evalWithAnswerFn h (bgsSignIdeal skSeed d)
    res.root = bgsRoot256F h skSeed tIdx ∧
    res.uPath0 = bgsSignUPath0F h skSeed tIdx d.uInit.val ∧
    res.uPath = bgsSignUPathF h skSeed tIdx d.uInit.val ∧
    (fun j : Fin 4 => (res.roundRes ⟨0, by decide⟩).edges j) =
      bgsSignRoundGL4F h skSeed tIdx 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val
        (r0Digit d.rk0) (fun lf => bgsRoundRootC h skSeed tIdx 10 ((d.uInit.val % 16) * 16 + lf)) ∧
    (fun r : Fin 4 => fun j : Fin 4 => (res.roundRes ⟨r.val + 1, by omega⟩).edges j) =
      (fun r : Fin 4 =>
        let ri := r.val + 1
        let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
        let lf := (d.edges11 ⟨ri, by omega⟩).val
        let nextFn : Nat → NodeC := fun x => bgsRoundRootC h skSeed tIdx (9 - r.val) ((ow % 16) * 16 + x)
        bgsSignRoundGL4F h skSeed tIdx ri ow lf (rglDigit (d.rkGL ⟨r.val, by omega⟩)) nextFn) ∧
    ({ guard := (res.roundRes ⟨5, by decide⟩).guard, edges := (res.roundRes ⟨5, by decide⟩).edges } : BgsRoundG4Sig) =
      bgsSignRoundG4F h skSeed tIdx (bgsOwner d ⟨5, by decide⟩).addr (d.edges11 ⟨5, by decide⟩).val
        (rgDigit d.rkG5) (fun x => bgsRoundRootC h skSeed tIdx 5 (((bgsOwner d ⟨5, by decide⟩).addr % 16) * 16 + x)) ∧
    (fun r : Fin 5 => fun j : Fin 4 => (res.roundRes ⟨r.val + 6, by omega⟩).edges j) =
      (fun r : Fin 5 =>
        let ri := r.val + 6
        let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
        let lf := (d.edges11 ⟨ri, by omega⟩).val
        let nextFn : Nat → NodeC := fun x => bgsRoundRootC h skSeed tIdx (4 - r.val) ((ow % 16) * 16 + x)
        bgsSignRoundGL4F h skSeed tIdx ri ow lf (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩)) nextFn) ∧
    ({ guard := (res.roundRes ⟨11, by decide⟩).guard,
       edges := fun j : Fin 3 => (res.roundRes ⟨11, by decide⟩).edges ⟨j.val, by omega⟩ } : BgsRoundG3Sig) =
      bgsSignRoundG3F h skSeed tIdx (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val (rlDigit d.rkL) := by
  intro tIdx res
  dsimp only [res]; rw [bgsSignIdeal_eq]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  obtain ⟨hrow0, hrr⟩ := evalWithAnswerFn_bgsSignRounds h skSeed d 12 (by decide)
    (fun _ => zeroNodeC) (fun _ => defaultBgsOwnerRes) (fun h12 => by omega) (fun r hr => by omega)
  generalize evalWithAnswerFn h (bgsSignRoundsIdeal skSeed d 12 (by decide) (fun _ => zeroNodeC) (fun _ => defaultBgsOwnerRes)) = rounds at hrow0 hrr ⊢
  rcases rounds with ⟨row0, roundRes⟩
  dsimp only at hrow0 hrr ⊢
  have htop0 : ∀ i, i < 16 → evalWithAnswerFn h (bgsTop5Ideal tIdx row0 16 0) i = bgsTopNodeM h skSeed tIdx 0 i := fun i hi =>
    evalWithAnswerFn_bgsTop5 h skSeed tIdx row0 hrow0 16 0 i (Nat.zero_le _) (by omega) le_rfl
  generalize evalWithAnswerFn h (bgsTop5Ideal tIdx row0 16 0) = top0 at htop0 ⊢
  obtain ⟨hroot, hup⟩ := evalWithAnswerFn_bgsTopClimb h skSeed tIdx d.uInit.val d.uInit.isLt
    3 (by decide) top0 (fun _ => zeroNodeM) htop0 (fun _ hj => by omega)
  generalize evalWithAnswerFn h (bgsTopClimbIdeal tIdx d.uInit.val 3 (by decide) top0 (fun _ => zeroNodeM)) = climb at hroot hup ⊢
  rcases climb with ⟨root, uPath⟩
  dsimp only at hroot hup ⊢
  have hrr_edge : ∀ (ri : Fin 12) (j : Fin 4) (hj : j.val < rowDepth ri.val),
      (roundRes ri).edges j =
        bgsEdgeChainF h ri.val (bgsOwner d ri).addr j.val
          ((bgsRoundLf d ri / 2 ^ (rowDepth ri.val - 1 - j.val)) ^^^ 1) tIdx 0
          (bgsSubtreeF h skSeed tIdx ri.val (bgsOwner d ri).addr
            (if ri.val = 11 then fun _ => zeroNodeC
             else fun lf => bgsRoundRootC h skSeed tIdx (10 - ri.val)
               (((bgsOwner d ri).addr % 16) * 16 + lf))
            (rowDepth ri.val - 1 - j.val)
            ((bgsRoundLf d ri / 2 ^ (rowDepth ri.val - 1 - j.val)) ^^^ 1))
          (rowCap ri.val j.val - bgsRoundDig d ri j.val) := fun ri j hj => by
    rw [hrr ri, bgsBuildOwnerIdeal_eq]
    exact evalWithAnswerFn_bgsOwnerSubtree_edges h skSeed tIdx ri (bgsOwner d ri).addr _
      (bgsRoundLf d ri) (bgsRoundDig d ri) (bgsRoundDig_le_cap d ri) (rowDepth ri.val) 0 le_rfl
      (by simp) (by simpa using bgsRoundLf_lt_pow d ri) j (by omega) hj
  have hrr_guard : ∀ (ri : Fin 12) (hrg : rowHasGuard ri.val = true),
      (roundRes ri).guard =
        bgsGuardChainF h ri.val (bgsOwner d ri).addr (bgsRoundLf d ri) tIdx 0
          (loNodeC (h (reqPrfBgs ri.val (bgsOwner d ri).addr (bgsRoundLf d ri) tIdx skSeed)))
          (rowCap ri.val (rowDepth ri.val) - bgsRoundDig d ri (rowDepth ri.val)) := fun ri hrg => by
    rw [hrr ri, bgsBuildOwnerIdeal_eq]
    exact evalWithAnswerFn_bgsOwnerSubtree_guard h skSeed tIdx ri (bgsOwner d ri).addr _
      (bgsRoundLf d ri) (bgsRoundDig d ri) hrg
      (fun j hj => bgsRoundDig_le_cap d ri j (by simpa [hrg] using hj))
      (rowDepth ri.val) 0 le_rfl (by simp) (by simpa using bgsRoundLf_lt_pow d ri)
  refine ⟨hroot, ?_, funext hup, ?_, ?_, ?_, ?_, ?_⟩
  · have hux : d.uInit.val ^^^ 1 < 32 := Nat.xor_lt_two_pow (n := 5) d.uInit.isLt (by decide)
    exact hrow0 _ hux
  · funext j
    have he := hrr_edge ⟨0, by decide⟩ j (by unfold rowDepth; exact j.isLt)
    have h0addr : (bgsOwner d ⟨0, by decide⟩).addr = d.uInit.val := by
      simp only [bgsOwner_zero, initOwner, Owner.initial_addr]
      have hu := d.uInit.isLt; unfold BGS_U at hu; omega
    have hlf0 : bgsRoundLf d ⟨0, by decide⟩ = (d.edges11 ⟨0, by decide⟩).val := rfl
    have hdig0 : bgsRoundDig d ⟨0, by decide⟩ j.val = r0Digit d.rk0 j := by
      unfold bgsRoundDig; simp only [↓reduceIte, j.isLt, ↓reduceDIte]
    have hd0 : rowDepth 0 = 4 := rfl
    simp only [hd0, h0addr, hlf0, hdig0, show (0 : Nat) ≠ 11 by decide, ↓reduceIte] at he
    unfold bgsSignRoundGL4F; exact he
  · funext r j
    have he := hrr_edge ⟨r.val + 1, by omega⟩ j (by unfold rowDepth; simp only [show r.val + 1 ≠ 11 by omega, ↓reduceIte]; exact j.isLt)
    have hgl : glRankIdx (r.val + 1) = r.val := by unfold glRankIdx; split <;> omega
    have hdig : bgsRoundDig d ⟨r.val + 1, by omega⟩ j.val = rglDigit (d.rkGL ⟨r.val, by omega⟩) j := by
      unfold bgsRoundDig; simp only [show r.val + 1 ≠ 0 by omega, show r.val + 1 ≠ 5 by omega,
        show r.val + 1 ≠ 11 by omega, ↓reduceIte, j.isLt, ↓reduceDIte, hgl]
    have hlf : bgsRoundLf d ⟨r.val + 1, by omega⟩ = (d.edges11 ⟨r.val + 1, by omega⟩).val := by
      unfold bgsRoundLf; simp only [show r.val + 1 < 11 by omega, show r.val + 1 ≠ 11 by omega, ↓reduceIte, ↓reduceDIte]
    have h10 : 10 - (r.val + 1) = 9 - r.val := by omega
    have hne11 : (r.val + 1) ≠ 11 := by omega
    have hd4 : rowDepth (r.val + 1) = 4 := by unfold rowDepth; simp only [hne11, ↓reduceIte]
    simp only [hd4, hne11, hdig, hlf, h10, ↓reduceIte] at he
    unfold bgsSignRoundGL4F; exact he
  · simp only [bgsSignRoundG4F, BgsRoundG4Sig.mk.injEq]; constructor
    · have hg := hrr_guard ⟨5, by decide⟩ (by decide)
      have hlf5 : bgsRoundLf d ⟨5, by decide⟩ = (d.edges11 ⟨5, by decide⟩).val := rfl
      have hdig5 : bgsRoundDig d ⟨5, by decide⟩ 4 = rgDigit d.rkG5 ⟨4, by decide⟩ := rfl
      have hd5 : rowDepth 5 = 4 := rfl
      have hc5 : rowCap 5 4 = capListG 4 := rfl
      simp only [hd5, hlf5, hdig5, hc5] at hg; exact hg
    · funext j
      have he := hrr_edge ⟨5, by decide⟩ j (by unfold rowDepth; exact j.isLt)
      have hlf5 : bgsRoundLf d ⟨5, by decide⟩ = (d.edges11 ⟨5, by decide⟩).val := rfl
      have hdig5 : bgsRoundDig d ⟨5, by decide⟩ j.val = rgDigit d.rkG5 ⟨j.val, by omega⟩ := by
        unfold bgsRoundDig; simp only [show (5 : Nat) ≠ 0 by decide, ↓reduceIte, show j.val < 5 by omega, ↓reduceDIte]
      have hd5 : rowDepth 5 = 4 := rfl
      have hc5 : rowCap 5 j.val = capListG j.val := rfl
      simp only [hd5, hlf5, hdig5, hc5, show (5 : Nat) ≠ 11 by decide, ↓reduceIte] at he; exact he
  · funext r j
    have he := hrr_edge ⟨r.val + 6, by omega⟩ j (by unfold rowDepth; simp only [show r.val + 6 ≠ 11 by omega, ↓reduceIte]; exact j.isLt)
    have hgl : glRankIdx (r.val + 6) = 4 + r.val := by unfold glRankIdx; split <;> omega
    have hdig : bgsRoundDig d ⟨r.val + 6, by omega⟩ j.val = rglDigit (d.rkGL ⟨4 + r.val, by omega⟩) j := by
      unfold bgsRoundDig; simp only [show r.val + 6 ≠ 0 by omega, show r.val + 6 ≠ 5 by omega,
        show r.val + 6 ≠ 11 by omega, ↓reduceIte, j.isLt, ↓reduceDIte, hgl]
    have hlf : bgsRoundLf d ⟨r.val + 6, by omega⟩ = (d.edges11 ⟨r.val + 6, by omega⟩).val := by
      unfold bgsRoundLf; simp only [show r.val + 6 < 11 by omega, show r.val + 6 ≠ 11 by omega, ↓reduceIte, ↓reduceDIte]
    have h10 : 10 - (r.val + 6) = 4 - r.val := by omega
    have hne11 : (r.val + 6) ≠ 11 := by omega
    have hd4 : rowDepth (r.val + 6) = 4 := by unfold rowDepth; simp only [hne11, ↓reduceIte]
    simp only [hd4, hne11, hdig, hlf, h10, ↓reduceIte] at he
    unfold bgsSignRoundGL4F; exact he
  · simp only [bgsSignRoundG3F, BgsRoundG3Sig.mk.injEq]; constructor
    · have hg := hrr_guard ⟨11, by decide⟩ (by decide)
      have hlf11 : bgsRoundLf d ⟨11, by decide⟩ = d.edge11.val := rfl
      have hdig11 : bgsRoundDig d ⟨11, by decide⟩ 3 = rlDigit d.rkL ⟨3, by decide⟩ := rfl
      have hd11 : rowDepth 11 = 3 := rfl
      have hc11 : rowCap 11 3 = capListL 3 := rfl
      simp only [hd11, hlf11, hdig11, hc11] at hg; exact hg
    · funext j
      have he := hrr_edge ⟨11, by decide⟩ ⟨j.val, by omega⟩ (by unfold rowDepth; exact j.isLt)
      have hlf11 : bgsRoundLf d ⟨11, by decide⟩ = d.edge11.val := rfl
      have hdig11 : bgsRoundDig d ⟨11, by decide⟩ j.val = rlDigit d.rkL ⟨j.val, by omega⟩ := by
        unfold bgsRoundDig; simp only [show (11 : Nat) ≠ 0 by decide, show (11 : Nat) ≠ 5 by decide, ↓reduceIte, show j.val < 4 by omega, ↓reduceDIte]
      have hd11 : rowDepth 11 = 3 := rfl
      have hc11 : rowCap 11 j.val = capListL j.val := rfl
      simp only [hd11, hlf11, hdig11, hc11, ↓reduceIte] at he; exact he

/-! ### Section 2: Symbolic Basic Blocks of `SG_CODE_bgs_sign` -/

private theorem bsSub (k n : Nat) (blk : List (BitVec 32))
    (h : blk = (SG_CODE_bgs_sign.drop k).take n) (hle : k + n ≤ 151) :
    CodeAt signImage (SG_BS_BASE + BitVec.ofNat 64 (4 * k)) blk := by
  rw [h]; exact CodeAt.sub codeAt_SG_bgs_sign k n hle

private def bsBlkProl : List (BitVec 32) := SG_CODE_bgs_sign.take 12
private def bsBlkRdChk : List (BitVec 32) := (SG_CODE_bgs_sign.drop 12).take 2
private def bsBlkRd64 : List (BitVec 32) := (SG_CODE_bgs_sign.drop 14).take 1
private def bsBlkRdInit : List (BitVec 32) := (SG_CODE_bgs_sign.drop 15).take 6
private def bsBlkOwPre : List (BitVec 32) := (SG_CODE_bgs_sign.drop 21).take 5
private def bsBlkOwPost : List (BitVec 32) := (SG_CODE_bgs_sign.drop 27).take 7
private def bsBlkRdSwap : List (BitVec 32) := (SG_CODE_bgs_sign.drop 34).take 5
private def bsBlkU0A : List (BitVec 32) := (SG_CODE_bgs_sign.drop 39).take 13
private def bsBlkU0B : List (BitVec 32) := (SG_CODE_bgs_sign.drop 52).take 2
private def bsBlkU0C : List (BitVec 32) := (SG_CODE_bgs_sign.drop 54).take 2
private def bsBlkT5Init : List (BitVec 32) := (SG_CODE_bgs_sign.drop 56).take 2
private def bsBlkT5Pre : List (BitVec 32) := (SG_CODE_bgs_sign.drop 58).take 11
private def bsBlkT5Post : List (BitVec 32) := (SG_CODE_bgs_sign.drop 71).take 8
private def bsBlkTMInit : List (BitVec 32) := (SG_CODE_bgs_sign.drop 79).take 2
private def bsBlkTMTapA : List (BitVec 32) := (SG_CODE_bgs_sign.drop 81).take 12
private def bsBlkTMTapB : List (BitVec 32) := (SG_CODE_bgs_sign.drop 93).take 2
private def bsBlkTMTapC : List (BitVec 32) := (SG_CODE_bgs_sign.drop 95).take 4
private def bsBlkTMPre : List (BitVec 32) := (SG_CODE_bgs_sign.drop 99).take 16
private def bsBlkTMChk : List (BitVec 32) := (SG_CODE_bgs_sign.drop 116).take 2
private def bsBlkTMPost : List (BitVec 32) := (SG_CODE_bgs_sign.drop 119).take 8
private def bsBlkTMNext : List (BitVec 32) := (SG_CODE_bgs_sign.drop 127).take 2
private def bsBlkCp0 : List (BitVec 32) := (SG_CODE_bgs_sign.drop 129).take 6
private def bsBlkCp1 : List (BitVec 32) := (SG_CODE_bgs_sign.drop 135).take 2
private def bsBlkCp2 : List (BitVec 32) := (SG_CODE_bgs_sign.drop 137).take 2
private def bsBlkCp3 : List (BitVec 32) := (SG_CODE_bgs_sign.drop 139).take 2
private def bsBlkEp : List (BitVec 32) := (SG_CODE_bgs_sign.drop 141).take 9

shrincs_block bsSymProl := symRun {} bsBlkProl 0x1000#64 14
shrincs_block bsSymRdChk := symRun {} bsBlkRdChk 0x1000#64 4
shrincs_block bsSymRd64 := symRun {} bsBlkRd64 0x1000#64 4
shrincs_block bsSymRdInit := symRun {} bsBlkRdInit 0x1000#64 8
shrincs_block bsSymOwPre := symRun {} bsBlkOwPre 0x1000#64 8
shrincs_block bsSymOwPost := symRun {} bsBlkOwPost 0x1000#64 10
shrincs_block bsSymRdSwap := symRun {} bsBlkRdSwap 0x1000#64 8
shrincs_block bsSymU0A := symRun {} bsBlkU0A 0x1000#64 16
shrincs_block bsSymU0B := symRun {} bsBlkU0B 0x1000#64 4
shrincs_block bsSymU0C := symRun {} bsBlkU0C 0x1000#64 4
shrincs_block bsSymT5Init := symRun {} bsBlkT5Init 0x1000#64 4
shrincs_block bsSymT5Pre := symRun {} bsBlkT5Pre 0x1000#64 14
shrincs_block bsSymT5Post := symRun {} bsBlkT5Post 0x1000#64 10
shrincs_block bsSymTMInit := symRun {} bsBlkTMInit 0x1000#64 4
shrincs_block bsSymTMTapA := symRun {} bsBlkTMTapA 0x1000#64 14
shrincs_block bsSymTMTapB := symRun {} bsBlkTMTapB 0x1000#64 4
shrincs_block bsSymTMTapC := symRun {} bsBlkTMTapC 0x1000#64 6
shrincs_block bsSymTMPre := symRun {} bsBlkTMPre 0x1000#64 18
shrincs_block bsSymTMChk := symRun {} bsBlkTMChk 0x1000#64 4
shrincs_block bsSymTMPost := symRun {} bsBlkTMPost 0x1000#64 10
shrincs_block bsSymTMNext := symRun {} bsBlkTMNext 0x1000#64 4
shrincs_block bsSymCp0 := symRun {} bsBlkCp0 0x1000#64 8
shrincs_block bsSymCp1 := symRun {} bsBlkCp1 0x1000#64 4
shrincs_block bsSymCp2 := symRun {} bsBlkCp2 0x1000#64 4
shrincs_block bsSymCp3 := symRun {} bsBlkCp3 0x1000#64 4
shrincs_block bsSymEp := symRun {} bsBlkEp 0x1000#64 12

private theorem bsIndepProl : allPcIndep bsBlkProl = true := rfl
private theorem bsIndepRdChk : allPcIndep bsBlkRdChk = true := rfl
private theorem bsIndepRd64 : allPcIndep bsBlkRd64 = true := rfl
private theorem bsIndepRdInit : allPcIndep bsBlkRdInit = true := rfl
private theorem bsIndepOwPre : allPcIndep bsBlkOwPre = true := rfl
private theorem bsIndepOwPost : allPcIndep bsBlkOwPost = true := rfl
private theorem bsIndepRdSwap : allPcIndep bsBlkRdSwap = true := rfl
private theorem bsIndepU0A : allPcIndep bsBlkU0A = true := rfl
private theorem bsIndepU0B : allPcIndep bsBlkU0B = true := rfl
private theorem bsIndepU0C : allPcIndep bsBlkU0C = true := rfl
private theorem bsIndepT5Init : allPcIndep bsBlkT5Init = true := rfl
private theorem bsIndepT5Pre : allPcIndep bsBlkT5Pre = true := rfl
private theorem bsIndepT5Post : allPcIndep bsBlkT5Post = true := rfl
private theorem bsIndepTMInit : allPcIndep bsBlkTMInit = true := rfl
private theorem bsIndepTMTapA : allPcIndep bsBlkTMTapA = true := rfl
private theorem bsIndepTMTapB : allPcIndep bsBlkTMTapB = true := rfl
private theorem bsIndepTMTapC : allPcIndep bsBlkTMTapC = true := rfl
private theorem bsIndepTMPre : allPcIndep bsBlkTMPre = true := rfl
private theorem bsIndepTMChk : allPcIndep bsBlkTMChk = true := rfl
private theorem bsIndepTMPost : allPcIndep bsBlkTMPost = true := rfl
private theorem bsIndepTMNext : allPcIndep bsBlkTMNext = true := rfl
private theorem bsIndepCp0 : allPcIndep bsBlkCp0 = true := rfl
private theorem bsIndepCp1 : allPcIndep bsBlkCp1 = true := rfl
private theorem bsIndepCp2 : allPcIndep bsBlkCp2 = true := rfl
private theorem bsIndepCp3 : allPcIndep bsBlkCp3 = true := rfl
private theorem bsIndepEp : allPcIndep bsBlkEp = true := rfl

private theorem bsMemNilRdChk : bsSymRdChk.res.st.mem = [] := rfl
private theorem bsMemNilRd64 : bsSymRd64.res.st.mem = [] := rfl
private theorem bsMemNilRdInit : bsSymRdInit.res.st.mem = [] := rfl
private theorem bsMemNilOwPre : bsSymOwPre.res.st.mem = [] := rfl
private theorem bsMemNilRdSwap : bsSymRdSwap.res.st.mem = [] := rfl
private theorem bsMemNilT5Init : bsSymT5Init.res.st.mem = [] := rfl
private theorem bsMemNilT5Pre : bsSymT5Pre.res.st.mem = [] := rfl
private theorem bsMemNilTMInit : bsSymTMInit.res.st.mem = [] := rfl
private theorem bsMemNilTMPre : bsSymTMPre.res.st.mem = [] := rfl
private theorem bsMemNilTMChk : bsSymTMChk.res.st.mem = [] := rfl
private theorem bsMemNilTMNext : bsSymTMNext.res.st.mem = [] := rfl
private theorem bsMemNilEp : bsSymEp.res.st.mem = [] := rfl

/-! ### Section 3: BitVec & Address Arithmetic Helpers -/

private theorem bs_owner_addr (ri : Fin 12) :
    (BitVec.ofNat 64 ri.val <<< 3) + 0x1170#64 = ADDR_OWNERS + BitVec.ofNat 64 (8 * ri.val) := by
  fin_cases ri <;> decide

private theorem bs_sltiu1_sub (a b : Nat) (ha : a < 256) (hb : b < 256) :
    (if (BitVec.ofNat 64 a - BitVec.ofNat 64 b).ult 1#64 then (1#64 : Word) else 0#64) =
      if decide (a = b) then 1#64 else 0#64 := by
  by_cases h : a = b
  · subst h; simp only [BitVec.sub_self, decide_true, ↓reduceIte]; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hne : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0#64 := by
      intro h0
      have heq : BitVec.ofNat 64 a = BitVec.ofNat 64 b := sub_eq_zero.mp h0
      have := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
      exact h this
    have hult : (BitVec.ofNat 64 a - BitVec.ofNat 64 b).ult 1#64 = false := by
      rw [bv_ult_eq]
      have hpos : 0 < (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat := by
        by_contra h0; exact hne (BitVec.eq_of_toNat_eq (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega))
      rw [show (1#64 : Word).toNat = 1 from rfl]
      exact decide_eq_false (by omega)
    rw [hult]; rfl

private theorem bs_row_addr (buf : Word) (ow : Nat) (how : ow < 256) :
    buf + (BitVec.ofNat 64 ow <<< 5) = buf + BitVec.ofNat 64 (32 * ow) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [bv_shl_ofNat_toNat ow 5 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega)]; ring

private theorem bs_row_addr8 (buf : Word) (ow : Nat) (how : ow < 256) :
    buf + (BitVec.ofNat 64 ow <<< 5) + 8#64 = buf + BitVec.ofNat 64 (32 * ow + 8) := by
  rw [bs_row_addr buf ow how, BitVec.add_assoc, bv_ofNat_add]

private theorem bs_row_addr16 (buf : Word) (ow : Nat) (how : ow < 256) :
    buf + (BitVec.ofNat 64 ow <<< 5) + 16#64 = buf + BitVec.ofNat 64 (32 * ow + 16) := by
  rw [bs_row_addr buf ow how, BitVec.add_assoc, bv_ofNat_add]

private theorem bs_row_addr64 (buf : Word) (p : Nat) (hp : p < 32) (off : Nat) (hoff : off < 64) :
    buf + (BitVec.ofNat 64 p <<< 6) + BitVec.ofNat 64 off = buf + BitVec.ofNat 64 (64 * p + off) := by
  have h1 : BitVec.ofNat 64 p <<< 6 = BitVec.ofNat 64 (64 * p) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_ofNat_toNat p 6 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega)]; ring
  rw [h1, BitVec.add_assoc, bv_ofNat_add]

private theorem bs_top_addr32 (p : Nat) (hp : p < 32) (off : Nat) (hoff : off < 32) :
    (BitVec.ofNat 64 p <<< 5) + 0x8000#64 + BitVec.ofNat 64 off = ADDR_TOP + BitVec.ofNat 64 (32 * p + off) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    bv_shl_ofNat_toNat p 5 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega)]
  simp only [ADDR_TOP, BitVec.toNat_ofNat]; omega

private theorem bs_top_addr64 (p : Nat) (hp : p < 16) (off : Nat) (hoff : off < 64) :
    (BitVec.ofNat 64 p <<< 6) + 0x8000#64 + BitVec.ofNat 64 off = ADDR_TOP + BitVec.ofNat 64 (64 * p + off) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    bv_shl_ofNat_toNat p 6 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega)]
  simp only [ADDR_TOP, BitVec.toNat_ofNat]; omega

private theorem bs_top_addr32_fold (p : Nat) (hp : p < 32) (off : Nat) (_hoff : off < 32) :
    (BitVec.ofNat 64 p <<< 5) + BitVec.ofNat 64 (0x8000 + off) = ADDR_TOP + BitVec.ofNat 64 (32 * p + off) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat p 5 (by decide) (by omega),
    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  simp only [ADDR_TOP, BitVec.toNat_ofNat]; omega

private theorem bs_top_addr64_fold (p : Nat) (hp : p < 16) (off : Nat) (hoff : off < 64) :
    (BitVec.ofNat 64 p <<< 6) + BitVec.ofNat 64 (0x8000 + off) = ADDR_TOP + BitVec.ofNat 64 (64 * p + off) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat p 6 (by decide) (by omega),
    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  simp only [ADDR_TOP, BitVec.toNat_ofNat]; omega

private theorem bs_narr_upath_addr (s0 : Nat) (hs0 : s0 < 4) (off : Nat) (hoff : off < 32) :
    ((BitVec.ofNat 64 s0 + 136#64) <<< 5) + 0x2000#64 + BitVec.ofNat 64 off =
      ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0) + off) := by
  have h1 : BitVec.ofNat 64 s0 + 136#64 = BitVec.ofNat 64 (s0 + 136) := bv_ofNat_add s0 136
  rw [h1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    bv_shl_ofNat_toNat (s0 + 136) 5 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega)]
  simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega

private theorem w0BgsTopMerge5_rv64 (p : Nat) (hp : p < 32) :
    (BitVec.ofNat 64 p <<< 12) ||| 1300#64 = w0BgsTopMerge 5 p := by
  interval_cases p <;> decide

private theorem w0BgsTopMerge_rv64 (s0 p : Nat) (hs0 : s0 < 4) (hp : p < 16) :
    (((3#64 - BitVec.ofNat 64 s0) <<< 8) ||| 20#64) ||| (BitVec.ofNat 64 p <<< 12) =
      w0BgsTopMerge (3 - s0) p := by
  interval_cases s0 <;> interval_cases p <;> decide

/-! ### Section 4: Owner Loop (`[21..33]` -> `[34]`) -/

private def bsOwClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x28, .x29, .x30, .x31]

private def bsOwWorkRanges (ri : Fin 12) (curBuf : Word) (ow cnt : Nat) (hasTap : Bool) : List (Nat × Nat) :=
  let base :=
    [(0x1000, 0x1060),
     (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 128),
     (curBuf.toNat + 32 * ow, curBuf.toNat + 32 * cnt),
     (BO_SP_FRAME.toNat, BS_SP_FRAME.toNat)]
  if hasTap then
    (ADDR_NARR.toNat + 32 * bgsRoundNarrLo ri, ADDR_NARR.toNat + 32 * bgsRoundNarrHi ri) :: base
  else base

private theorem bs_owners_spec (skSeed : Node) (d : HMsgDecoded) (ri : Fin 12)
    (curBuf nextBuf : Word)
    (hbufs : (curBuf = ADDR_ROW_A ∧ nextBuf = ADDR_ROW_B) ∨ (curBuf = ADDR_ROW_B ∧ nextBuf = ADDR_ROW_A))
    (nextRow : Nat → NodeC) :
    let cnt := if ri.val = 0 then 32 else 256
    ∀ (rem ow : Nat), ow + (rem + 1) = cnt →
      ∀ (s : MachineState),
        s.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 21) →
        s.getReg .x2 = BS_SP_FRAME →
        s.getReg .x8 = BitVec.ofNat 64 ri.val →
        s.getReg .x9 = curBuf →
        s.getReg .x18 = nextBuf →
        s.getReg .x19 = BitVec.ofNat 64 ow →
        s.getReg .x20 = BitVec.ofNat 64 cnt →
        s.getReg .x21 = BitVec.ofNat 64 (bgsOwner d ri).addr →
        SkSeedInMem s skSeed →
        RodataAt s →
        DecodedInMem s d →
        (ri.val ≠ 11 → RowBufHolds s nextBuf 256 nextRow) →
        SimRun signImage s
          (bgsSignOwnersIdeal skSeed d ri nextRow (rem + 1) ow)
          ((rem + 1) * 25020)
          (fun t res c =>
            t.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 34) ∧
            (∀ i, ow ≤ i → i < cnt →
              t.getMem (curBuf + BitVec.ofNat 64 (32 * i)) = (res.1 i).1 ∧
              t.getMem (curBuf + BitVec.ofNat 64 (32 * i + 8)) = (res.1 i).2.1.zeroExtend 64 ∧
              t.getMem (curBuf + BitVec.ofNat 64 (32 * i + 16)) = quint64 (res.1 i).2.2) ∧
            (∀ r, res.2 = some r → BgsRoundNarr t ri r) ∧
            (ow ≤ (bgsOwner d ri).addr → res.2.isSome = true) ∧
            RegsPreserved bsOwClob s t ∧
            MemEqOutside (bsOwWorkRanges ri curBuf ow cnt (decide (ow ≤ (bgsOwner d ri).addr))) s t ∧
            c.steps ≤ (rem + 1) * 25020 ∧
            c.cycles ≤ (rem + 1) * 120020 ∧
            c.blocks = (rem + 1) * bgsOwnerBlocks ri) := by
  intro cnt rem
  induction rem with
  | zero =>
    intro ow hsum s hpc hsp h8 h9 h18 h19 h20 h21 hsk hro hdec hrow
    have hcnt_le : cnt ≤ 256 := by dsimp only [cnt]; split <;> decide
    have how_lt : ow < 256 := by omega
    have htap_lt : (bgsOwner d ri).addr < 256 := by
      have := bgsOwner_addr_lt d ri; split at this <;> omega
    have hnextBuf : nextBuf = ADDR_ROW_A ∨ nextBuf = ADDR_ROW_B := by
      rcases hbufs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have hstPre := symRun_reloc bsSymOwPre bsIndepOwPre (bsSub 21 5 bsBlkOwPre rfl (by decide)) s hpc
      (by simp [Result.obligs, bsSymOwPre.res, Oblig.all])
    set s1 := bsSymOwPre.res.st.toState s (bsSymOwPre.res.pc.eval s + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 21)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 26) := by rw [hs1, SymState.toState_pc]; simp only [bsSymOwPre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x10, .x11, .x12, .x13] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bsMemNilOwPre s _
    have hfj : fetch signImage s1 = some (.base (.JAL .x1 (-1332#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_bgs_sign 26 0xacdff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ := Steps.of_jal_ra hfj
    set s1a := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-1332#21)) with hs1a
    have hmem1a : ∀ a, s1a.getMem a = s.getMem a := fun a => by rw [hs1a, jal_getMem, hmemPre]
    set tap := decide (ow = (bgsOwner d ri).addr)
    have hbo := bgsBuildOwner_spec skSeed d ri ow how_lt nextBuf hnextBuf nextRow tap s1a
      (by change s1.pc + _ = _; rw [hs1_pc]; decide)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hregPre .x2 (by decide), hsp])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bsSymOwPre.res, RegFile.get, E.eval, h8])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bsSymOwPre.res, RegFile.get, E.eval, h19])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bsSymOwPre.res, RegFile.get, E.eval, h18])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymOwPre.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, h19, h21]
          exact bs_sltiu1_sub ow (bgsOwner d ri).addr how_lt htap_lt)
      (hsk.of_memEqOutside (fun a _ => hmem1a a) (ranges := []) (fun _ h => by cases h))
      (hro.of_memEqOutside (fun a _ => hmem1a a) (ranges := []) (fun _ h => by cases h))
      (hdec.of_memEqOutside (fun a _ => hmem1a a) (ranges := []) (fun _ h => by cases h))
      (fun hne => (hrow hne).of_memEqOutside (fun a _ => hmem1a a)
        (by rcases hnextBuf with rfl | rfl <;> decide) (ranges := []) (fun _ h => by cases h))
    unfold bgsSignOwnersIdeal; dsimp only
    refine (SimRun.bind_flat (SimRun.steps_then (hstPre.trans hstJ) hbo) (m₂ := 8)
      (fun s2 r c1 hP1 _ => by
        obtain ⟨c1', ⟨hs2_pc, hs2_10, hs2_11, hs2_12, hs2_g, hs2_e, hregBO, hmemBO, hc1_st, hc1_cyc, hc1_blk⟩, _, hc1_eq⟩ := hP1
        have hs2_pc' : s2.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 27) := by rw [hs2_pc, hs1a, jal_getReg_x1, hs1_pc]; decide
        have hreg02 : RegsPreserved bsOwClob s s2 := fun r hr => by
          rw [hregBO r (fun hm => hr (reg_mem_of_subset rfl hm)), hs1a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
            hregPre r (fun hm => hr (reg_mem_of_subset rfl hm))]
        have hs2_9 : s2.getReg .x9 = curBuf := (hreg02 .x9 (by decide)).trans h9
        have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 ow := by
          rw [hregBO .x19 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregPre .x19 (by decide), h19]
        have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 cnt := (hreg02 .x20 (by decide)).trans h20
        have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
        have hstPost := symRun_reloc bsSymOwPost bsIndepOwPost (bsSub 27 7 bsBlkOwPost rfl (by decide)) s2 hs2_pc'
          (by simp only [Result.obligs, bsSymOwPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                hs2_9, hs2_19, hsh5, bs_row_addr curBuf ow how_lt, bs_row_addr8 curBuf ow how_lt,
                bs_row_addr16 curBuf ow how_lt, BitVec.add_zero, and_true, true_and]
              refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                (simp only [ADDR_ROW_A, ADDR_ROW_B, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
        set t := bsSymOwPost.res.st.toState s2 (bsSymOwPost.res.pc.eval s2 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 27)) - 0x1000#64)) with ht
        have hregPost : RegsPreserved [.x5, .x19] s2 t := SymState.regsPreserved (by decide) s2 _
        have hmemPost : MemEqOutside [(curBuf.toNat + 32 * ow, curBuf.toNat + 32 * (ow + 1))] s2 t := by
          rw [ht]; apply SymState.memEqOutside s2 _
          intro kv hkv a ha; have h0 := ha (curBuf.toNat + 32 * ow, curBuf.toNat + 32 * (ow + 1)) (by simp)
          simp only [bsSymOwPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;>
            (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs2_9, hs2_19, hsh5,
               bs_row_addr curBuf ow how_lt, bs_row_addr8 curBuf ow how_lt, bs_row_addr16 curBuf ow how_lt,
               BitVec.add_zero] at heq
             have := congrArg BitVec.toNat heq
             rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
               (simp only [ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega))
        have hadd1 : BitVec.ofNat 64 ow + 1#64 = BitVec.ofNat 64 (ow + 1) := bv_ofNat_add ow 1
        have hultF : (BitVec.ofNat 64 (ow + 1)).ult (BitVec.ofNat 64 cnt) = false := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          simp [show ¬ ow + 1 < cnt by omega]
        have ht_pc : t.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 34) := by
          rw [ht, SymState.toState_pc]
          simp only [bsSymOwPost.res, E.eval, BinOp.eval, CmpOp.eval, hs2_19, hs2_20, hadd1, hultF, Bool.false_eq_true, ↓reduceIte]; decide
        have hne08 : curBuf + BitVec.ofNat 64 (32 * ow) ≠ curBuf + BitVec.ofNat 64 (32 * ow + 8) := by
          intro h; have := congrArg BitVec.toNat h; rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp [ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_add] at this; omega)
        have hne016 : curBuf + BitVec.ofNat 64 (32 * ow) ≠ curBuf + BitVec.ofNat 64 (32 * ow + 16) := by
          intro h; have := congrArg BitVec.toNat h; rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp [ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_add] at this; omega)
        have hne816 : curBuf + BitVec.ofNat 64 (32 * ow + 8) ≠ curBuf + BitVec.ofNat 64 (32 * ow + 16) := by
          intro h; have := congrArg BitVec.toNat h; rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp [ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_add] at this; omega)
        have hrowT : t.getMem (curBuf + BitVec.ofNat 64 (32 * ow)) = r.root.1 ∧
            t.getMem (curBuf + BitVec.ofNat 64 (32 * ow + 8)) = r.root.2.1.zeroExtend 64 ∧
            t.getMem (curBuf + BitVec.ofNat 64 (32 * ow + 16)) = quint64 r.root.2.2 := by
          have ha8 : curBuf + BitVec.ofNat 64 (32 * ow) + 8#64 = curBuf + BitVec.ofNat 64 (32 * ow + 8) := by rw [BitVec.add_assoc, bv_ofNat_add]
          have ha16 : curBuf + BitVec.ofNat 64 (32 * ow) + 16#64 = curBuf + BitVec.ofNat 64 (32 * ow + 16) := by rw [BitVec.add_assoc, bv_ofNat_add]
          refine ⟨?_, ?_, ?_⟩
          · rw [ht, SymState.toState_getMem]; simp only [bsSymOwPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs2_9, hs2_19, hsh5, bs_row_addr curBuf ow how_lt, ha8, ha16, BitVec.add_zero, if_neg hne016, if_neg hne08, ↓reduceIte, hs2_10]
          · rw [ht, SymState.toState_getMem]; simp only [bsSymOwPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs2_9, hs2_19, hsh5, bs_row_addr curBuf ow how_lt, ha8, ha16, BitVec.add_zero, if_neg hne816, ↓reduceIte, hs2_11]
          · rw [ht, SymState.toState_getMem]; simp only [bsSymOwPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs2_9, hs2_19, hsh5, bs_row_addr curBuf ow how_lt, ha8, ha16, BitVec.add_zero, ↓reduceIte, hs2_12]
        have hmemSt : MemEqOutside (bsOwWorkRanges ri curBuf ow cnt (decide (ow ≤ (bgsOwner d ri).addr))) s t := fun a ha => by
          have hH := ha (0x1000, 0x1060) (by unfold bsOwWorkRanges; cases decide (ow ≤ (bgsOwner d ri).addr) <;> simp)
          have hO := ha (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 128) (by unfold bsOwWorkRanges; cases decide (ow ≤ (bgsOwner d ri).addr) <;> simp)
          have hB := ha (curBuf.toNat + 32 * ow, curBuf.toNat + 32 * cnt) (by unfold bsOwWorkRanges; cases decide (ow ≤ (bgsOwner d ri).addr) <;> simp)
          have hS := ha (BO_SP_FRAME.toNat, BS_SP_FRAME.toNat) (by unfold bsOwWorkRanges; cases decide (ow ≤ (bgsOwner d ri).addr) <;> simp)
          rw [hmemPost a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
            hmemBO a (fun rng hrng => by
              unfold bgsBuildOwnerMemRanges at hrng; cases htp : tap with
              | false =>
                simp only [htp, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl <;> [exact hH; exact hO; exact hS]
              | true =>
                have hle : ow ≤ (bgsOwner d ri).addr := by
                  have : ow = (bgsOwner d ri).addr := of_decide_eq_true htp; omega
                have hN := ha (ADDR_NARR.toNat + 32 * bgsRoundNarrLo ri, ADDR_NARR.toNat + 32 * bgsRoundNarrHi ri)
                  (by unfold bsOwWorkRanges; simp [hle])
                simp only [htp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl | rfl <;> [exact hN; exact hH; exact hO; exact hS]),
            hmem1a a]
        have hnarrT : ∀ r', (if tap = true then some r else none) = some r' → BgsRoundNarr t ri r' := fun r' hr' => by
          cases htp : tap with
          | false => simp [htp] at hr'
          | true =>
            simp only [htp, ↓reduceIte, Option.some.injEq] at hr'; subst hr'
            have hb2 : BgsRoundNarr s2 ri r := ⟨hs2_g htp, hs2_e htp⟩
            exact hb2.of_memEqOutside hmemPost (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng
              have h49 := (bgsRoundNarr_bounds ri).2
              rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (right; simp only [ADDR_NARR, ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_ofNat]; omega))
        refine (SimRun.of_steps_val (fun idx => if idx = ow then r.root else zeroNodeC, if tap = true then some r else none) hstPost).conseq
          (by simp only [bsSymOwPost.res]; decide) ?_
        rintro t' res' c0 ⟨rfl, rfl, rfl⟩ _
        refine ⟨ht_pc, fun i hi1 hi2 => by
            have hiEq : i = ow := by omega
            subst hiEq; simp only [↓reduceIte]; exact hrowT,
          hnarrT,
          fun hle => by
            have hlt := bgsOwner_addr_lt d ri
            have htapT : tap = true := decide_eq_true (by dsimp only [cnt] at hsum; omega)
            simp [htapT],
          fun reg hreg => by
            rw [hregPost reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hreg02 reg (fun hm => hreg (reg_mem_of_subset rfl hm))],
          hmemSt,
          by rw [hc1_eq]; simp only [ExecCost.add, bsSymOwPre.res, bsSymOwPost.res] at hc1_st ⊢; omega,
          by rw [hc1_eq]; simp only [ExecCost.add, bsSymOwPre.res, bsSymOwPost.res] at hc1_cyc ⊢; omega,
          by rw [hc1_eq]; simp only [ExecCost.add, hc1_blk]; omega⟩)).conseq
      (by simp only [bsSymOwPre.res]; omega) (fun _ _ _ h _ => h)
  | succ rem ih =>
    intro ow hsum s hpc hsp h8 h9 h18 h19 h20 h21 hsk hro hdec hrow
    have hcnt_le : cnt ≤ 256 := by dsimp only [cnt]; split <;> decide
    have how_lt : ow < 256 := by omega
    have htap_lt : (bgsOwner d ri).addr < 256 := by
      have := bgsOwner_addr_lt d ri; split at this <;> omega
    have hnextBuf : nextBuf = ADDR_ROW_A ∨ nextBuf = ADDR_ROW_B := by
      rcases hbufs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have hstPre := symRun_reloc bsSymOwPre bsIndepOwPre (bsSub 21 5 bsBlkOwPre rfl (by decide)) s hpc
      (by simp [Result.obligs, bsSymOwPre.res, Oblig.all])
    set s1 := bsSymOwPre.res.st.toState s (bsSymOwPre.res.pc.eval s + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 21)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 26) := by rw [hs1, SymState.toState_pc]; simp only [bsSymOwPre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x10, .x11, .x12, .x13] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bsMemNilOwPre s _
    have hfj : fetch signImage s1 = some (.base (.JAL .x1 (-1332#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_bgs_sign 26 0xacdff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ := Steps.of_jal_ra hfj
    set s1a := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-1332#21)) with hs1a
    have hmem1a : ∀ a, s1a.getMem a = s.getMem a := fun a => by rw [hs1a, jal_getMem, hmemPre]
    set tap := decide (ow = (bgsOwner d ri).addr)
    have hbo := bgsBuildOwner_spec skSeed d ri ow how_lt nextBuf hnextBuf nextRow tap s1a
      (by change s1.pc + _ = _; rw [hs1_pc]; decide)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hregPre .x2 (by decide), hsp])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bsSymOwPre.res, RegFile.get, E.eval, h8])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bsSymOwPre.res, RegFile.get, E.eval, h19])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bsSymOwPre.res, RegFile.get, E.eval, h18])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymOwPre.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, h19, h21]
          exact bs_sltiu1_sub ow (bgsOwner d ri).addr how_lt htap_lt)
      (hsk.of_memEqOutside (fun a _ => hmem1a a) (ranges := []) (fun _ h => by cases h))
      (hro.of_memEqOutside (fun a _ => hmem1a a) (ranges := []) (fun _ h => by cases h))
      (hdec.of_memEqOutside (fun a _ => hmem1a a) (ranges := []) (fun _ h => by cases h))
      (fun hne => (hrow hne).of_memEqOutside (fun a _ => hmem1a a)
        (by rcases hnextBuf with rfl | rfl <;> decide) (ranges := []) (fun _ h => by cases h))
    unfold bgsSignOwnersIdeal; dsimp only
    refine (SimRun.bind_flat (SimRun.steps_then (hstPre.trans hstJ) hbo) (m₂ := (rem + 1) * 25020 + 8)
      (fun s2 r c1 hP1 _ => by
        obtain ⟨c1', ⟨hs2_pc, hs2_10, hs2_11, hs2_12, hs2_g, hs2_e, hregBO, hmemBO, hc1_st, hc1_cyc, hc1_blk⟩, _, hc1_eq⟩ := hP1
        have hs2_pc' : s2.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 27) := by rw [hs2_pc, hs1a, jal_getReg_x1, hs1_pc]; decide
        have hreg02 : RegsPreserved bsOwClob s s2 := fun r hr => by
          rw [hregBO r (fun hm => hr (reg_mem_of_subset rfl hm)), hs1a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
            hregPre r (fun hm => hr (reg_mem_of_subset rfl hm))]
        have hs2_9 : s2.getReg .x9 = curBuf := (hreg02 .x9 (by decide)).trans h9
        have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 ow := by
          rw [hregBO .x19 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregPre .x19 (by decide), h19]
        have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 cnt := (hreg02 .x20 (by decide)).trans h20
        have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
        have hstPost := symRun_reloc bsSymOwPost bsIndepOwPost (bsSub 27 7 bsBlkOwPost rfl (by decide)) s2 hs2_pc'
          (by simp only [Result.obligs, bsSymOwPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                hs2_9, hs2_19, hsh5, bs_row_addr curBuf ow how_lt, bs_row_addr8 curBuf ow how_lt,
                bs_row_addr16 curBuf ow how_lt, BitVec.add_zero, and_true, true_and]
              refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                (simp only [ADDR_ROW_A, ADDR_ROW_B, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
        set s3 := bsSymOwPost.res.st.toState s2 (bsSymOwPost.res.pc.eval s2 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 27)) - 0x1000#64)) with hs3
        have hregPost : RegsPreserved [.x5, .x19] s2 s3 := SymState.regsPreserved (by decide) s2 _
        have hmemPost : MemEqOutside [(curBuf.toNat + 32 * ow, curBuf.toNat + 32 * (ow + 1))] s2 s3 := by
          rw [hs3]; apply SymState.memEqOutside s2 _
          intro kv hkv a ha; have h0 := ha (curBuf.toNat + 32 * ow, curBuf.toNat + 32 * (ow + 1)) (by simp)
          simp only [bsSymOwPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;>
            (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs2_9, hs2_19, hsh5,
               bs_row_addr curBuf ow how_lt, bs_row_addr8 curBuf ow how_lt, bs_row_addr16 curBuf ow how_lt,
               BitVec.add_zero] at heq
             have := congrArg BitVec.toNat heq
             rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
               (simp only [ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega))
        have hadd1 : BitVec.ofNat 64 ow + 1#64 = BitVec.ofNat 64 (ow + 1) := bv_ofNat_add ow 1
        have hultT : (BitVec.ofNat 64 (ow + 1)).ult (BitVec.ofNat 64 cnt) = true := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          simp [show ow + 1 < cnt by omega]
        have hs3_pc : s3.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 21) := by
          rw [hs3, SymState.toState_pc]
          simp only [bsSymOwPost.res, E.eval, BinOp.eval, CmpOp.eval, hs2_19, hs2_20, hadd1, hultT, ↓reduceIte]; decide
        have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 (ow + 1) := by
          rw [hs3, SymState.toState_getReg]; simp only [bsSymOwPost.res, RegFile.get, E.eval, BinOp.eval, hs2_19, hadd1]
        have hreg03 : RegsPreserved bsOwClob s s3 := fun reg hreg => by
          rw [hregPost reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hreg02 reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
        have hmem03 : MemEqOutside (bsOwWorkRanges ri curBuf ow (ow + 1) tap) s s3 := fun a ha => by
          have hH := ha (0x1000, 0x1060) (by unfold bsOwWorkRanges; cases tap <;> simp)
          have hO := ha (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 128) (by unfold bsOwWorkRanges; cases tap <;> simp)
          have hB := ha (curBuf.toNat + 32 * ow, curBuf.toNat + 32 * (ow + 1)) (by unfold bsOwWorkRanges; cases tap <;> simp)
          have hS := ha (BO_SP_FRAME.toNat, BS_SP_FRAME.toNat) (by unfold bsOwWorkRanges; cases tap <;> simp)
          rw [hmemPost a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hB),
            hmemBO a (fun rng hrng => by
              unfold bgsBuildOwnerMemRanges at hrng; cases htp : tap with
              | false =>
                simp only [htp, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl <;> [exact hH; exact hO; exact hS]
              | true =>
                have hN := ha (ADDR_NARR.toNat + 32 * bgsRoundNarrLo ri, ADDR_NARR.toNat + 32 * bgsRoundNarrHi ri)
                  (by unfold bsOwWorkRanges; simp [htp])
                simp only [htp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl | rfl <;> [exact hN; exact hH; exact hO; exact hS]),
            hmem1a a]
        have hne08 : curBuf + BitVec.ofNat 64 (32 * ow) ≠ curBuf + BitVec.ofNat 64 (32 * ow + 8) := by
          intro h; have := congrArg BitVec.toNat h; rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp [ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_add] at this; omega)
        have hne016 : curBuf + BitVec.ofNat 64 (32 * ow) ≠ curBuf + BitVec.ofNat 64 (32 * ow + 16) := by
          intro h; have := congrArg BitVec.toNat h; rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp [ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_add] at this; omega)
        have hne816 : curBuf + BitVec.ofNat 64 (32 * ow + 8) ≠ curBuf + BitVec.ofNat 64 (32 * ow + 16) := by
          intro h; have := congrArg BitVec.toNat h; rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp [ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_add] at this; omega)
        have hrowS3 : s3.getMem (curBuf + BitVec.ofNat 64 (32 * ow)) = r.root.1 ∧
            s3.getMem (curBuf + BitVec.ofNat 64 (32 * ow + 8)) = r.root.2.1.zeroExtend 64 ∧
            s3.getMem (curBuf + BitVec.ofNat 64 (32 * ow + 16)) = quint64 r.root.2.2 := by
          have ha8 : curBuf + BitVec.ofNat 64 (32 * ow) + 8#64 = curBuf + BitVec.ofNat 64 (32 * ow + 8) := by rw [BitVec.add_assoc, bv_ofNat_add]
          have ha16 : curBuf + BitVec.ofNat 64 (32 * ow) + 16#64 = curBuf + BitVec.ofNat 64 (32 * ow + 16) := by rw [BitVec.add_assoc, bv_ofNat_add]
          refine ⟨?_, ?_, ?_⟩
          · rw [hs3, SymState.toState_getMem]; simp only [bsSymOwPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs2_9, hs2_19, hsh5, bs_row_addr curBuf ow how_lt, ha8, ha16, BitVec.add_zero, if_neg hne016, if_neg hne08, ↓reduceIte, hs2_10]
          · rw [hs3, SymState.toState_getMem]; simp only [bsSymOwPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs2_9, hs2_19, hsh5, bs_row_addr curBuf ow how_lt, ha8, ha16, BitVec.add_zero, if_neg hne816, ↓reduceIte, hs2_11]
          · rw [hs3, SymState.toState_getMem]; simp only [bsSymOwPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs2_9, hs2_19, hsh5, bs_row_addr curBuf ow how_lt, ha8, ha16, BitVec.add_zero, ↓reduceIte, hs2_12]
        have h49 := (bgsRoundNarr_bounds ri).2
        have hdisj03 : ∀ rng ∈ bsOwWorkRanges ri curBuf ow (ow + 1) tap,
            16 ≤ rng.1 ∧ rng.2 ≤ RODATA_LO ∧ (rng.2 ≤ 0x1100 ∨ 0x1500 ≤ rng.1) ∧
            (rng.2 ≤ nextBuf.toNat ∨ nextBuf.toNat + 32 * 256 ≤ rng.1) := by
          intro rng hrng; unfold bsOwWorkRanges at hrng
          cases htp : tap with
          | false =>
            simp only [htp, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl <;> rcases hbufs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (simp only [ADDR_OSTACK, ADDR_ROW_A, ADDR_ROW_B, BO_SP_FRAME, BS_SP_FRAME, RODATA_LO, BitVec.toNat_ofNat]; omega)
          | true =>
            simp only [htp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl | rfl <;> rcases hbufs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (simp only [ADDR_OSTACK, ADDR_NARR, ADDR_ROW_A, ADDR_ROW_B, BO_SP_FRAME, BS_SP_FRAME, RODATA_LO, BitVec.toNat_ofNat]; omega)
        have hrest := ih (ow + 1) (by omega) s3 hs3_pc
          ((hreg03 .x2 (by decide)).trans hsp) ((hreg03 .x8 (by decide)).trans h8)
          ((hreg03 .x9 (by decide)).trans h9) ((hreg03 .x18 (by decide)).trans h18)
          hs3_19 ((hreg03 .x20 (by decide)).trans h20) ((hreg03 .x21 (by decide)).trans h21)
          (hsk.of_memEqOutside hmem03 (fun rng hrng => (hdisj03 rng hrng).1))
          (hro.of_memEqOutside hmem03 (fun rng hrng => (hdisj03 rng hrng).2.1))
          (hdec.of_memEqOutside hmem03 (fun rng hrng => (hdisj03 rng hrng).2.2.1))
          (fun hne => (hrow hne).of_memEqOutside hmem03
            (by rcases hnextBuf with rfl | rfl <;> decide) (fun rng hrng => (hdisj03 rng hrng).2.2.2))
        refine (SimRun.bind_flat (SimRun.steps_then hstPost hrest) (m₂ := 0)
          (fun t rest c2 hP2 _ => by
            obtain ⟨c2', ⟨ht_pc, hrowRest, hnarrRest, hsomeRest, hregRest, hmemRest, hc2_st, hc2_cyc, hc2_blk⟩, _, hc2_eq⟩ := hP2
            refine (SimRun.of_steps_val (fun idx => if idx = ow then r.root else rest.1 idx,
                if tap = true then some r else rest.2) (Steps.refl t)).conseq le_rfl ?_
            rintro t' res' c0 ⟨rfl, rfl, rfl⟩ _
            refine ⟨ht_pc, fun i hi1 hi2 => ?_, fun r' hr' => ?_,
              fun hle => by
                cases htp : tap with
                | true => simp
                | false =>
                  have hne : ow ≠ (bgsOwner d ri).addr := of_decide_eq_false htp
                  simpa using hsomeRest (by omega),
              fun reg hreg => (hregRest reg hreg).trans (hreg03 reg hreg),
              fun a ha => by
                have hH := ha (0x1000, 0x1060) (by unfold bsOwWorkRanges; cases decide (ow ≤ (bgsOwner d ri).addr) <;> simp)
                have hO := ha (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 128) (by unfold bsOwWorkRanges; cases decide (ow ≤ (bgsOwner d ri).addr) <;> simp)
                have hB := ha (curBuf.toNat + 32 * ow, curBuf.toNat + 32 * cnt) (by unfold bsOwWorkRanges; cases decide (ow ≤ (bgsOwner d ri).addr) <;> simp)
                have hS := ha (BO_SP_FRAME.toNat, BS_SP_FRAME.toNat) (by unfold bsOwWorkRanges; cases decide (ow ≤ (bgsOwner d ri).addr) <;> simp)
                rw [hmemRest a (fun rng hrng => by
                      unfold bsOwWorkRanges at hrng; cases hd1 : decide (ow + 1 ≤ (bgsOwner d ri).addr) with
                      | false =>
                        simp only [hd1, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                        rcases hrng with rfl | rfl | rfl | rfl <;> [exact hH; exact hO; omega; exact hS]
                      | true =>
                        have hle : ow ≤ (bgsOwner d ri).addr := by have := of_decide_eq_true hd1; omega
                        have hN := ha (ADDR_NARR.toNat + 32 * bgsRoundNarrLo ri, ADDR_NARR.toNat + 32 * bgsRoundNarrHi ri)
                          (by unfold bsOwWorkRanges; simp [hle])
                        simp only [hd1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                        rcases hrng with rfl | rfl | rfl | rfl | rfl <;> [exact hN; exact hH; exact hO; omega; exact hS]),
                    hmem03 a (fun rng hrng => by
                      unfold bsOwWorkRanges at hrng; cases htp : tap with
                      | false =>
                        simp only [htp, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                        rcases hrng with rfl | rfl | rfl | rfl <;> [exact hH; exact hO; omega; exact hS]
                      | true =>
                        have hle : ow ≤ (bgsOwner d ri).addr := by have := of_decide_eq_true htp; omega
                        have hN := ha (ADDR_NARR.toNat + 32 * bgsRoundNarrLo ri, ADDR_NARR.toNat + 32 * bgsRoundNarrHi ri)
                          (by unfold bsOwWorkRanges; simp [hle])
                        simp only [htp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                        rcases hrng with rfl | rfl | rfl | rfl | rfl <;> [exact hN; exact hH; exact hO; omega; exact hS])],
              by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, bsSymOwPre.res, bsSymOwPost.res] at hc1_st hc2_st ⊢; omega,
              by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, bsSymOwPre.res, bsSymOwPost.res] at hc1_cyc hc2_cyc ⊢; omega,
              by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc1_blk, hc2_blk]; ring⟩
            · by_cases hiEq : i = ow
              · subst hiEq; simp only [↓reduceIte]
                have hget : ∀ off : Nat, off < 24 →
                    t'.getMem (curBuf + BitVec.ofNat 64 (32 * i + off)) =
                      s3.getMem (curBuf + BitVec.ofNat 64 (32 * i + off)) := fun off hoff =>
                  hmemRest _ (fun rng hrng => by
                    have hto : (curBuf + BitVec.ofNat 64 (32 * i + off)).toNat = curBuf.toNat + 32 * i + off := by
                      rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp only [ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
                    rw [hto]; unfold bsOwWorkRanges at hrng
                    cases hd1 : decide (i + 1 ≤ (bgsOwner d ri).addr) with
                    | false =>
                      simp only [hd1, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl | rfl | rfl <;> rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                        (simp only [ADDR_OSTACK, ADDR_ROW_A, ADDR_ROW_B, BO_SP_FRAME, BS_SP_FRAME, BitVec.toNat_ofNat]; omega)
                    | true =>
                      simp only [hd1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl | rfl | rfl | rfl <;> rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                        (simp only [ADDR_OSTACK, ADDR_NARR, ADDR_ROW_A, ADDR_ROW_B, BO_SP_FRAME, BS_SP_FRAME, BitVec.toNat_ofNat]; omega))
                exact ⟨(hget 0 (by decide)).trans hrowS3.1, (hget 8 (by decide)).trans hrowS3.2.1, (hget 16 (by decide)).trans hrowS3.2.2⟩
              · simp only [hiEq, ↓reduceIte]; exact hrowRest i (by omega) hi2
            · cases htp : tap with
              | false => simp only [htp, Bool.false_eq_true, ↓reduceIte] at hr'; exact hnarrRest r' hr'
              | true =>
                simp only [htp, ↓reduceIte, Option.some.injEq] at hr'; subst hr'
                have howEq : ow = (bgsOwner d ri).addr := of_decide_eq_true htp
                have hgt : decide (ow + 1 ≤ (bgsOwner d ri).addr) = false := decide_eq_false (by omega)
                have hb2 : BgsRoundNarr s2 ri r := ⟨hs2_g htp, hs2_e htp⟩
                have hb3 : BgsRoundNarr s3 ri r := hb2.of_memEqOutside hmemPost (fun rng hrng => by
                  simp only [List.mem_singleton] at hrng; subst hrng
                  rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (right; simp only [ADDR_NARR, ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_ofNat]; omega))
                exact hb3.of_memEqOutside hmemRest (fun rng hrng => by
                  unfold bsOwWorkRanges at hrng
                  simp only [hgt, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl <;> rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                    (simp only [ADDR_OSTACK, ADDR_NARR, ADDR_ROW_A, ADDR_ROW_B, BO_SP_FRAME, BS_SP_FRAME, BitVec.toNat_ofNat]; omega)))).conseq
          (by simp only [bsSymOwPost.res]; omega) (fun _ _ _ h _ => h))).conseq
      (by simp only [bsSymOwPre.res]; omega) (fun _ _ _ h _ => h)

/-! ### Section 5: 12-Round Loop (`[12..38]` -> `[39]`) -/

private def bsRdClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31]

private def bsRdWorkRanges (rem : Nat) : List (Nat × Nat) :=
  let hi := if h : rem < 12 then bgsRoundNarrHi ⟨rem, h⟩ else 49
  [(0x1000, 0x1060),
   (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 128),
   (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * hi),
   (ADDR_ROW_A.toNat, ADDR_ROW_B.toNat + 32 * 256),
   (BO_SP_FRAME.toNat, BS_SP_FRAME.toNat)]

private def bsRoundSteps : Nat → Nat
  | 0 => 0
  | rem + 1 => (if rem = 0 then 32 else 256) * 25020 + 20 + bsRoundSteps rem

private def bsRoundCycles : Nat → Nat
  | 0 => 0
  | rem + 1 => (if rem = 0 then 32 else 256) * 120020 + 20 + bsRoundCycles rem

private theorem bsRoundSteps_12 : bsRoundSteps 12 ≤ 72200000 := by decide
private theorem bsRoundCycles_12 : bsRoundCycles 12 ≤ 346500000 := by decide

private theorem bs_rounds_spec (skSeed : Node) (d : HMsgDecoded) :
    ∀ (rem : Nat) (hrem : rem < 12) (curBuf nextBuf : Word)
      (_hbufs : (curBuf = ADDR_ROW_A ∧ nextBuf = ADDR_ROW_B) ∨ (curBuf = ADDR_ROW_B ∧ nextBuf = ADDR_ROW_A))
      (prevRow : Nat → NodeC) (acc : Fin 12 → BgsOwnerRes) (s : MachineState),
      s.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 12) →
      s.getReg .x2 = BS_SP_FRAME →
      s.getReg .x8 = BitVec.ofNat 64 rem →
      s.getReg .x9 = curBuf →
      s.getReg .x18 = nextBuf →
      SkSeedInMem s skSeed →
      RodataAt s →
      DecodedInMem s d →
      (rem ≠ 11 → RowBufHolds s nextBuf 256 prevRow) →
      (∀ r : Fin 12, rem < r.val → BgsRoundNarr s r (acc r)) →
      SimRun signImage s
        (bgsSignRoundsIdeal skSeed d (rem + 1) (by omega) prevRow acc)
        (bsRoundSteps (rem + 1))
        (fun t res c =>
          t.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 39) ∧
          t.getReg .x2 = BS_SP_FRAME ∧
          t.getReg .x18 = (if rem % 2 = 0 then curBuf else nextBuf) ∧
          RowBufHolds t (if rem % 2 = 0 then curBuf else nextBuf) 32 res.1 ∧
          (∀ r : Fin 12, BgsRoundNarr t r (res.2 r)) ∧
          RegsPreserved bsRdClob s t ∧
          MemEqOutside (bsRdWorkRanges rem) s t ∧
          c.steps ≤ bsRoundSteps (rem + 1) ∧
          c.cycles ≤ bsRoundCycles (rem + 1) ∧
          c.blocks = bgsRoundsBlocks (rem + 1)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ curBuf nextBuf hbufs prevRow acc s hpc hsp h8 h9 h18 hsk hro hdec hrow hacc
    set ri : Fin 12 := ⟨0, by decide⟩
    have hstChk := symRun_reloc bsSymRdChk bsIndepRdChk (bsSub 12 2 bsBlkRdChk rfl (by decide)) s hpc
      (by simp [Result.obligs, bsSymRdChk.res, Oblig.all])
    set s1 := bsSymRdChk.res.st.toState s (bsSymRdChk.res.pc.eval s + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 14) := by
      rw [hs1, SymState.toState_pc]; simp only [bsSymRdChk.res, E.eval, CmpOp.eval, h8]; decide
    have hregChk : RegsPreserved [.x20] s s1 := SymState.regsPreserved (by decide) s _
    have hmemChk : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bsMemNilRdChk s _
    have hst64 := symRun_reloc bsSymRd64 bsIndepRd64 (bsSub 14 1 bsBlkRd64 rfl (by decide)) s1 hs1_pc
      (by simp [Result.obligs, bsSymRd64.res, Oblig.all])
    set s2 := bsSymRd64.res.st.toState s1 (bsSymRd64.res.pc.eval s1 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs2
    have hs2_pc : s2.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 15) := by rw [hs2, SymState.toState_pc]; simp only [bsSymRd64.res, E.eval]; decide
    have hreg64 : RegsPreserved [.x20] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmem64 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil bsMemNilRd64 s1 _
    have hs2_8 : s2.getReg .x8 = 0#64 := by rw [hreg64 .x8 (by decide), hregChk .x8 (by decide), h8]
    have hstInit := symRun_reloc bsSymRdInit bsIndepRdInit (bsSub 15 6 bsBlkRdInit rfl (by decide)) s2 hs2_pc
      (by simp only [Result.obligs, bsSymRdInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs2_8]; decide)
    set s3 := bsSymRdInit.res.st.toState s2 (bsSymRdInit.res.pc.eval s2 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 21) := by rw [hs3, SymState.toState_pc]; simp only [bsSymRdInit.res, E.eval]; decide
    have hregInit : RegsPreserved [.x5, .x6, .x19, .x21] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemInit : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil bsMemNilRdInit s2 _
    have hmem03 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hmemInit, hmem64, hmemChk]
    have hreg03 : RegsPreserved [.x5, .x6, .x19, .x20, .x21] s s3 := fun reg hreg => by
      rw [hregInit reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
        hreg64 reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
        hregChk reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
    have hs3_20 : s3.getReg .x20 = 32#64 := by
      rw [hregInit .x20 (by decide), hs2, SymState.toState_getReg]; simp [bsSymRd64.res, RegFile.get, E.eval]
    have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 (bgsOwner d ri).addr := by
      rw [hs3, SymState.toState_getReg]
      simp only [bsSymRdInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_8,
        show (3#64 : Word).toNat % 64 = 3 from rfl, BitVec.add_zero]
      rw [show (0#64 <<< 3) + 0x1170#64 = ADDR_OWNERS + BitVec.ofNat 64 (8 * ri.val) by decide,
        hmem64, hmemChk]
      exact hdec.2.2.2.2.1 ri
    have how := bs_owners_spec skSeed d ri curBuf nextBuf hbufs prevRow 31 0 (by decide) s3 hs3_pc
      ((hreg03 .x2 (by decide)).trans hsp) ((hreg03 .x8 (by decide)).trans h8)
      ((hreg03 .x9 (by decide)).trans h9) ((hreg03 .x18 (by decide)).trans h18)
      (by rw [hs3, SymState.toState_getReg]; simp [bsSymRdInit.res, RegFile.get, E.eval])
      hs3_20 hs3_21
      (hsk.of_memEqOutside (fun a _ => hmem03 a) (ranges := []) (fun _ h => by cases h))
      (hro.of_memEqOutside (fun a _ => hmem03 a) (ranges := []) (fun _ h => by cases h))
      (hdec.of_memEqOutside (fun a _ => hmem03 a) (ranges := []) (fun _ h => by cases h))
      (fun hne => (hrow (by decide)).of_memEqOutside (fun a _ => hmem03 a)
        (by rcases hbufs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) (ranges := []) (fun _ h => by cases h))
    unfold bgsSignRoundsIdeal; dsimp only
    refine (SimRun.bind_flat (SimRun.steps_then ((hstChk.trans hst64).trans hstInit) how) (m₂ := 6)
      (fun s4 res c1 hP1 _ => by
        obtain ⟨c1', ⟨hs4_pc, hrow4, hnarr4, hsome4, hreg4, hmem4, hc1_st, hc1_cyc, hc1_blk⟩, _, hc1_eq⟩ := hP1
        have hstSw := symRun_reloc bsSymRdSwap bsIndepRdSwap (bsSub 34 5 bsBlkRdSwap rfl (by decide)) s4 hs4_pc
          (by simp [Result.obligs, bsSymRdSwap.res, Oblig.all])
        set t := bsSymRdSwap.res.st.toState s4 (bsSymRdSwap.res.pc.eval s4 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 34)) - 0x1000#64)) with ht
        have hregSw : RegsPreserved [.x5, .x8, .x9, .x18] s4 t := SymState.regsPreserved (by decide) s4 _
        have hmemSw : ∀ a, t.getMem a = s4.getMem a := SymState.memEq_of_nil bsMemNilRdSwap s4 _
        have hs4_8 : s4.getReg .x8 = 0#64 := (hreg4 .x8 (by decide)).trans ((hreg03 .x8 (by decide)).trans h8)
        have hs4_9 : s4.getReg .x9 = curBuf := (hreg4 .x9 (by decide)).trans ((hreg03 .x9 (by decide)).trans h9)
        have ht_pc : t.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 39) := by
          rw [ht, SymState.toState_pc]; simp only [bsSymRdSwap.res, E.eval, BinOp.eval, CmpOp.eval, hs4_8]; decide
        have hmemSt : MemEqOutside (bsRdWorkRanges 0) s t := fun a ha => by
          have hH := ha (0x1000, 0x1060) (by unfold bsRdWorkRanges; simp)
          have hO := ha (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 128) (by unfold bsRdWorkRanges; simp)
          have hN := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * bgsRoundNarrHi ri) (by unfold bsRdWorkRanges; simp [ri])
          have hR := ha (ADDR_ROW_A.toNat, ADDR_ROW_B.toNat + 32 * 256) (by unfold bsRdWorkRanges; simp)
          have hS := ha (BO_SP_FRAME.toNat, BS_SP_FRAME.toNat) (by unfold bsRdWorkRanges; simp)
          rw [hmemSw a, hmem4 a (fun rng hrng => by
            unfold bsOwWorkRanges at hrng
            simp only [Nat.zero_le, decide_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl | rfl
            · simp only [bgsRoundNarrLo, bgsRoundNarrHi, bgsEdgeBase, rowHasGuard, rowDepth, ri] at hN ⊢; omega
            · exact hH
            · exact hO
            · rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp only [ADDR_ROW_A, ADDR_ROW_B, ri, ↓reduceIte, BitVec.toNat_ofNat] at hR ⊢; omega)
            · exact hS), hmem03 a]
        have hres2_some : ∃ r0, res.2 = some r0 := Option.isSome_iff_exists.mp (hsome4 (Nat.zero_le _))
        refine (SimRun.of_steps_val (res.1, fun r => if r = ri then res.2.getD defaultBgsOwnerRes else acc r) hstSw).conseq
          (by simp only [bsSymRdSwap.res]; decide) ?_
        rintro t' out c0 ⟨rfl, rfl, rfl⟩ _
        refine ⟨ht_pc,
          (hregSw .x2 (by decide)).trans ((hreg4 .x2 (by decide)).trans ((hreg03 .x2 (by decide)).trans hsp)),
          by simp only [ht, SymState.toState_getReg, bsSymRdSwap.res, RegFile.get, E.eval, hs4_9]; rfl,
          fun i hi => by
            have hr := hrow4 i (Nat.zero_le _) hi
            exact ⟨(hmemSw _).trans hr.1, (hmemSw _).trans hr.2.1, (hmemSw _).trans hr.2.2⟩,
          fun r => ?_,
          fun reg hreg => by
            rw [hregSw reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
              hreg4 reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
              hreg03 reg (fun hm => hreg (reg_mem_of_subset rfl hm))],
          hmemSt,
          by rw [hc1_eq]; simp only [ExecCost.add, bsSymRdChk.res, bsSymRd64.res, bsSymRdInit.res, bsSymRdSwap.res] at hc1_st ⊢; simp only [bsRoundSteps, ↓reduceIte]; omega,
          by rw [hc1_eq]; simp only [ExecCost.add, bsSymRdChk.res, bsSymRd64.res, bsSymRdInit.res, bsSymRdSwap.res] at hc1_cyc ⊢; simp only [bsRoundCycles, ↓reduceIte]; omega,
          by rw [hc1_eq]; simp only [ExecCost.add, hc1_blk]; decide⟩
        · by_cases hEq : r = ri
          · subst hEq; simp only [↓reduceIte]
            obtain ⟨r0, hr0⟩ := hres2_some
            rw [hr0, Option.getD_some]
            have hb4 := hnarr4 r0 hr0
            exact hb4.of_memEqOutside (fun a _ => hmemSw a) (ranges := []) (fun _ h => by cases h)
          · simp only [hEq, ↓reduceIte]
            have hgt : 0 < r.val := by have : r.val ≠ 0 := fun h0 => hEq (Fin.ext h0); omega
            have hmono : bgsRoundNarrHi ⟨0, by decide⟩ ≤ bgsRoundNarrLo r := bgsRoundNarr_mono (r1 := ri) (r2 := r) hgt
            exact (hacc r hgt).of_memEqOutside hmemSt (fun rng hrng => by
              unfold bsRdWorkRanges at hrng
              simp only [Nat.zero_lt_succ, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
              have h49 := (bgsRoundNarr_bounds r).2
              rcases hrng with rfl | rfl | rfl | rfl | rfl <;>
                (simp only [ADDR_OSTACK, ADDR_NARR, ADDR_ROW_A, ADDR_ROW_B, BO_SP_FRAME, BS_SP_FRAME, BitVec.toNat_ofNat]; omega)))).conseq
      (by simp only [bsSymRdChk.res, bsSymRd64.res, bsSymRdInit.res, bsRoundSteps, ↓reduceIte]; omega)
      (fun _ _ _ h _ => h)
  | succ rem ih =>
    intro hrem curBuf nextBuf hbufs prevRow acc s hpc hsp h8 h9 h18 hsk hro hdec hrow hacc
    set ri : Fin 12 := ⟨rem + 1, hrem⟩
    have hstChk := symRun_reloc bsSymRdChk bsIndepRdChk (bsSub 12 2 bsBlkRdChk rfl (by decide)) s hpc
      (by simp [Result.obligs, bsSymRdChk.res, Oblig.all])
    set s1 := bsSymRdChk.res.st.toState s (bsSymRdChk.res.pc.eval s + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs1
    have hne0 : (BitVec.ofNat 64 (rem + 1) != 0#64) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at this; omega
    have hs1_pc : s1.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 15) := by
      rw [hs1, SymState.toState_pc]; simp only [bsSymRdChk.res, E.eval, CmpOp.eval, h8, hne0, ↓reduceIte]; decide
    have hregChk : RegsPreserved [.x20] s s1 := SymState.regsPreserved (by decide) s _
    have hmemChk : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bsMemNilRdChk s _
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 ri.val := by rw [hregChk .x8 (by decide), h8]
    have hstInit := symRun_reloc bsSymRdInit bsIndepRdInit (bsSub 15 6 bsBlkRdInit rfl (by decide)) s1 hs1_pc
      (by simp only [Result.obligs, bsSymRdInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hs1_8, show (3#64 : Word).toNat % 64 = 3 from rfl, bs_owner_addr ri, BitVec.add_zero]
          apply accessValid_of_nat <;> (simp only [ADDR_OWNERS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    set s2 := bsSymRdInit.res.st.toState s1 (bsSymRdInit.res.pc.eval s1 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs2
    have hs2_pc : s2.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 21) := by rw [hs2, SymState.toState_pc]; simp only [bsSymRdInit.res, E.eval]; decide
    have hregInit : RegsPreserved [.x5, .x6, .x19, .x21] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmemInit : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil bsMemNilRdInit s1 _
    have hmem02 : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [hmemInit, hmemChk]
    have hreg02 : RegsPreserved [.x5, .x6, .x19, .x20, .x21] s s2 := fun reg hreg => by
      rw [hregInit reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hregChk reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
    have hs2_20 : s2.getReg .x20 = 256#64 := by
      rw [hregInit .x20 (by decide), hs1, SymState.toState_getReg]; simp [bsSymRdChk.res, RegFile.get, E.eval]
    have hs2_21 : s2.getReg .x21 = BitVec.ofNat 64 (bgsOwner d ri).addr := by
      rw [hs2, SymState.toState_getReg]
      simp only [bsSymRdInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs1_8,
        show (3#64 : Word).toNat % 64 = 3 from rfl, bs_owner_addr ri, BitVec.add_zero, hmemChk]
      exact hdec.2.2.2.2.1 ri
    have hri_nz : ri.val ≠ 0 := by simp [ri]
    have how := bs_owners_spec skSeed d ri curBuf nextBuf hbufs prevRow 255 0 (by simp [ri]) s2 hs2_pc
      ((hreg02 .x2 (by decide)).trans hsp) ((hreg02 .x8 (by decide)).trans h8)
      ((hreg02 .x9 (by decide)).trans h9) ((hreg02 .x18 (by decide)).trans h18)
      (by rw [hs2, SymState.toState_getReg]; simp [bsSymRdInit.res, RegFile.get, E.eval])
      (by simpa [ri] using hs2_20) hs2_21
      (hsk.of_memEqOutside (fun a _ => hmem02 a) (ranges := []) (fun _ h => by cases h))
      (hro.of_memEqOutside (fun a _ => hmem02 a) (ranges := []) (fun _ h => by cases h))
      (hdec.of_memEqOutside (fun a _ => hmem02 a) (ranges := []) (fun _ h => by cases h))
      (fun hne => (hrow hne).of_memEqOutside (fun a _ => hmem02 a)
        (by rcases hbufs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) (ranges := []) (fun _ h => by cases h))
    unfold bgsSignRoundsIdeal; dsimp only
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine (SimRun.bind_flat (SimRun.steps_then (hstChk.trans hstInit) how) (m₂ := bsRoundSteps (rem + 1) + 6)
      (fun s3 res c1 hP1 _ => by
        obtain ⟨c1', ⟨hs3_pc, hrow3, hnarr3, hsome3, hreg3, hmem3, hc1_st, hc1_cyc, hc1_blk⟩, _, hc1_eq⟩ := hP1
        have hstSw := symRun_reloc bsSymRdSwap bsIndepRdSwap (bsSub 34 5 bsBlkRdSwap rfl (by decide)) s3 hs3_pc
          (by simp [Result.obligs, bsSymRdSwap.res, Oblig.all])
        set s4 := bsSymRdSwap.res.st.toState s3 (bsSymRdSwap.res.pc.eval s3 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 34)) - 0x1000#64)) with hs4
        have hregSw : RegsPreserved [.x5, .x8, .x9, .x18] s3 s4 := SymState.regsPreserved (by decide) s3 _
        have hmemSw : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil bsMemNilRdSwap s3 _
        have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (rem + 1) := (hreg3 .x8 (by decide)).trans ((hreg02 .x8 (by decide)).trans h8)
        have hs3_9 : s3.getReg .x9 = curBuf := (hreg3 .x9 (by decide)).trans ((hreg02 .x9 (by decide)).trans h9)
        have hs3_18 : s3.getReg .x18 = nextBuf := (hreg3 .x18 (by decide)).trans ((hreg02 .x18 (by decide)).trans h18)
        have hsub1 : BitVec.ofNat 64 (rem + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem := bv_add_neg_one (by omega)
        have hsltF : (BitVec.ofNat 64 rem).slt 0#64 = false := by
          have : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨
                 rem = 6 ∨ rem = 7 ∨ rem = 8 ∨ rem = 9 ∨ rem = 10 := by omega
          rcases this with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
        have hs4_pc : s4.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 12) := by
          rw [hs4, SymState.toState_pc]
          simp only [bsSymRdSwap.res, E.eval, BinOp.eval, CmpOp.eval, hs3_8, hsub1, hsltF, Bool.not_false, ↓reduceIte]; decide
        have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 rem := by
          rw [hs4, SymState.toState_getReg]; simp only [bsSymRdSwap.res, RegFile.get, E.eval, BinOp.eval, hs3_8, hsub1]
        have hs4_9 : s4.getReg .x9 = nextBuf := by
          rw [hs4, SymState.toState_getReg]; simp only [bsSymRdSwap.res, RegFile.get, E.eval, hs3_18]
        have hs4_18 : s4.getReg .x18 = curBuf := by
          rw [hs4, SymState.toState_getReg]; simp only [bsSymRdSwap.res, RegFile.get, E.eval, hs3_9]
        have hreg04 : RegsPreserved bsRdClob s s4 := fun reg hreg => by
          rw [hregSw reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
            hreg3 reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
            hreg02 reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
        have h49 := (bgsRoundNarr_bounds ri).2
        have hmem04 : MemEqOutside (bsOwWorkRanges ri curBuf 0 256 true) s s4 := fun a ha => by
          rw [hmemSw a, hmem3 a (by simpa [ri] using ha), hmem02 a]
        have hdisj04 : ∀ rng ∈ bsOwWorkRanges ri curBuf 0 256 true,
            16 ≤ rng.1 ∧ rng.2 ≤ RODATA_LO ∧ (rng.2 ≤ 0x1100 ∨ 0x1500 ≤ rng.1) := by
          intro rng hrng; unfold bsOwWorkRanges at hrng
          simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl <;> rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            (simp only [ADDR_OSTACK, ADDR_NARR, ADDR_ROW_A, ADDR_ROW_B, BO_SP_FRAME, BS_SP_FRAME, RODATA_LO, BitVec.toNat_ofNat]; omega)
        have hbufsSw : (nextBuf = ADDR_ROW_A ∧ curBuf = ADDR_ROW_B) ∨ (nextBuf = ADDR_ROW_B ∧ curBuf = ADDR_ROW_A) := by
          rcases hbufs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        have hres2_some : ∃ r0, res.2 = some r0 := Option.isSome_iff_exists.mp (hsome3 (Nat.zero_le _))
        have hacc4 : ∀ r : Fin 12, rem < r.val →
            BgsRoundNarr s4 r (if r = ri then res.2.getD defaultBgsOwnerRes else acc r) := fun r hr => by
          by_cases hEq : r = ri
          · subst hEq; simp only [↓reduceIte]
            obtain ⟨r0, hr0⟩ := hres2_some
            rw [hr0, Option.getD_some]
            exact (hnarr3 r0 hr0).of_memEqOutside (fun a _ => hmemSw a) (ranges := []) (fun _ h => by cases h)
          · simp only [hEq, ↓reduceIte]
            have hgt : ri.val < r.val := by have : r.val ≠ rem + 1 := fun h0 => hEq (Fin.ext h0); simp [ri]; omega
            have hmono := bgsRoundNarr_mono hgt
            exact (hacc r hgt).of_memEqOutside hmem04 (fun rng hrng => by
              unfold bsOwWorkRanges at hrng
              simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
              have hr49 := (bgsRoundNarr_bounds r).2
              rcases hrng with rfl | rfl | rfl | rfl | rfl <;> rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                (simp only [ADDR_OSTACK, ADDR_NARR, ADDR_ROW_A, ADDR_ROW_B, BO_SP_FRAME, BS_SP_FRAME, BitVec.toNat_ofNat]; omega))
        have hrest := ih (by omega) nextBuf curBuf hbufsSw res.1
          (fun r => if r = ri then res.2.getD defaultBgsOwnerRes else acc r) s4 hs4_pc
          ((hreg04 .x2 (by decide)).trans hsp) hs4_8 hs4_9 hs4_18
          (hsk.of_memEqOutside hmem04 (fun rng hrng => (hdisj04 rng hrng).1))
          (hro.of_memEqOutside hmem04 (fun rng hrng => (hdisj04 rng hrng).2.1))
          (hdec.of_memEqOutside hmem04 (fun rng hrng => (hdisj04 rng hrng).2.2))
          (fun _ i hi => by
            have hr := hrow3 i (Nat.zero_le _) (by simpa [ri] using hi)
            exact ⟨(hmemSw _).trans hr.1, (hmemSw _).trans hr.2.1, (hmemSw _).trans hr.2.2⟩)
          hacc4
        refine (SimRun.steps_then hstSw hrest).conseq (by simp only [bsSymRdSwap.res]; omega) ?_
        rintro t out c2 ⟨c2', ⟨ht_pc, ht_sp, ht_18, hrowT, haccT, hregRest, hmemRest, hc2_st, hc2_cyc, hc2_blk⟩, _, hc2_eq⟩ _
        have hpar : (if rem % 2 = 0 then nextBuf else curBuf) = (if (rem + 1) % 2 = 0 then curBuf else nextBuf) := by
          by_cases hev : rem % 2 = 0
          · have : (rem + 1) % 2 ≠ 0 := by omega
            simp [hev, this]
          · have : (rem + 1) % 2 = 0 := by omega
            simp [hev, this]
        rw [hpar] at ht_18 hrowT
        refine ⟨ht_pc, ht_sp, ht_18, hrowT, haccT,
          fun reg hreg => (hregRest reg hreg).trans (hreg04 reg hreg),
          fun a ha => by
            have hH := ha (0x1000, 0x1060) (by unfold bsRdWorkRanges; simp)
            have hO := ha (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 128) (by unfold bsRdWorkRanges; simp)
            have hN := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * bgsRoundNarrHi ri) (by unfold bsRdWorkRanges; simp [hrem, ri])
            have hR := ha (ADDR_ROW_A.toNat, ADDR_ROW_B.toNat + 32 * 256) (by unfold bsRdWorkRanges; simp)
            have hS := ha (BO_SP_FRAME.toNat, BS_SP_FRAME.toNat) (by unfold bsRdWorkRanges; simp)
            have hmono : bgsRoundNarrHi ⟨rem, by omega⟩ ≤ bgsRoundNarrHi ri := by
              have h1 := bgsRoundNarr_mono (r1 := ⟨rem, by omega⟩) (r2 := ri) (by simp [ri])
              have h2 := (bgsRoundNarr_bounds ri).1
              omega
            rw [hmemRest a (fun rng hrng => by
                  unfold bsRdWorkRanges at hrng
                  simp only [show rem < 12 by omega, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> [exact hH; exact hO; omega; exact hR; exact hS]),
                hmem04 a (fun rng hrng => by
                  unfold bsOwWorkRanges at hrng
                  simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl | rfl
                  · omega
                  · exact hH
                  · exact hO
                  · rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp only [ADDR_ROW_A, ADDR_ROW_B, BitVec.toNat_ofNat] at hR ⊢; omega)
                  · exact hS)],
          by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, bsSymRdChk.res, bsSymRdInit.res, bsSymRdSwap.res] at hc1_st hc2_st ⊢
             have hst_eq : bsRoundSteps (rem + 2) = 256 * 25020 + 20 + bsRoundSteps (rem + 1) := by rw [bsRoundSteps]; simp
             rw [hst_eq]; omega,
          by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, bsSymRdChk.res, bsSymRdInit.res, bsSymRdSwap.res] at hc1_cyc hc2_cyc ⊢
             have hcyc_eq : bsRoundCycles (rem + 2) = 256 * 120020 + 20 + bsRoundCycles (rem + 1) := by rw [bsRoundCycles]; simp
             rw [hcyc_eq]; omega,
          by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc1_blk, hc2_blk, bgsRoundsBlocks]
             have hmod : (rem + 1) % 12 = rem + 1 := Nat.mod_eq_of_lt hrem
             have hfin : (⟨(rem + 1) % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12) = ri := Fin.ext hmod
             simp only [hfin, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega⟩)).conseq
      (by simp only [bsSymRdChk.res, bsSymRdInit.res, bsRoundSteps, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega)
      (fun _ _ _ h _ => h)

/-! ### Section 6: BGS Top Merkle Tree (`[58..78]` and `[81..128]`) -/

private def bsTop5Clob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x28, .x29, .x30, .x31]

private theorem bs_top5_spec (tIdx : Word) (leaves : Nat → NodeC) :
    ∀ (rem p : Nat), p + (rem + 1) = 16 →
      ∀ (s : MachineState),
        s.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 58) →
        s.getReg .x18 = ADDR_ROW_B →
        s.getReg .x19 = BitVec.ofNat 64 p →
        s.getReg .x20 = 16#64 →
        s.getReg .x22 = tIdx →
        RowBufHolds s ADDR_ROW_B 32 leaves →
        SimRun signImage s
          (bgsTop5Ideal tIdx leaves (rem + 1) p)
          ((rem + 1) * 56)
          (fun t res c =>
            t.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 79) ∧
            (∀ i, p ≤ i → i < 16 →
              t.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i)) = (res i).1 ∧
              t.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + 8)) = (res i).2.1.zeroExtend 64 ∧
              t.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + 16)) = quint64 (res i).2.2) ∧
            RegsPreserved bsTop5Clob s t ∧
            MemEqOutside [(0x1000, 0x1060), (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * 32)] s t ∧
            c.steps ≤ (rem + 1) * 56 ∧
            c.cycles ≤ (rem + 1) * 200 ∧
            c.blocks = rem + 1) := by
  intro rem; induction rem with
  | zero =>
    intro p hsum s hpc h18 h19 h20 h22 hrow
    have hp_lt : p < 32 := by omega
    have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hstPre := symRun_reloc bsSymT5Pre bsIndepT5Pre (bsSub 58 11 bsBlkT5Pre rfl (by decide)) s hpc
      (by simp only [Result.obligs, bsSymT5Pre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            h18, h19, hsh6, bs_row_addr64 ADDR_ROW_B p hp_lt 0 (by decide),
            bs_row_addr64 ADDR_ROW_B p hp_lt 8 (by decide), bs_row_addr64 ADDR_ROW_B p hp_lt 16 (by decide),
            bs_row_addr64 ADDR_ROW_B p hp_lt 32 (by decide), bs_row_addr64 ADDR_ROW_B p hp_lt 40 (by decide),
            bs_row_addr64 ADDR_ROW_B p hp_lt 48 (by decide), BitVec.add_zero, and_true, true_and]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;>
            (simp only [ADDR_ROW_B, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    set s1 := bsSymT5Pre.res.st.toState s (bsSymT5Pre.res.pc.eval s + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 58)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 69) := by rw [hs1, SymState.toState_pc]; simp only [bsSymT5Pre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bsMemNilT5Pre s _
    have hfjM : fetch signImage s1 = some (.base (.JAL .x1 (-3856#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_bgs_sign 69 0x8f0ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJM := Steps.of_jal_ra hfjM
    set s1a := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-3856#21)) with hs1a
    have hrL := hrow (2 * p) (by omega)
    have hrR := hrow (2 * p + 1) (by omega)
    have hhm := hashMergeC_spec codeAt_SG_hash_merge_c s1a (by change s1.pc + _ = _; rw [hs1_pc]; decide)
      (w0BgsTopMerge 5 p) tIdx (leaves (2 * p)) (leaves (2 * p + 1))
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, h19, hsh12]; exact w0BgsTopMerge5_rv64 p hp_lt)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bsSymT5Pre.res, RegFile.get, E.eval, h22])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h19, hsh6, BitVec.add_zero]
          have h0 := bs_row_addr64 ADDR_ROW_B p hp_lt 0 (by decide); simp only [BitVec.add_zero, Nat.add_zero] at h0; rw [h0]
          simpa only [show 32 * (2 * p) = 64 * p by ring] using hrL.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h19, hsh6, bs_row_addr64 ADDR_ROW_B p hp_lt 8 (by decide)]
          simpa only [show 32 * (2 * p) + 8 = 64 * p + 8 by ring] using hrL.2.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h19, hsh6, bs_row_addr64 ADDR_ROW_B p hp_lt 16 (by decide)]
          simpa only [show 32 * (2 * p) + 16 = 64 * p + 16 by ring] using hrL.2.2)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h19, hsh6, bs_row_addr64 ADDR_ROW_B p hp_lt 32 (by decide)]
          simpa only [show 32 * (2 * p + 1) = 64 * p + 32 by ring] using hrR.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h19, hsh6, bs_row_addr64 ADDR_ROW_B p hp_lt 40 (by decide)]
          simpa only [show 32 * (2 * p + 1) + 8 = 64 * p + 40 by ring] using hrR.2.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h19, hsh6, bs_row_addr64 ADDR_ROW_B p hp_lt 48 (by decide)]
          simpa only [show 32 * (2 * p + 1) + 16 = 64 * p + 48 by ring] using hrR.2.2)
    unfold bgsTop5Ideal
    refine (SimRun.bind_flat (SimRun.steps_then (hstPre.trans hstJM) hhm) (m₂ := 25)
      (fun s2 ans c1 hP1 _ => by
        obtain ⟨c1', ⟨hs2_pc, hm0, hm8, hm16, hm24, hregM, hmemM, rfl⟩, _, hc1_eq⟩ := hP1
        have hs2_pc' : s2.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 70) := by rw [hs2_pc, hs1a, jal_getReg_x1, hs1_pc]; decide
        have hfjH : fetch signImage s2 = some (.base (.JAL .x1 (-3920#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_bgs_sign 70 0x8b0ff0ef#32 rfl s2 hs2_pc']; rfl
        have hstJH := Steps.of_jal_ra hfjH
        set s2a := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 (-3920#21)) with hs2a
        obtain ⟨s3, hstH, hs3_pc, hs3_10, hs3_11, hs3_12, hregH, hmemH⟩ :=
          houtNodeM_spec codeAt_SG_hout_nodem s2a (by change s2.pc + _ = _; rw [hs2_pc']; decide) ans hm0 hm8 hm16 hm24
        have hs3_pc' : s3.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 71) := by rw [hs3_pc, hs2a, jal_getReg_x1, hs2_pc']; decide
        have hreg03 : RegsPreserved bsTop5Clob s s3 := fun reg hreg => by
          rw [hregH reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hs2a, jal_getReg_ne _ _ _ (fun h => hreg (by subst h; decide)),
            hregM reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hs1a, jal_getReg_ne _ _ _ (fun h => hreg (by subst h; decide)),
            hregPre reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
        have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 p := by
          rw [hregH .x19 (by decide), hs2a, jal_getReg_ne _ _ _ (by decide), hregM .x19 (by decide),
            hs1a, jal_getReg_ne _ _ _ (by decide), hregPre .x19 (by decide), h19]
        have hs3_20 : s3.getReg .x20 = 16#64 := (hreg03 .x20 (by decide)).trans h20
        have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
        have ha0 := bs_top_addr32_fold p hp_lt 0 (by decide); simp only [Nat.add_zero] at ha0
        have ha8 := bs_top_addr32_fold p hp_lt 8 (by decide)
        have ha16 := bs_top_addr32_fold p hp_lt 16 (by decide)
        have hstPost := symRun_reloc bsSymT5Post bsIndepT5Post (bsSub 71 8 bsBlkT5Post rfl (by decide)) s3 hs3_pc'
          (by simp only [Result.obligs, bsSymT5Post.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, and_true, true_and]
              refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_TOP, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
        set t := bsSymT5Post.res.st.toState s3 (bsSymT5Post.res.pc.eval s3 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 71)) - 0x1000#64)) with ht
        have hregPost : RegsPreserved [.x5, .x6, .x19] s3 t := SymState.regsPreserved (by decide) s3 _
        have hmemPost : MemEqOutside [(ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * (p + 1))] s3 t := by
          rw [ht]; apply SymState.memEqOutside s3 _
          intro kv hkv a ha; have h0 := ha (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * (p + 1)) (by simp)
          simp only [bsSymT5Post.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;>
            (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero] at heq
             have := congrArg BitVec.toNat heq; simp only [ADDR_TOP, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
        have hadd1 : BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) := bv_ofNat_add p 1
        have hultF : (BitVec.ofNat 64 (p + 1)).ult 16#64 = false := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; simp [show ¬ p + 1 < 16 by omega]
        have ht_pc : t.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 79) := by
          rw [ht, SymState.toState_pc]
          simp only [bsSymT5Post.res, E.eval, BinOp.eval, CmpOp.eval, hs3_19, hs3_20, hadd1, hultF, Bool.false_eq_true, ↓reduceIte]; decide
        have hne08 : ADDR_TOP + BitVec.ofNat 64 (32 * p) ≠ ADDR_TOP + BitVec.ofNat 64 (32 * p + 8) := by
          intro h; have := congrArg BitVec.toNat h; simp [ADDR_TOP, BitVec.toNat_add] at this; omega
        have hne016 : ADDR_TOP + BitVec.ofNat 64 (32 * p) ≠ ADDR_TOP + BitVec.ofNat 64 (32 * p + 16) := by
          intro h; have := congrArg BitVec.toNat h; simp [ADDR_TOP, BitVec.toNat_add] at this; omega
        have hne816 : ADDR_TOP + BitVec.ofNat 64 (32 * p + 8) ≠ ADDR_TOP + BitVec.ofNat 64 (32 * p + 16) := by
          intro h; have := congrArg BitVec.toNat h; simp [ADDR_TOP, BitVec.toNat_add] at this; omega
        have htopT : t.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * p)) = (loNodeM ans).1 ∧
            t.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * p + 8)) = (loNodeM ans).2.1.zeroExtend 64 ∧
            t.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * p + 16)) = quint64 (loNodeM ans).2.2 := by
          refine ⟨?_, ?_, ?_⟩
          · rw [ht, SymState.toState_getMem]; simp only [bsSymT5Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, if_neg hne016, if_neg hne08, ↓reduceIte, hs3_10]
          · rw [ht, SymState.toState_getMem]; simp only [bsSymT5Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, if_neg hne816, ↓reduceIte, hs3_11]
          · rw [ht, SymState.toState_getMem]; simp only [bsSymT5Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, ↓reduceIte, hs3_12]
        refine (SimRun.of_steps_val (fun idx => if idx = p then loNodeM ans else zeroNodeM)
          ((hstJH.trans hstH).trans hstPost)).conseq (by simp only [bsSymT5Post.res]; decide) ?_
        rintro t' res' c0 ⟨rfl, rfl, rfl⟩ _
        refine ⟨ht_pc, fun i hi1 hi2 => by
            have hiEq : i = p := by omega
            subst hiEq; simp only [↓reduceIte]; exact htopT,
          fun reg hreg => (hregPost reg (fun hm => hreg (reg_mem_of_subset rfl hm))).trans (hreg03 reg hreg),
          fun a ha => by
            have hH := ha (0x1000, 0x1060) (by simp)
            have hT := ha (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * 32) (by simp)
            rw [hmemPost a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
              hmemH a, hs2a, jal_getMem, hmemM a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact hH),
              hs1a, jal_getMem, hmemPre a],
          by rw [hc1_eq]; simp only [ExecCost.add, bsSymT5Pre.res, bsSymT5Post.res]; omega,
          by rw [hc1_eq]; simp only [ExecCost.add, bsSymT5Pre.res, bsSymT5Post.res, ORACLE_QUERY_RISCV_CYCLES]; omega,
          by rw [hc1_eq]; simp only [ExecCost.add]⟩)).conseq
      (by simp only [bsSymT5Pre.res]; omega) (fun _ _ _ h _ => h)
  | succ rem ih =>
    intro p hsum s hpc h18 h19 h20 h22 hrow
    have hp_lt : p < 32 := by omega
    have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hstPre := symRun_reloc bsSymT5Pre bsIndepT5Pre (bsSub 58 11 bsBlkT5Pre rfl (by decide)) s hpc
      (by simp only [Result.obligs, bsSymT5Pre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            h18, h19, hsh6, bs_row_addr64 ADDR_ROW_B p hp_lt 0 (by decide),
            bs_row_addr64 ADDR_ROW_B p hp_lt 8 (by decide), bs_row_addr64 ADDR_ROW_B p hp_lt 16 (by decide),
            bs_row_addr64 ADDR_ROW_B p hp_lt 32 (by decide), bs_row_addr64 ADDR_ROW_B p hp_lt 40 (by decide),
            bs_row_addr64 ADDR_ROW_B p hp_lt 48 (by decide), BitVec.add_zero, and_true, true_and]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;>
            (simp only [ADDR_ROW_B, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    set s1 := bsSymT5Pre.res.st.toState s (bsSymT5Pre.res.pc.eval s + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 58)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 69) := by rw [hs1, SymState.toState_pc]; simp only [bsSymT5Pre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bsMemNilT5Pre s _
    have hfjM : fetch signImage s1 = some (.base (.JAL .x1 (-3856#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_bgs_sign 69 0x8f0ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJM := Steps.of_jal_ra hfjM
    set s1a := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-3856#21)) with hs1a
    have hrL := hrow (2 * p) (by omega)
    have hrR := hrow (2 * p + 1) (by omega)
    have hhm := hashMergeC_spec codeAt_SG_hash_merge_c s1a (by change s1.pc + _ = _; rw [hs1_pc]; decide)
      (w0BgsTopMerge 5 p) tIdx (leaves (2 * p)) (leaves (2 * p + 1))
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, h19, hsh12]; exact w0BgsTopMerge5_rv64 p hp_lt)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bsSymT5Pre.res, RegFile.get, E.eval, h22])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h19, hsh6, BitVec.add_zero]
          have h0 := bs_row_addr64 ADDR_ROW_B p hp_lt 0 (by decide); simp only [BitVec.add_zero, Nat.add_zero] at h0; rw [h0]
          simpa only [show 32 * (2 * p) = 64 * p by ring] using hrL.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h19, hsh6, bs_row_addr64 ADDR_ROW_B p hp_lt 8 (by decide)]
          simpa only [show 32 * (2 * p) + 8 = 64 * p + 8 by ring] using hrL.2.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h19, hsh6, bs_row_addr64 ADDR_ROW_B p hp_lt 16 (by decide)]
          simpa only [show 32 * (2 * p) + 16 = 64 * p + 16 by ring] using hrL.2.2)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h19, hsh6, bs_row_addr64 ADDR_ROW_B p hp_lt 32 (by decide)]
          simpa only [show 32 * (2 * p + 1) = 64 * p + 32 by ring] using hrR.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h19, hsh6, bs_row_addr64 ADDR_ROW_B p hp_lt 40 (by decide)]
          simpa only [show 32 * (2 * p + 1) + 8 = 64 * p + 40 by ring] using hrR.2.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymT5Pre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h19, hsh6, bs_row_addr64 ADDR_ROW_B p hp_lt 48 (by decide)]
          simpa only [show 32 * (2 * p + 1) + 16 = 64 * p + 48 by ring] using hrR.2.2)
    unfold bgsTop5Ideal
    refine (SimRun.bind_flat (SimRun.steps_then (hstPre.trans hstJM) hhm) (m₂ := (rem + 1) * 56 + 25)
      (fun s2 ans c1 hP1 _ => by
        obtain ⟨c1', ⟨hs2_pc, hm0, hm8, hm16, hm24, hregM, hmemM, rfl⟩, _, hc1_eq⟩ := hP1
        have hs2_pc' : s2.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 70) := by rw [hs2_pc, hs1a, jal_getReg_x1, hs1_pc]; decide
        have hfjH : fetch signImage s2 = some (.base (.JAL .x1 (-3920#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_bgs_sign 70 0x8b0ff0ef#32 rfl s2 hs2_pc']; rfl
        have hstJH := Steps.of_jal_ra hfjH
        set s2a := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 (-3920#21)) with hs2a
        obtain ⟨s3, hstH, hs3_pc, hs3_10, hs3_11, hs3_12, hregH, hmemH⟩ :=
          houtNodeM_spec codeAt_SG_hout_nodem s2a (by change s2.pc + _ = _; rw [hs2_pc']; decide) ans hm0 hm8 hm16 hm24
        have hs3_pc' : s3.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 71) := by rw [hs3_pc, hs2a, jal_getReg_x1, hs2_pc']; decide
        have hreg03 : RegsPreserved bsTop5Clob s s3 := fun reg hreg => by
          rw [hregH reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hs2a, jal_getReg_ne _ _ _ (fun h => hreg (by subst h; decide)),
            hregM reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hs1a, jal_getReg_ne _ _ _ (fun h => hreg (by subst h; decide)),
            hregPre reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
        have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 p := by
          rw [hregH .x19 (by decide), hs2a, jal_getReg_ne _ _ _ (by decide), hregM .x19 (by decide),
            hs1a, jal_getReg_ne _ _ _ (by decide), hregPre .x19 (by decide), h19]
        have hs3_20 : s3.getReg .x20 = 16#64 := (hreg03 .x20 (by decide)).trans h20
        have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
        have ha0 := bs_top_addr32_fold p hp_lt 0 (by decide); simp only [Nat.add_zero] at ha0
        have ha8 := bs_top_addr32_fold p hp_lt 8 (by decide)
        have ha16 := bs_top_addr32_fold p hp_lt 16 (by decide)
        have hstPost := symRun_reloc bsSymT5Post bsIndepT5Post (bsSub 71 8 bsBlkT5Post rfl (by decide)) s3 hs3_pc'
          (by simp only [Result.obligs, bsSymT5Post.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, and_true, true_and]
              refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_TOP, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
        set s4 := bsSymT5Post.res.st.toState s3 (bsSymT5Post.res.pc.eval s3 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 71)) - 0x1000#64)) with hs4
        have hregPost : RegsPreserved [.x5, .x6, .x19] s3 s4 := SymState.regsPreserved (by decide) s3 _
        have hmemPost : MemEqOutside [(ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * (p + 1))] s3 s4 := by
          rw [hs4]; apply SymState.memEqOutside s3 _
          intro kv hkv a ha; have h0 := ha (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * (p + 1)) (by simp)
          simp only [bsSymT5Post.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;>
            (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero] at heq
             have := congrArg BitVec.toNat heq; simp only [ADDR_TOP, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
        have hadd1 : BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) := bv_ofNat_add p 1
        have hultT : (BitVec.ofNat 64 (p + 1)).ult 16#64 = true := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; simp [show p + 1 < 16 by omega]
        have hs4_pc : s4.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 58) := by
          rw [hs4, SymState.toState_pc]
          simp only [bsSymT5Post.res, E.eval, BinOp.eval, CmpOp.eval, hs3_19, hs3_20, hadd1, hultT, ↓reduceIte]; decide
        have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 (p + 1) := by
          rw [hs4, SymState.toState_getReg]; simp only [bsSymT5Post.res, RegFile.get, E.eval, BinOp.eval, hs3_19, hadd1]
        have hreg04 : RegsPreserved bsTop5Clob s s4 := fun reg hreg =>
          (hregPost reg (fun hm => hreg (reg_mem_of_subset rfl hm))).trans (hreg03 reg hreg)
        have hmem04 : MemEqOutside [(0x1000, 0x1060), (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * (p + 1))] s s4 := fun a ha => by
          have hH := ha (0x1000, 0x1060) (by simp)
          have hT := ha (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * (p + 1)) (by simp)
          rw [hmemPost a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hT),
            hmemH a, hs2a, jal_getMem, hmemM a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact hH),
            hs1a, jal_getMem, hmemPre a]
        have hne08 : ADDR_TOP + BitVec.ofNat 64 (32 * p) ≠ ADDR_TOP + BitVec.ofNat 64 (32 * p + 8) := by
          intro h; have := congrArg BitVec.toNat h; simp [ADDR_TOP, BitVec.toNat_add] at this; omega
        have hne016 : ADDR_TOP + BitVec.ofNat 64 (32 * p) ≠ ADDR_TOP + BitVec.ofNat 64 (32 * p + 16) := by
          intro h; have := congrArg BitVec.toNat h; simp [ADDR_TOP, BitVec.toNat_add] at this; omega
        have hne816 : ADDR_TOP + BitVec.ofNat 64 (32 * p + 8) ≠ ADDR_TOP + BitVec.ofNat 64 (32 * p + 16) := by
          intro h; have := congrArg BitVec.toNat h; simp [ADDR_TOP, BitVec.toNat_add] at this; omega
        have htopS4 : s4.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * p)) = (loNodeM ans).1 ∧
            s4.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * p + 8)) = (loNodeM ans).2.1.zeroExtend 64 ∧
            s4.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * p + 16)) = quint64 (loNodeM ans).2.2 := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hs4, SymState.toState_getMem]; simp only [bsSymT5Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, if_neg hne016, if_neg hne08, ↓reduceIte, hs3_10]
          · rw [hs4, SymState.toState_getMem]; simp only [bsSymT5Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, if_neg hne816, ↓reduceIte, hs3_11]
          · rw [hs4, SymState.toState_getMem]; simp only [bsSymT5Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, ↓reduceIte, hs3_12]
        have hrow4 : RowBufHolds s4 ADDR_ROW_B 32 leaves :=
          hrow.of_memEqOutside hmem04 (by decide) (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> (simp only [ADDR_ROW_B, ADDR_TOP, BitVec.toNat_ofNat]; omega))
        have hrest := ih (p + 1) (by omega) s4 hs4_pc
          ((hreg04 .x18 (by decide)).trans h18) hs4_19 ((hreg04 .x20 (by decide)).trans h20)
          ((hreg04 .x22 (by decide)).trans h22) hrow4
        refine (SimRun.bind_flat (SimRun.steps_then ((hstJH.trans hstH).trans hstPost) hrest) (m₂ := 0)
          (fun t rest c2 hP2 _ => by
            obtain ⟨c2', ⟨ht_pc, htopRest, hregRest, hmemRest, hc2_st, hc2_cyc, hc2_blk⟩, _, hc2_eq⟩ := hP2
            refine (SimRun.of_steps_val (fun idx => if idx = p then loNodeM ans else rest idx)
              (Steps.refl t)).conseq le_rfl ?_
            rintro t' res' c0 ⟨rfl, rfl, rfl⟩ _
            refine ⟨ht_pc, fun i hi1 hi2 => ?_,
              fun reg hreg => (hregRest reg hreg).trans (hreg04 reg hreg),
              fun a ha => by
                have hH := ha (0x1000, 0x1060) (by simp)
                have hT := ha (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * 32) (by simp)
                rw [hmemRest a (fun rng hrng => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl <;> [exact hH; omega]),
                    hmem04 a (fun rng hrng => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl <;> [exact hH; omega])],
              by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, bsSymT5Pre.res, bsSymT5Post.res] at hc2_st ⊢; omega,
              by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, bsSymT5Pre.res, bsSymT5Post.res, ORACLE_QUERY_RISCV_CYCLES] at hc2_cyc ⊢; omega,
              by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc2_blk]; omega⟩
            · by_cases hiEq : i = p
              · subst hiEq; simp only [↓reduceIte]
                have hget : ∀ off : Nat, off < 24 →
                    t'.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + off)) =
                      s4.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + off)) := fun off hoff =>
                  hmemRest _ (fun rng hrng => by
                    have hto : (ADDR_TOP + BitVec.ofNat 64 (32 * i + off)).toNat = ADDR_TOP.toNat + 32 * i + off := by
                      simp only [ADDR_TOP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                    rw [hto]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl <;> (simp only [ADDR_TOP, BitVec.toNat_ofNat]; omega))
                exact ⟨(hget 0 (by decide)).trans htopS4.1, (hget 8 (by decide)).trans htopS4.2.1, (hget 16 (by decide)).trans htopS4.2.2⟩
              · simp only [hiEq, ↓reduceIte]; exact htopRest i (by omega) hi2)).conseq
          (by simp only [bsSymT5Post.res]; omega) (fun _ _ _ h _ => h))).conseq
      (by simp only [bsSymT5Pre.res]; omega) (fun _ _ _ h _ => h)

private theorem bs_topPair_spec (tIdx : Word) (s0 : Nat) (hs0 : s0 < 3) (cur : Nat → NodeM) :
    let cnt := 2 ^ (3 - s0)
    ∀ (rem p : Nat), p + (rem + 1) = cnt →
      ∀ (s : MachineState),
        s.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 99) →
        s.getReg .x8 = BitVec.ofNat 64 s0 →
        s.getReg .x19 = BitVec.ofNat 64 p →
        s.getReg .x20 = BitVec.ofNat 64 cnt →
        s.getReg .x22 = tIdx →
        (∀ i, 2 * p ≤ i → i < 2 * cnt →
          s.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i)) = (cur i).1 ∧
          s.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + 8)) = (cur i).2.1.zeroExtend 64 ∧
          s.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + 16)) = quint64 (cur i).2.2) →
        SimRun signImage s
          (bgsTopPairIdeal tIdx (3 - s0) cur (rem + 1) p)
          ((rem + 1) * 68)
          (fun t res c =>
            t.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 127) ∧
            (∀ i, p ≤ i → i < cnt →
              t.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i)) = (res i).1 ∧
              t.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + 8)) = (res i).2.1.zeroExtend 64 ∧
              t.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + 16)) = quint64 (res i).2.2) ∧
            RegsPreserved bsTop5Clob s t ∧
            MemEqOutside [(0x1000, 0x1060), (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * cnt)] s t ∧
            c.steps ≤ (rem + 1) * 68 ∧
            c.cycles ≤ (rem + 1) * 240 ∧
            c.blocks = rem + 1) := by
  intro cnt rem; induction rem with
  | zero =>
    intro p hsum s hpc h8 h19 h20 h22 htop
    have hcnt_le : cnt ≤ 16 := by
      dsimp only [cnt]; have : 3 - s0 ≤ 4 := by omega
      exact Nat.pow_le_pow_right (by decide) this
    have hp_lt : p < 16 := by omega
    have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
    have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hstPre := symRun_reloc bsSymTMPre bsIndepTMPre (bsSub 99 16 bsBlkTMPre rfl (by decide)) s hpc
      (by simp only [Result.obligs, bsSymTMPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            h19, hsh6, bs_top_addr64_fold p hp_lt 0 (by decide), bs_top_addr64_fold p hp_lt 8 (by decide),
            bs_top_addr64_fold p hp_lt 16 (by decide), bs_top_addr64_fold p hp_lt 32 (by decide),
            bs_top_addr64_fold p hp_lt 40 (by decide), bs_top_addr64_fold p hp_lt 48 (by decide), BitVec.add_zero]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;>
            (simp only [ADDR_TOP, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    set s1 := bsSymTMPre.res.st.toState s (bsSymTMPre.res.pc.eval s + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 99)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 115) := by rw [hs1, SymState.toState_pc]; simp only [bsSymTMPre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bsMemNilTMPre s _
    have hfjM : fetch signImage s1 = some (.base (.JAL .x1 (-3976#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_bgs_sign 115 0x878ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJM := Steps.of_jal_ra hfjM
    set s1a := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-3976#21)) with hs1a
    have hrL := htop (2 * p) le_rfl (by omega)
    have hrR := htop (2 * p + 1) (by omega) (by omega)
    have hhm := hashMergeM_spec codeAt_SG_hash_merge_m s1a (by change s1.pc + _ = _; rw [hs1_pc]; decide)
      (w0BgsTopMerge (3 - s0) p) tIdx (cur (2 * p)) (cur (2 * p + 1))
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, h8, h19, hsh8, hsh12]
          exact w0BgsTopMerge_rv64 s0 p (by omega) (by omega))
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bsSymTMPre.res, RegFile.get, E.eval, h22])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h19, hsh6, BitVec.add_zero]
          have h0 := bs_top_addr64_fold p hp_lt 0 (by decide); simp only [Nat.add_zero] at h0; rw [h0]
          simpa only [show 32 * (2 * p) = 64 * p by ring] using hrL.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h19, hsh6, bs_top_addr64_fold p hp_lt 8 (by decide)]
          simpa only [show 32 * (2 * p) + 8 = 64 * p + 8 by ring] using hrL.2.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h19, hsh6, bs_top_addr64_fold p hp_lt 16 (by decide)]
          simpa only [show 32 * (2 * p) + 16 = 64 * p + 16 by ring] using hrL.2.2)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h19, hsh6, bs_top_addr64_fold p hp_lt 32 (by decide)]
          simpa only [show 32 * (2 * p + 1) = 64 * p + 32 by ring] using hrR.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h19, hsh6, bs_top_addr64_fold p hp_lt 40 (by decide)]
          simpa only [show 32 * (2 * p + 1) + 8 = 64 * p + 40 by ring] using hrR.2.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h19, hsh6, bs_top_addr64_fold p hp_lt 48 (by decide)]
          simpa only [show 32 * (2 * p + 1) + 16 = 64 * p + 48 by ring] using hrR.2.2)
    unfold bgsTopPairIdeal
    refine (SimRun.bind_flat (SimRun.steps_then (hstPre.trans hstJM) hhm) (m₂ := 30)
      (fun s2 ans c1 hP1 _ => by
        obtain ⟨c1', ⟨hs2_pc, hm0, hm8, hm16, hm24, hregM, hmemM, rfl⟩, _, hc1_eq⟩ := hP1
        have hs2_pc' : s2.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 116) := by rw [hs2_pc, hs1a, jal_getReg_x1, hs1_pc]; decide
        have hstChk := symRun_reloc bsSymTMChk bsIndepTMChk (bsSub 116 2 bsBlkTMChk rfl (by decide)) s2 hs2_pc'
          (by simp [Result.obligs, bsSymTMChk.res, Oblig.all])
        set s2b := bsSymTMChk.res.st.toState s2 (bsSymTMChk.res.pc.eval s2 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 116)) - 0x1000#64)) with hs2b
        have hregChk : RegsPreserved [.x5] s2 s2b := SymState.regsPreserved (by decide) s2 _
        have hmemChk : ∀ a, s2b.getMem a = s2.getMem a := SymState.memEq_of_nil bsMemNilTMChk s2 _
        have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 s0 := by
          rw [hregM .x8 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregPre .x8 (by decide), h8]
        have hne4 : (BitVec.ofNat 64 s0 == 3#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), show (3#64 : Word).toNat = 3 from rfl] at this; omega
        have hs2b_pc : s2b.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 118) := by
          rw [hs2b, SymState.toState_pc]; simp only [bsSymTMChk.res, E.eval, CmpOp.eval, hs2_8, hne4, Bool.false_eq_true, ↓reduceIte]; decide
        have hfjH : fetch signImage s2b = some (.base (.JAL .x1 (-4112#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_bgs_sign 118 0xff1fe0ef#32 rfl s2b hs2b_pc]; rfl
        have hstJH := Steps.of_jal_ra hfjH
        set s2a := (s2b.setReg .x1 (s2b.pc + 4#64)).setPC (s2b.pc + signExtend21 (-4112#21)) with hs2a
        obtain ⟨s3, hstH, hs3_pc, hs3_10, hs3_11, hs3_12, hregH, hmemH⟩ :=
          houtNodeM_spec codeAt_SG_hout_nodem s2a (by change s2b.pc + _ = _; rw [hs2b_pc]; decide) ans
            (by rw [hs2a, jal_getMem, hmemChk]; exact hm0) (by rw [hs2a, jal_getMem, hmemChk]; exact hm8)
            (by rw [hs2a, jal_getMem, hmemChk]; exact hm16) (by rw [hs2a, jal_getMem, hmemChk]; exact hm24)
        have hs3_pc' : s3.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 119) := by rw [hs3_pc, hs2a, jal_getReg_x1, hs2b_pc]; decide
        have hreg03 : RegsPreserved bsTop5Clob s s3 := fun reg hreg => by
          rw [hregH reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hs2a, jal_getReg_ne _ _ _ (fun h => hreg (by subst h; decide)),
            hregChk reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
            hregM reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hs1a, jal_getReg_ne _ _ _ (fun h => hreg (by subst h; decide)),
            hregPre reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
        have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 p := by
          rw [hregH .x19 (by decide), hs2a, jal_getReg_ne _ _ _ (by decide), hregChk .x19 (by decide),
            hregM .x19 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregPre .x19 (by decide), h19]
        have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 cnt := (hreg03 .x20 (by decide)).trans h20
        have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
        have ha0 := bs_top_addr32_fold p (by omega) 0 (by decide); simp only [Nat.add_zero] at ha0
        have ha8 := bs_top_addr32_fold p (by omega) 8 (by decide)
        have ha16 := bs_top_addr32_fold p (by omega) 16 (by decide)
        have hstPost := symRun_reloc bsSymTMPost bsIndepTMPost (bsSub 119 8 bsBlkTMPost rfl (by decide)) s3 hs3_pc'
          (by simp only [Result.obligs, bsSymTMPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, and_true, true_and]
              refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_TOP, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
        set t := bsSymTMPost.res.st.toState s3 (bsSymTMPost.res.pc.eval s3 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 119)) - 0x1000#64)) with ht
        have hregPost : RegsPreserved [.x5, .x6, .x19] s3 t := SymState.regsPreserved (by decide) s3 _
        have hmemPost : MemEqOutside [(ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * (p + 1))] s3 t := by
          rw [ht]; apply SymState.memEqOutside s3 _
          intro kv hkv a ha; have h0 := ha (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * (p + 1)) (by simp)
          simp only [bsSymTMPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;>
            (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero] at heq
             have := congrArg BitVec.toNat heq; simp only [ADDR_TOP, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
        have hadd1 : BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) := bv_ofNat_add p 1
        have hultF : (BitVec.ofNat 64 (p + 1)).ult (BitVec.ofNat 64 cnt) = false := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          simp [show ¬ p + 1 < cnt by omega]
        have ht_pc : t.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 127) := by
          rw [ht, SymState.toState_pc]
          simp only [bsSymTMPost.res, E.eval, BinOp.eval, CmpOp.eval, hs3_19, hs3_20, hadd1, hultF, Bool.false_eq_true, ↓reduceIte]; decide
        have hne08 : ADDR_TOP + BitVec.ofNat 64 (32 * p) ≠ ADDR_TOP + BitVec.ofNat 64 (32 * p + 8) := by
          intro h; have := congrArg BitVec.toNat h; simp [ADDR_TOP, BitVec.toNat_add] at this; omega
        have hne016 : ADDR_TOP + BitVec.ofNat 64 (32 * p) ≠ ADDR_TOP + BitVec.ofNat 64 (32 * p + 16) := by
          intro h; have := congrArg BitVec.toNat h; simp [ADDR_TOP, BitVec.toNat_add] at this; omega
        have hne816 : ADDR_TOP + BitVec.ofNat 64 (32 * p + 8) ≠ ADDR_TOP + BitVec.ofNat 64 (32 * p + 16) := by
          intro h; have := congrArg BitVec.toNat h; simp [ADDR_TOP, BitVec.toNat_add] at this; omega
        have htopT : t.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * p)) = (loNodeM ans).1 ∧
            t.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * p + 8)) = (loNodeM ans).2.1.zeroExtend 64 ∧
            t.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * p + 16)) = quint64 (loNodeM ans).2.2 := by
          refine ⟨?_, ?_, ?_⟩
          · rw [ht, SymState.toState_getMem]; simp only [bsSymTMPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, if_neg hne016, if_neg hne08, ↓reduceIte, hs3_10]
          · rw [ht, SymState.toState_getMem]; simp only [bsSymTMPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, if_neg hne816, ↓reduceIte, hs3_11]
          · rw [ht, SymState.toState_getMem]; simp only [bsSymTMPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, ↓reduceIte, hs3_12]
        refine (SimRun.of_steps_val (fun idx => if idx = p then loNodeM ans else zeroNodeM)
          (((hstChk.trans hstJH).trans hstH).trans hstPost)).conseq (by simp only [bsSymTMChk.res, bsSymTMPost.res]; decide) ?_
        rintro t' res' c0 ⟨rfl, rfl, rfl⟩ _
        refine ⟨ht_pc, fun i hi1 hi2 => by
            have hiEq : i = p := by omega
            subst hiEq; simp only [↓reduceIte]; exact htopT,
          fun reg hreg => (hregPost reg (fun hm => hreg (reg_mem_of_subset rfl hm))).trans (hreg03 reg hreg),
          fun a ha => by
            have hH := ha (0x1000, 0x1060) (by simp)
            have hT := ha (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * cnt) (by simp)
            rw [hmemPost a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
              hmemH a, hs2a, jal_getMem, hmemChk a,
              hmemM a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact hH),
              hs1a, jal_getMem, hmemPre a],
          by rw [hc1_eq]; simp only [ExecCost.add, bsSymTMPre.res, bsSymTMChk.res, bsSymTMPost.res]; omega,
          by rw [hc1_eq]; simp only [ExecCost.add, bsSymTMPre.res, bsSymTMChk.res, bsSymTMPost.res, ORACLE_QUERY_RISCV_CYCLES]; omega,
          by rw [hc1_eq]; simp only [ExecCost.add]⟩)).conseq
      (by simp only [bsSymTMPre.res]; omega) (fun _ _ _ h _ => h)
  | succ rem ih =>
    intro p hsum s hpc h8 h19 h20 h22 htop
    have hcnt_le : cnt ≤ 16 := by
      dsimp only [cnt]; have : 3 - s0 ≤ 4 := by omega
      exact Nat.pow_le_pow_right (by decide) this
    have hp_lt : p < 16 := by omega
    have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
    have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hstPre := symRun_reloc bsSymTMPre bsIndepTMPre (bsSub 99 16 bsBlkTMPre rfl (by decide)) s hpc
      (by simp only [Result.obligs, bsSymTMPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            h19, hsh6, bs_top_addr64_fold p hp_lt 0 (by decide), bs_top_addr64_fold p hp_lt 8 (by decide),
            bs_top_addr64_fold p hp_lt 16 (by decide), bs_top_addr64_fold p hp_lt 32 (by decide),
            bs_top_addr64_fold p hp_lt 40 (by decide), bs_top_addr64_fold p hp_lt 48 (by decide), BitVec.add_zero]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;>
            (simp only [ADDR_TOP, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    set s1 := bsSymTMPre.res.st.toState s (bsSymTMPre.res.pc.eval s + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 99)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 115) := by rw [hs1, SymState.toState_pc]; simp only [bsSymTMPre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bsMemNilTMPre s _
    have hfjM : fetch signImage s1 = some (.base (.JAL .x1 (-3976#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_bgs_sign 115 0x878ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJM := Steps.of_jal_ra hfjM
    set s1a := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-3976#21)) with hs1a
    have hrL := htop (2 * p) le_rfl (by omega)
    have hrR := htop (2 * p + 1) (by omega) (by omega)
    have hhm := hashMergeM_spec codeAt_SG_hash_merge_m s1a (by change s1.pc + _ = _; rw [hs1_pc]; decide)
      (w0BgsTopMerge (3 - s0) p) tIdx (cur (2 * p)) (cur (2 * p + 1))
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, h8, h19, hsh8, hsh12]
          exact w0BgsTopMerge_rv64 s0 p (by omega) (by omega))
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [bsSymTMPre.res, RegFile.get, E.eval, h22])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h19, hsh6, BitVec.add_zero]
          have h0 := bs_top_addr64_fold p hp_lt 0 (by decide); simp only [Nat.add_zero] at h0; rw [h0]
          simpa only [show 32 * (2 * p) = 64 * p by ring] using hrL.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h19, hsh6, bs_top_addr64_fold p hp_lt 8 (by decide)]
          simpa only [show 32 * (2 * p) + 8 = 64 * p + 8 by ring] using hrL.2.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h19, hsh6, bs_top_addr64_fold p hp_lt 16 (by decide)]
          simpa only [show 32 * (2 * p) + 16 = 64 * p + 16 by ring] using hrL.2.2)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h19, hsh6, bs_top_addr64_fold p hp_lt 32 (by decide)]
          simpa only [show 32 * (2 * p + 1) = 64 * p + 32 by ring] using hrR.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h19, hsh6, bs_top_addr64_fold p hp_lt 40 (by decide)]
          simpa only [show 32 * (2 * p + 1) + 8 = 64 * p + 40 by ring] using hrR.2.1)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h19, hsh6, bs_top_addr64_fold p hp_lt 48 (by decide)]
          simpa only [show 32 * (2 * p + 1) + 16 = 64 * p + 48 by ring] using hrR.2.2)
    unfold bgsTopPairIdeal
    refine (SimRun.bind_flat (SimRun.steps_then (hstPre.trans hstJM) hhm) (m₂ := (rem + 1) * 68 + 30)
      (fun s2 ans c1 hP1 _ => by
        obtain ⟨c1', ⟨hs2_pc, hm0, hm8, hm16, hm24, hregM, hmemM, rfl⟩, _, hc1_eq⟩ := hP1
        have hs2_pc' : s2.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 116) := by rw [hs2_pc, hs1a, jal_getReg_x1, hs1_pc]; decide
        have hstChk := symRun_reloc bsSymTMChk bsIndepTMChk (bsSub 116 2 bsBlkTMChk rfl (by decide)) s2 hs2_pc'
          (by simp [Result.obligs, bsSymTMChk.res, Oblig.all])
        set s2b := bsSymTMChk.res.st.toState s2 (bsSymTMChk.res.pc.eval s2 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 116)) - 0x1000#64)) with hs2b
        have hregChk : RegsPreserved [.x5] s2 s2b := SymState.regsPreserved (by decide) s2 _
        have hmemChk : ∀ a, s2b.getMem a = s2.getMem a := SymState.memEq_of_nil bsMemNilTMChk s2 _
        have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 s0 := by
          rw [hregM .x8 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregPre .x8 (by decide), h8]
        have hne4 : (BitVec.ofNat 64 s0 == 3#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), show (3#64 : Word).toNat = 3 from rfl] at this; omega
        have hs2b_pc : s2b.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 118) := by
          rw [hs2b, SymState.toState_pc]; simp only [bsSymTMChk.res, E.eval, CmpOp.eval, hs2_8, hne4, Bool.false_eq_true, ↓reduceIte]; decide
        have hfjH : fetch signImage s2b = some (.base (.JAL .x1 (-4112#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_bgs_sign 118 0xff1fe0ef#32 rfl s2b hs2b_pc]; rfl
        have hstJH := Steps.of_jal_ra hfjH
        set s2a := (s2b.setReg .x1 (s2b.pc + 4#64)).setPC (s2b.pc + signExtend21 (-4112#21)) with hs2a
        obtain ⟨s3, hstH, hs3_pc, hs3_10, hs3_11, hs3_12, hregH, hmemH⟩ :=
          houtNodeM_spec codeAt_SG_hout_nodem s2a (by change s2b.pc + _ = _; rw [hs2b_pc]; decide) ans
            (by rw [hs2a, jal_getMem, hmemChk]; exact hm0) (by rw [hs2a, jal_getMem, hmemChk]; exact hm8)
            (by rw [hs2a, jal_getMem, hmemChk]; exact hm16) (by rw [hs2a, jal_getMem, hmemChk]; exact hm24)
        have hs3_pc' : s3.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 119) := by rw [hs3_pc, hs2a, jal_getReg_x1, hs2b_pc]; decide
        have hreg03 : RegsPreserved bsTop5Clob s s3 := fun reg hreg => by
          rw [hregH reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hs2a, jal_getReg_ne _ _ _ (fun h => hreg (by subst h; decide)),
            hregChk reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
            hregM reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hs1a, jal_getReg_ne _ _ _ (fun h => hreg (by subst h; decide)),
            hregPre reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
        have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 p := by
          rw [hregH .x19 (by decide), hs2a, jal_getReg_ne _ _ _ (by decide), hregChk .x19 (by decide),
            hregM .x19 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregPre .x19 (by decide), h19]
        have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 cnt := (hreg03 .x20 (by decide)).trans h20
        have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
        have ha0 := bs_top_addr32_fold p (by omega) 0 (by decide); simp only [Nat.add_zero] at ha0
        have ha8 := bs_top_addr32_fold p (by omega) 8 (by decide)
        have ha16 := bs_top_addr32_fold p (by omega) 16 (by decide)
        have hstPost := symRun_reloc bsSymTMPost bsIndepTMPost (bsSub 119 8 bsBlkTMPost rfl (by decide)) s3 hs3_pc'
          (by simp only [Result.obligs, bsSymTMPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, and_true, true_and]
              refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_TOP, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
        set s4 := bsSymTMPost.res.st.toState s3 (bsSymTMPost.res.pc.eval s3 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 119)) - 0x1000#64)) with hs4
        have hregPost : RegsPreserved [.x5, .x6, .x19] s3 s4 := SymState.regsPreserved (by decide) s3 _
        have hmemPost : MemEqOutside [(ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * (p + 1))] s3 s4 := by
          rw [hs4]; apply SymState.memEqOutside s3 _
          intro kv hkv a ha; have h0 := ha (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * (p + 1)) (by simp)
          simp only [bsSymTMPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;>
            (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero] at heq
             have := congrArg BitVec.toNat heq; simp only [ADDR_TOP, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
        have hadd1 : BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) := bv_ofNat_add p 1
        have hultT : (BitVec.ofNat 64 (p + 1)).ult (BitVec.ofNat 64 cnt) = true := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          simp [show p + 1 < cnt by omega]
        have hs4_pc : s4.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 99) := by
          rw [hs4, SymState.toState_pc]
          simp only [bsSymTMPost.res, E.eval, BinOp.eval, CmpOp.eval, hs3_19, hs3_20, hadd1, hultT, ↓reduceIte]; decide
        have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 (p + 1) := by
          rw [hs4, SymState.toState_getReg]; simp only [bsSymTMPost.res, RegFile.get, E.eval, BinOp.eval, hs3_19, hadd1]
        have hreg04 : RegsPreserved bsTop5Clob s s4 := fun reg hreg =>
          (hregPost reg (fun hm => hreg (reg_mem_of_subset rfl hm))).trans (hreg03 reg hreg)
        have hmem04 : MemEqOutside [(0x1000, 0x1060), (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * (p + 1))] s s4 := fun a ha => by
          have hH := ha (0x1000, 0x1060) (by simp)
          have hT := ha (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * (p + 1)) (by simp)
          rw [hmemPost a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hT),
            hmemH a, hs2a, jal_getMem, hmemChk a,
            hmemM a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact hH),
            hs1a, jal_getMem, hmemPre a]
        have hne08 : ADDR_TOP + BitVec.ofNat 64 (32 * p) ≠ ADDR_TOP + BitVec.ofNat 64 (32 * p + 8) := by
          intro h; have := congrArg BitVec.toNat h; simp [ADDR_TOP, BitVec.toNat_add] at this; omega
        have hne016 : ADDR_TOP + BitVec.ofNat 64 (32 * p) ≠ ADDR_TOP + BitVec.ofNat 64 (32 * p + 16) := by
          intro h; have := congrArg BitVec.toNat h; simp [ADDR_TOP, BitVec.toNat_add] at this; omega
        have hne816 : ADDR_TOP + BitVec.ofNat 64 (32 * p + 8) ≠ ADDR_TOP + BitVec.ofNat 64 (32 * p + 16) := by
          intro h; have := congrArg BitVec.toNat h; simp [ADDR_TOP, BitVec.toNat_add] at this; omega
        have htopS4 : s4.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * p)) = (loNodeM ans).1 ∧
            s4.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * p + 8)) = (loNodeM ans).2.1.zeroExtend 64 ∧
            s4.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * p + 16)) = quint64 (loNodeM ans).2.2 := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hs4, SymState.toState_getMem]; simp only [bsSymTMPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, if_neg hne016, if_neg hne08, ↓reduceIte, hs3_10]
          · rw [hs4, SymState.toState_getMem]; simp only [bsSymTMPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, if_neg hne816, ↓reduceIte, hs3_11]
          · rw [hs4, SymState.toState_getMem]; simp only [bsSymTMPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs3_19, hsh5, ha0, ha8, ha16, BitVec.add_zero, ↓reduceIte, hs3_12]
        have htop4 : ∀ i, 2 * (p + 1) ≤ i → i < 2 * cnt →
            s4.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i)) = (cur i).1 ∧
            s4.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + 8)) = (cur i).2.1.zeroExtend 64 ∧
            s4.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + 16)) = quint64 (cur i).2.2 := fun i hi1 hi2 => by
          have hget : ∀ off : Nat, off < 24 →
              s4.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + off)) =
                s.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + off)) := fun off hoff =>
            hmem04 _ (fun rng hrng => by
              have hto : (ADDR_TOP + BitVec.ofNat 64 (32 * i + off)).toNat = ADDR_TOP.toNat + 32 * i + off := by
                simp only [ADDR_TOP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              rw [hto]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (simp only [ADDR_TOP, BitVec.toNat_ofNat]; omega))
          have hs := htop i (by omega) hi2
          exact ⟨(hget 0 (by decide)).trans hs.1, (hget 8 (by decide)).trans hs.2.1, (hget 16 (by decide)).trans hs.2.2⟩
        have hrest := ih (p + 1) (by omega) s4 hs4_pc
          ((hreg04 .x8 (by decide)).trans h8) hs4_19 ((hreg04 .x20 (by decide)).trans h20)
          ((hreg04 .x22 (by decide)).trans h22) htop4
        refine (SimRun.bind_flat (SimRun.steps_then (((hstChk.trans hstJH).trans hstH).trans hstPost) hrest) (m₂ := 0)
          (fun t rest c2 hP2 _ => by
            obtain ⟨c2', ⟨ht_pc, htopRest, hregRest, hmemRest, hc2_st, hc2_cyc, hc2_blk⟩, _, hc2_eq⟩ := hP2
            refine (SimRun.of_steps_val (fun idx => if idx = p then loNodeM ans else rest idx)
              (Steps.refl t)).conseq le_rfl ?_
            rintro t' res' c0 ⟨rfl, rfl, rfl⟩ _
            refine ⟨ht_pc, fun i hi1 hi2 => ?_,
              fun reg hreg => (hregRest reg hreg).trans (hreg04 reg hreg),
              fun a ha => by
                have hH := ha (0x1000, 0x1060) (by simp)
                have hT := ha (ADDR_TOP.toNat + 32 * p, ADDR_TOP.toNat + 32 * cnt) (by simp)
                rw [hmemRest a (fun rng hrng => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl <;> [exact hH; omega]),
                    hmem04 a (fun rng hrng => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl <;> [exact hH; omega])],
              by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, bsSymTMPre.res, bsSymTMChk.res, bsSymTMPost.res] at hc2_st ⊢; omega,
              by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, bsSymTMPre.res, bsSymTMChk.res, bsSymTMPost.res, ORACLE_QUERY_RISCV_CYCLES] at hc2_cyc ⊢; omega,
              by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc2_blk]; omega⟩
            · by_cases hiEq : i = p
              · subst hiEq; simp only [↓reduceIte]
                have hget : ∀ off : Nat, off < 24 →
                    t'.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + off)) =
                      s4.getMem (ADDR_TOP + BitVec.ofNat 64 (32 * i + off)) := fun off hoff =>
                  hmemRest _ (fun rng hrng => by
                    have hto : (ADDR_TOP + BitVec.ofNat 64 (32 * i + off)).toNat = ADDR_TOP.toNat + 32 * i + off := by
                      simp only [ADDR_TOP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                    rw [hto]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl <;> (simp only [ADDR_TOP, BitVec.toNat_ofNat]; omega))
                exact ⟨(hget 0 (by decide)).trans htopS4.1, (hget 8 (by decide)).trans htopS4.2.1, (hget 16 (by decide)).trans htopS4.2.2⟩
              · simp only [hiEq, ↓reduceIte]; exact htopRest i (by omega) hi2)).conseq
          (by simp only [bsSymTMChk.res, bsSymTMPost.res]; omega) (fun _ _ _ h _ => h))).conseq
      (by simp only [bsSymTMPre.res]; omega) (fun _ _ _ h _ => h)

private def bsClimbClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x20, .x28, .x29, .x30, .x31]

private theorem bs_topClimb_spec (tIdx : Word) (uInit : Nat) (hu : uInit < 32) :
    ∀ (rem : Nat) (hrem : rem ≤ 3) (cur : Nat → NodeM) (uPath : Fin 4 → NodeM) (s : MachineState),
      s.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 81) →
      s.getReg .x8 = BitVec.ofNat 64 (3 - rem) →
      s.getReg .x20 = BitVec.ofNat 64 (2 ^ (rem + 1)) →
      s.getReg .x21 = BitVec.ofNat 64 uInit →
      s.getReg .x22 = tIdx →
      TopBufHolds s (2 ^ (rem + 1)) cur →
      (∀ j : Fin 4, j.val < 3 - rem → NarrNodeM s (136 + j.val) (uPath j)) →
      SimRun signImage s
        (bgsTopClimbIdeal tIdx uInit rem hrem cur uPath)
        (2 ^ (rem + 1) * 90)
        (fun t res c =>
          t.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 129) ∧
          t.getMem ADDR_HOUT = res.1.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = res.1.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = res.1.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = res.1.extractLsb' 192 64 ∧
          (∀ j : Fin 4, NarrNodeM t (136 + j.val) (res.2 j)) ∧
          RegsPreserved bsClimbClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (ADDR_TOP.toNat, ADDR_TOP.toNat + 32 * 32),
            (ADDR_NARR.toNat + 32 * (136 + (3 - rem)), ADDR_NARR.toNat + 32 * 140)] s t ∧
          c.steps ≤ 2 ^ (rem + 1) * 90 ∧
          c.cycles ≤ 2 ^ (rem + 1) * 300 ∧
          c.blocks = 2 ^ (rem + 1) - 1) := by
  intro rem; induction rem with
  | zero =>
    intro _ cur uPath s hpc h8 h20 h21 h22 htop hup
    set sib := (uInit / 2 ^ 4) ^^^ 1
    have hsib_lt : sib < 2 := Nat.xor_lt_two_pow (n := 1) (by omega) (by decide)
    have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hshr5 : BitVec.ofNat 64 uInit >>> ((3#64 + 1#64 : Word).toNat % 64) = BitVec.ofNat 64 (uInit / 2 ^ 4) := by
      change BitVec.ofNat 64 uInit >>> 4 = _; apply BitVec.eq_of_toNat_eq
      rw [bv_shr_ofNat_toNat uInit 4 (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hxor1 : BitVec.ofNat 64 (uInit / 2 ^ 4) ^^^ 1#64 = BitVec.ofNat 64 sib := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]
    have hsrc0 := bs_top_addr32 sib (by omega) 0 (by decide); simp only [BitVec.add_zero, Nat.add_zero] at hsrc0
    have hsrc8 := bs_top_addr32 sib (by omega) 8 (by decide)
    have hsrc16 := bs_top_addr32 sib (by omega) 16 (by decide)
    have hdst0 := bs_narr_upath_addr 3 (by decide) 0 (by decide); simp only [BitVec.add_zero, Nat.add_zero] at hdst0
    have hdst8 := bs_narr_upath_addr 3 (by decide) 8 (by decide)
    have hdst16 := bs_narr_upath_addr 3 (by decide) 16 (by decide)
    -- `[81..92]` tap word 0
    have hstA := symRun_reloc bsSymTMTapA bsIndepTMTapA (bsSub 81 12 bsBlkTMTapA rfl (by decide)) s hpc
      (by simp only [Result.obligs, bsSymTMTapA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            h8, h21, hshr5, hxor1, hsh5, hsrc0, hdst0, BitVec.add_zero]
          constructor <;> (apply accessValid_of_nat <;> (simp only [ADDR_TOP, ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; try omega)))
    set s1 := bsSymTMTapA.res.st.toState s (bsSymTMTapA.res.pc.eval s + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 81)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 93) := by rw [hs1, SymState.toState_pc]; simp only [bsSymTMTapA.res, E.eval]; decide
    have hregA : RegsPreserved [.x5, .x6, .x7, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hs1_6 : s1.getReg .x6 = ADDR_TOP + BitVec.ofNat 64 (32 * sib) := by
      rw [hs1, SymState.toState_getReg]; simp only [bsSymTMTapA.res, RegFile.get, E.eval, BinOp.eval, h8, h21, hshr5, hxor1, hsh5, hsrc0]
    have hs1_7 : s1.getReg .x7 = ADDR_NARR + BitVec.ofNat 64 (32 * 139) := by
      rw [hs1, SymState.toState_getReg]; simp only [bsSymTMTapA.res, RegFile.get, E.eval, BinOp.eval, h8, hsh5, hdst0]
    have hmemA : MemEqOutside [(ADDR_NARR.toNat + 32 * 139, ADDR_NARR.toNat + 32 * 140)] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * 139, ADDR_NARR.toNat + 32 * 140) (by simp)
      simp only [bsSymTMTapA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      intro heq; simp only [Addr.eval, E.eval, BinOp.eval, h8, hsh5, hdst0, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    -- `[93..94]` tap word 1
    have hstB := symRun_reloc bsSymTMTapB bsIndepTMTapB (bsSub 93 2 bsBlkTMTapB rfl (by decide)) s1 hs1_pc
      (by simp only [Result.obligs, bsSymTMTapB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_6, hs1_7]
          constructor <;> (apply accessValid_of_nat <;> (simp only [ADDR_TOP, ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; try omega)))
    set s2 := bsSymTMTapB.res.st.toState s1 (bsSymTMTapB.res.pc.eval s1 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 93)) - 0x1000#64)) with hs2
    have hs2_pc : s2.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 95) := by rw [hs2, SymState.toState_pc]; simp only [bsSymTMTapB.res, E.eval]; decide
    have hregB : RegsPreserved [.x28] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmemB : MemEqOutside [(ADDR_NARR.toNat + 32 * 139, ADDR_NARR.toNat + 32 * 140)] s1 s2 := by
      rw [hs2]; apply SymState.memEqOutside s1 _
      intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * 139, ADDR_NARR.toNat + 32 * 140) (by simp)
      simp only [bsSymTMTapB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      intro heq; simp only [Addr.eval, E.eval, hs1_7] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    -- `[95..98]` tap word 2 + `s4 >>= 1; s3 = 0`
    have hs2_6 : s2.getReg .x6 = ADDR_TOP + BitVec.ofNat 64 (32 * sib) := (hregB .x6 (by decide)).trans hs1_6
    have hs2_7 : s2.getReg .x7 = ADDR_NARR + BitVec.ofNat 64 (32 * 139) := (hregB .x7 (by decide)).trans hs1_7
    have hstC := symRun_reloc bsSymTMTapC bsIndepTMTapC (bsSub 95 4 bsBlkTMTapC rfl (by decide)) s2 hs2_pc
      (by simp only [Result.obligs, bsSymTMTapC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_6, hs2_7]
          constructor <;> (apply accessValid_of_nat <;> (simp only [ADDR_TOP, ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; try omega)))
    set s3 := bsSymTMTapC.res.st.toState s2 (bsSymTMTapC.res.pc.eval s2 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 95)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 99) := by rw [hs3, SymState.toState_pc]; simp only [bsSymTMTapC.res, E.eval]; decide
    have hregC : RegsPreserved [.x19, .x20, .x28] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemC : MemEqOutside [(ADDR_NARR.toNat + 32 * 139, ADDR_NARR.toNat + 32 * 140)] s2 s3 := by
      rw [hs3]; apply SymState.memEqOutside s2 _
      intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * 139, ADDR_NARR.toNat + 32 * 140) (by simp)
      simp only [bsSymTMTapC.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      intro heq; simp only [Addr.eval, E.eval, hs2_7] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hmem03 : MemEqOutside [(ADDR_NARR.toNat + 32 * 139, ADDR_NARR.toNat + 32 * 140)] s s3 := fun a ha => by
      rw [hmemC a ha, hmemB a ha, hmemA a ha]
    have hreg03 : RegsPreserved [.x5, .x6, .x7, .x19, .x20, .x28] s s3 := fun reg hreg => by
      rw [hregC reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
        hregB reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
        hregA reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
    have hsibNode := htop sib hsib_lt
    have hnarr140_3 : NarrNodeM s3 139 (cur sib) := by
      have htop8 : ADDR_TOP + BitVec.ofNat 64 (32 * sib) + 8#64 = ADDR_TOP + BitVec.ofNat 64 (32 * sib + 8) := by rw [BitVec.add_assoc, bv_ofNat_add]
      have htop16 : ADDR_TOP + BitVec.ofNat 64 (32 * sib) + 16#64 = ADDR_TOP + BitVec.ofNat 64 (32 * sib + 16) := by rw [BitVec.add_assoc, bv_ofNat_add]
      have hn8 : ADDR_NARR + BitVec.ofNat 64 (32 * 139) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * 139 + 8) := by decide
      have hn16 : ADDR_NARR + BitVec.ofNat 64 (32 * 139) + 16#64 = ADDR_NARR + BitVec.ofNat 64 (32 * 139 + 16) := by decide
      have hne08 : ADDR_NARR + BitVec.ofNat 64 (32 * 139) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * 139 + 8) := by decide
      have hne016 : ADDR_NARR + BitVec.ofNat 64 (32 * 139) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * 139 + 16) := by decide
      have hne816 : ADDR_NARR + BitVec.ofNat 64 (32 * 139 + 8) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * 139 + 16) := by decide
      have ha1 : s1.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * 139)) = (cur sib).1 := by
        rw [hs1, SymState.toState_getMem]; simp only [bsSymTMTapA.res, memEval, Addr.eval, E.eval, BinOp.eval,
          h8, h21, hshr5, hxor1, hsh5, hsrc0, hdst0, BitVec.add_zero, ↓reduceIte]; exact hsibNode.1
      have ha2 : s2.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * 139 + 8)) = (cur sib).2.1.zeroExtend 64 := by
        rw [hs2, SymState.toState_getMem]; simp only [bsSymTMTapB.res, memEval, Addr.eval, E.eval, BinOp.eval, hs1_6, hs1_7, htop8, hn8, ↓reduceIte]
        rw [hmemA _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_TOP, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
        exact hsibNode.2.1
      have ha3 : s3.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * 139 + 16)) = quint64 (cur sib).2.2 := by
        rw [hs3, SymState.toState_getMem]; simp only [bsSymTMTapC.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_6, hs2_7, htop16, hn16, ↓reduceIte]
        rw [hmemB _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_TOP, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
          hmemA _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_TOP, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
        exact hsibNode.2.2
      refine ⟨?_, ?_, ha3⟩
      · rw [hs3, SymState.toState_getMem]; simp only [bsSymTMTapC.res, memEval, Addr.eval, E.eval, hs2_7, hn16, if_neg hne016]
        rw [hs2, SymState.toState_getMem]; simp only [bsSymTMTapB.res, memEval, Addr.eval, E.eval, hs1_7, hn8, if_neg hne08]; exact ha1
      · rw [hs3, SymState.toState_getMem]; simp only [bsSymTMTapC.res, memEval, Addr.eval, E.eval, hs2_7, hn16, if_neg hne816]; exact ha2
    -- `[99..114]` load `cur 0`, `cur 1`, prepare `w0BgsTopMerge 0 0` + `[115]` JAL `hash_merge_m` + `[116..117]` break to `[129]`
    have hs3_8 : s3.getReg .x8 = 3#64 := (hreg03 .x8 (by decide)).trans h8
    have hs3_19 : s3.getReg .x19 = 0#64 := by rw [hs3, SymState.toState_getReg]; simp [bsSymTMTapC.res, RegFile.get, E.eval]
    have hs3_22 : s3.getReg .x22 = tIdx := (hreg03 .x22 (by decide)).trans h22
    have hstPre := symRun_reloc bsSymTMPre bsIndepTMPre (bsSub 99 16 bsBlkTMPre rfl (by decide)) s3 hs3_pc
      (by simp only [Result.obligs, bsSymTMPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_19]; decide)
    set s4 := bsSymTMPre.res.st.toState s3 (bsSymTMPre.res.pc.eval s3 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 99)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 115) := by rw [hs4, SymState.toState_pc]; simp only [bsSymTMPre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemPre : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil bsMemNilTMPre s3 _
    have hfjM : fetch signImage s4 = some (.base (.JAL .x1 (-3976#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_bgs_sign 115 0x878ff0ef#32 rfl s4 hs4_pc]; rfl
    have hstJM := Steps.of_jal_ra hfjM
    set s4a := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 (-3976#21)) with hs4a
    have htop3 : TopBufHolds s3 2 cur := htop.of_memEqOutside hmem03 (by decide) (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; left; decide)
    have hhm := hashMergeM_spec codeAt_SG_hash_merge_m s4a (by change s4.pc + _ = _; rw [hs4_pc]; decide)
      (w0BgsTopMerge 0 0) tIdx (cur 0) (cur 1)
      (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
          simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, hs3_8, hs3_19]; decide)
      (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]; simp [bsSymTMPre.res, RegFile.get, E.eval, hs3_22])
      (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]; simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_19]; simpa [ADDR_TOP] using (htop3 0 (by decide)).1)
      (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]; simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_19]; simpa [ADDR_TOP] using (htop3 0 (by decide)).2.1)
      (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]; simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_19]; simpa [ADDR_TOP] using (htop3 0 (by decide)).2.2)
      (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]; simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_19]; simpa [ADDR_TOP] using (htop3 1 (by decide)).1)
      (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]; simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_19]; simpa [ADDR_TOP] using (htop3 1 (by decide)).2.1)
      (by rw [hs4a, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]; simp only [bsSymTMPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_19]; simpa [ADDR_TOP] using (htop3 1 (by decide)).2.2)
    unfold bgsTopClimbIdeal; dsimp only
    refine (SimRun.bind_flat (SimRun.steps_then (((((hstA.trans hstB).trans hstC).trans hstPre).trans hstJM)) hhm) (m₂ := 3)
      (fun s5 ans c1 hP1 _ => by
        obtain ⟨c1', ⟨hs5_pc, hm0, hm8, hm16, hm24, hregM, hmemM, rfl⟩, _, hc1_eq⟩ := hP1
        have hs5_pc' : s5.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 116) := by rw [hs5_pc, hs4a, jal_getReg_x1, hs4_pc]; decide
        have hstChk := symRun_reloc bsSymTMChk bsIndepTMChk (bsSub 116 2 bsBlkTMChk rfl (by decide)) s5 hs5_pc'
          (by simp [Result.obligs, bsSymTMChk.res, Oblig.all])
        set t := bsSymTMChk.res.st.toState s5 (bsSymTMChk.res.pc.eval s5 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 116)) - 0x1000#64)) with ht
        have hregChk : RegsPreserved [.x5] s5 t := SymState.regsPreserved (by decide) s5 _
        have hmemChk : ∀ a, t.getMem a = s5.getMem a := SymState.memEq_of_nil bsMemNilTMChk s5 _
        have hs5_8 : s5.getReg .x8 = 3#64 := by
          rw [hregM .x8 (by decide), hs4a, jal_getReg_ne _ _ _ (by decide), hregPre .x8 (by decide), hs3_8]
        have ht_pc : t.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 129) := by
          rw [ht, SymState.toState_pc]; simp only [bsSymTMChk.res, E.eval, CmpOp.eval, hs5_8]; decide
        have hmem3t : MemEqOutside hashBufRange s3 t := fun a ha => by
          rw [hmemChk a, hmemM a ha, hs4a, jal_getMem, hmemPre a]
        have hmemSt : MemEqOutside [(0x1000, 0x1060), (ADDR_TOP.toNat, ADDR_TOP.toNat + 32 * 32),
            (ADDR_NARR.toNat + 32 * 139, ADDR_NARR.toNat + 32 * 140)] s t := fun a ha => by
          have hH := ha (0x1000, 0x1060) (by simp)
          have hN := ha (ADDR_NARR.toNat + 32 * 139, ADDR_NARR.toNat + 32 * 140) (by simp)
          rw [hmem3t a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact hH),
            hmem03 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hN)]
        refine (SimRun.of_steps_val (ans, fun j : Fin 4 => if j.val = 3 then cur sib else uPath j) hstChk).conseq
          (by simp only [bsSymTMChk.res]; decide) ?_
        rintro t' out c0 ⟨rfl, rfl, rfl⟩ _
        refine ⟨ht_pc, (hmemChk _).trans hm0, (hmemChk _).trans hm8, (hmemChk _).trans hm16, (hmemChk _).trans hm24,
          fun j => ?_,
          fun reg hreg => by
            rw [hregChk reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
              hregM reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hs4a, jal_getReg_ne _ _ _ (fun h => hreg (by subst h; decide)),
              hregPre reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hreg03 reg (fun hm => hreg (reg_mem_of_subset rfl hm))],
          hmemSt,
          by rw [hc1_eq]; simp only [ExecCost.add, bsSymTMTapA.res, bsSymTMTapB.res, bsSymTMTapC.res, bsSymTMPre.res, bsSymTMChk.res]; omega,
          by rw [hc1_eq]; simp only [ExecCost.add, bsSymTMTapA.res, bsSymTMTapB.res, bsSymTMTapC.res, bsSymTMPre.res, bsSymTMChk.res, ORACLE_QUERY_RISCV_CYCLES]; omega,
          by rw [hc1_eq]; simp only [ExecCost.add]; omega⟩
        · dsimp only
          by_cases h4 : j.val = 3
          · rw [if_pos h4, h4]
            exact narrNodeM_of_memEqOutside hnarr140_3 hmem3t (by decide) (fun rng hrng => by
              simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; left; decide)
          · rw [if_neg h4]
            exact narrNodeM_of_memEqOutside (hup j (by omega)) hmemSt (by omega) (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl <;> (simp only [ADDR_TOP, ADDR_NARR, BitVec.toNat_ofNat]; omega)))).conseq
      (by simp only [bsSymTMTapA.res, bsSymTMTapB.res, bsSymTMTapC.res, bsSymTMPre.res]; omega) (fun _ _ _ h _ => h)
  | succ rem ih =>
    intro hrem cur uPath s hpc h8 h20 h21 h22 htop hup
    set s0 := 3 - (rem + 1)
    have hs0_lt : s0 < 3 := by omega
    have h4sub : 3 - s0 = rem + 1 := by omega
    set sib := (uInit / 2 ^ (s0 + 1)) ^^^ 1
    have hpow6 : 2 ^ (s0 + 1) * 2 ^ (rem + 2) = 32 := by
      rw [← Nat.pow_add, show (s0 + 1) + (rem + 2) = 5 by omega]
    have hdiv_lt : uInit / 2 ^ (s0 + 1) < 2 ^ (rem + 2) := Nat.div_lt_of_lt_mul (by omega)
    have hsib_lt : sib < 2 ^ (rem + 2) := Nat.xor_lt_two_pow hdiv_lt (Nat.one_lt_two_pow (by omega))
    have hpow_le32 : 2 ^ (rem + 2) ≤ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) (show rem + 2 ≤ 5 by omega)
    have hsib_lt32 : sib < 32 := lt_of_lt_of_le hsib_lt hpow_le32
    have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hs01_add : BitVec.ofNat 64 s0 + 1#64 = BitVec.ofNat 64 (s0 + 1) := bv_ofNat_add s0 1
    have hsh_s01 : (BitVec.ofNat 64 (s0 + 1)).toNat % 64 = s0 + 1 := by
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hshr : BitVec.ofNat 64 uInit >>> (s0 + 1) = BitVec.ofNat 64 (uInit / 2 ^ (s0 + 1)) := by
      apply BitVec.eq_of_toNat_eq; rw [bv_shr_ofNat_toNat uInit (s0 + 1) (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hxor1 : BitVec.ofNat 64 (uInit / 2 ^ (s0 + 1)) ^^^ 1#64 = BitVec.ofNat 64 sib := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, bv_ofNat_toNat_of_lt (by omega)]
    have hsrc0 := bs_top_addr32 sib hsib_lt32 0 (by decide); simp only [BitVec.add_zero, Nat.add_zero] at hsrc0
    have hdst0 := bs_narr_upath_addr s0 (by omega) 0 (by decide); simp only [BitVec.add_zero, Nat.add_zero] at hdst0
    -- `[81..98]` tap `uPath[s0]` + `s4 >>= 1; s3 = 0`
    have hstA := symRun_reloc bsSymTMTapA bsIndepTMTapA (bsSub 81 12 bsBlkTMTapA rfl (by decide)) s hpc
      (by simp only [Result.obligs, bsSymTMTapA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            h8, h21, hs01_add, hsh_s01, hshr, hxor1, hsh5, hsrc0, hdst0, BitVec.add_zero, and_true, true_and]
          constructor <;> (apply accessValid_of_nat <;> (simp only [ADDR_TOP, ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    set s1 := bsSymTMTapA.res.st.toState s (bsSymTMTapA.res.pc.eval s + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 81)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 93) := by rw [hs1, SymState.toState_pc]; simp only [bsSymTMTapA.res, E.eval]; decide
    have hregA : RegsPreserved [.x5, .x6, .x7, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hs1_6 : s1.getReg .x6 = ADDR_TOP + BitVec.ofNat 64 (32 * sib) := by
      rw [hs1, SymState.toState_getReg]; simp only [bsSymTMTapA.res, RegFile.get, E.eval, BinOp.eval, h8, h21, hs01_add, hsh_s01, hshr, hxor1, hsh5, hsrc0]
    have hs1_7 : s1.getReg .x7 = ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0)) := by
      rw [hs1, SymState.toState_getReg]; simp only [bsSymTMTapA.res, RegFile.get, E.eval, BinOp.eval, h8, hsh5, hdst0]
    have hmemA : MemEqOutside [(ADDR_NARR.toNat + 32 * (136 + s0), ADDR_NARR.toNat + 32 * (136 + s0 + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (136 + s0), ADDR_NARR.toNat + 32 * (136 + s0 + 1)) (by simp)
      simp only [bsSymTMTapA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      intro heq; simp only [Addr.eval, E.eval, BinOp.eval, h8, hsh5, hdst0, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hstB := symRun_reloc bsSymTMTapB bsIndepTMTapB (bsSub 93 2 bsBlkTMTapB rfl (by decide)) s1 hs1_pc
      (by simp only [Result.obligs, bsSymTMTapB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_6, hs1_7, and_true, true_and]
          constructor <;> (apply accessValid_of_nat <;> (simp only [ADDR_TOP, ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    set s2 := bsSymTMTapB.res.st.toState s1 (bsSymTMTapB.res.pc.eval s1 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 93)) - 0x1000#64)) with hs2
    have hs2_pc : s2.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 95) := by rw [hs2, SymState.toState_pc]; simp only [bsSymTMTapB.res, E.eval]; decide
    have hregB : RegsPreserved [.x28] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmemB : MemEqOutside [(ADDR_NARR.toNat + 32 * (136 + s0), ADDR_NARR.toNat + 32 * (136 + s0 + 1))] s1 s2 := by
      rw [hs2]; apply SymState.memEqOutside s1 _
      intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (136 + s0), ADDR_NARR.toNat + 32 * (136 + s0 + 1)) (by simp)
      simp only [bsSymTMTapB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      intro heq; simp only [Addr.eval, E.eval, hs1_7] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs2_6 : s2.getReg .x6 = ADDR_TOP + BitVec.ofNat 64 (32 * sib) := (hregB .x6 (by decide)).trans hs1_6
    have hs2_7 : s2.getReg .x7 = ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0)) := (hregB .x7 (by decide)).trans hs1_7
    have hstC := symRun_reloc bsSymTMTapC bsIndepTMTapC (bsSub 95 4 bsBlkTMTapC rfl (by decide)) s2 hs2_pc
      (by simp only [Result.obligs, bsSymTMTapC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_6, hs2_7, and_true, true_and]
          constructor <;> (apply accessValid_of_nat <;> (simp only [ADDR_TOP, ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    set s3 := bsSymTMTapC.res.st.toState s2 (bsSymTMTapC.res.pc.eval s2 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 95)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 99) := by rw [hs3, SymState.toState_pc]; simp only [bsSymTMTapC.res, E.eval]; decide
    have hregC : RegsPreserved [.x19, .x20, .x28] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemC : MemEqOutside [(ADDR_NARR.toNat + 32 * (136 + s0), ADDR_NARR.toNat + 32 * (136 + s0 + 1))] s2 s3 := by
      rw [hs3]; apply SymState.memEqOutside s2 _
      intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (136 + s0), ADDR_NARR.toNat + 32 * (136 + s0 + 1)) (by simp)
      simp only [bsSymTMTapC.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      intro heq; simp only [Addr.eval, E.eval, hs2_7] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hmem03 : MemEqOutside [(ADDR_NARR.toNat + 32 * (136 + s0), ADDR_NARR.toNat + 32 * (136 + s0 + 1))] s s3 := fun a ha => by
      rw [hmemC a ha, hmemB a ha, hmemA a ha]
    have hreg03 : RegsPreserved [.x5, .x6, .x7, .x19, .x20, .x28] s s3 := fun reg hreg => by
      rw [hregC reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
        hregB reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
        hregA reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
    have hsibNode := htop sib hsib_lt
    have hnarrS3 : NarrNodeM s3 (136 + s0) (cur sib) := by
      have htop8 : ADDR_TOP + BitVec.ofNat 64 (32 * sib) + 8#64 = ADDR_TOP + BitVec.ofNat 64 (32 * sib + 8) := by rw [BitVec.add_assoc, bv_ofNat_add]
      have htop16 : ADDR_TOP + BitVec.ofNat 64 (32 * sib) + 16#64 = ADDR_TOP + BitVec.ofNat 64 (32 * sib + 16) := by rw [BitVec.add_assoc, bv_ofNat_add]
      have hn8 : ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0)) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0) + 8) := by rw [BitVec.add_assoc, bv_ofNat_add]
      have hn16 : ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0)) + 16#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0) + 16) := by rw [BitVec.add_assoc, bv_ofNat_add]
      have hne08 : ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0) + 8) := by
        intro h; have := congrArg BitVec.toNat h; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
      have hne016 : ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0) + 16) := by
        intro h; have := congrArg BitVec.toNat h; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
      have hne816 : ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0) + 8) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0) + 16) := by
        intro h; have := congrArg BitVec.toNat h; simp [ADDR_NARR, BitVec.toNat_add] at this; omega
      have ha1 : s1.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0))) = (cur sib).1 := by
        rw [hs1, SymState.toState_getMem]; simp only [bsSymTMTapA.res, memEval, Addr.eval, E.eval, BinOp.eval,
          h8, h21, hs01_add, hsh_s01, hshr, hxor1, hsh5, hsrc0, hdst0, BitVec.add_zero, ↓reduceIte]; exact hsibNode.1
      have ha2 : s2.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0) + 8)) = (cur sib).2.1.zeroExtend 64 := by
        rw [hs2, SymState.toState_getMem]; simp only [bsSymTMTapB.res, memEval, Addr.eval, E.eval, BinOp.eval, hs1_6, hs1_7, htop8, hn8, ↓reduceIte]
        rw [hmemA _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_TOP, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
        exact hsibNode.2.1
      have ha3 : s3.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (136 + s0) + 16)) = quint64 (cur sib).2.2 := by
        rw [hs3, SymState.toState_getMem]; simp only [bsSymTMTapC.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_6, hs2_7, htop16, hn16, ↓reduceIte]
        rw [hmemB _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_TOP, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
          hmemA _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_TOP, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
        exact hsibNode.2.2
      refine ⟨?_, ?_, ha3⟩
      · rw [hs3, SymState.toState_getMem]; simp only [bsSymTMTapC.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_7, hn16, if_neg hne016]
        rw [hs2, SymState.toState_getMem]; simp only [bsSymTMTapB.res, memEval, Addr.eval, E.eval, BinOp.eval, hs1_7, hn8, if_neg hne08]; exact ha1
      · rw [hs3, SymState.toState_getMem]; simp only [bsSymTMTapC.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_7, hn16, if_neg hne816]; exact ha2
    have hpow1_le16 : 2 ^ (rem + 1) ≤ 16 := show 2 ^ (rem + 1) ≤ 2 ^ 4 from Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_shr : BitVec.ofNat 64 (2 ^ (rem + 2)) >>> 1 = BitVec.ofNat 64 (2 ^ (rem + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv_shr_ofNat_toNat _ 1 (by omega), bv_ofNat_toNat_of_lt (by omega), show 2 ^ (rem + 2) = 2 * 2 ^ (rem + 1) by ring]; omega
    have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 (2 ^ (rem + 1)) := by
      rw [hs3, SymState.toState_getReg]
      simp only [bsSymTMTapC.res, RegFile.get, E.eval, BinOp.eval, hregB .x20 (by decide), hregA .x20 (by decide), h20,
        show (1#64 : Word).toNat % 64 = 1 from rfl, hpow_shr]
    have htop3 : TopBufHolds s3 (2 ^ (rem + 2)) cur := htop.of_memEqOutside hmem03 hpow_le32 (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_TOP, ADDR_NARR, BitVec.toNat_ofNat]; omega)
    have hcnt_pos : 1 ≤ 2 ^ (rem + 1) := Nat.one_le_pow _ 2 (by decide)
    have hpair := bs_topPair_spec tIdx s0 hs0_lt cur (2 ^ (rem + 1) - 1) 0 (by rw [h4sub]; omega) s3 hs3_pc
      ((hreg03 .x8 (by decide)).trans h8)
      (by rw [hs3, SymState.toState_getReg]; simp [bsSymTMTapC.res, RegFile.get, E.eval])
      (by rw [h4sub]; exact hs3_20)
      ((hreg03 .x22 (by decide)).trans h22)
      (fun i _ hi => by rw [h4sub] at hi; exact htop3 i (by rw [show 2 ^ (rem + 2) = 2 * 2 ^ (rem + 1) by ring]; exact hi))
    have hpair_eq : 2 ^ (rem + 1) - 1 + 1 = 2 ^ (rem + 1) := by omega
    rw [hpair_eq, h4sub] at hpair
    unfold bgsTopClimbIdeal; dsimp only
    refine (SimRun.bind_flat (SimRun.steps_then ((hstA.trans hstB).trans hstC) hpair)
      (m₂ := 2 ^ (rem + 1) * 90 + 3)
      (fun s4 next c1 hP1 _ => by
        obtain ⟨c1', ⟨hs4_pc, htop4, hreg4, hmem4, hc1_st, hc1_cyc, hc1_blk⟩, _, hc1_eq⟩ := hP1
        have hstNext := symRun_reloc bsSymTMNext bsIndepTMNext (bsSub 127 2 bsBlkTMNext rfl (by decide)) s4 hs4_pc
          (by simp [Result.obligs, bsSymTMNext.res, Oblig.all])
        set s5 := bsSymTMNext.res.st.toState s4 (bsSymTMNext.res.pc.eval s4 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 127)) - 0x1000#64)) with hs5
        have hs5_pc : s5.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 81) := by rw [hs5, SymState.toState_pc]; simp only [bsSymTMNext.res, E.eval]; decide
        have hregNext : RegsPreserved [.x8] s4 s5 := SymState.regsPreserved (by decide) s4 _
        have hmemNext : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil bsMemNilTMNext s4 _
        have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 s0 := (hreg4 .x8 (by decide)).trans ((hreg03 .x8 (by decide)).trans h8)
        have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 (3 - rem) := by
          rw [hs5, SymState.toState_getReg]; simp only [bsSymTMNext.res, RegFile.get, E.eval, BinOp.eval, hs4_8, bv_ofNat_add]
          congr 1; omega
        have hreg05 : RegsPreserved bsClimbClob s s5 := fun reg hreg => by
          rw [hregNext reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
            hreg4 reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
            hreg03 reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
        have hmem05 : MemEqOutside [(0x1000, 0x1060), (ADDR_TOP.toNat, ADDR_TOP.toNat + 32 * 32),
            (ADDR_NARR.toNat + 32 * (136 + s0), ADDR_NARR.toNat + 32 * (136 + s0 + 1))] s s5 := fun a ha => by
          have hH := ha (0x1000, 0x1060) (by simp)
          have hT := ha (ADDR_TOP.toNat, ADDR_TOP.toNat + 32 * 32) (by simp)
          have hN := ha (ADDR_NARR.toNat + 32 * (136 + s0), ADDR_NARR.toNat + 32 * (136 + s0 + 1)) (by simp)
          rw [hmemNext a, hmem4 a (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl <;> [exact hH; omega]),
              hmem03 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hN)]
        have hup5 : ∀ j : Fin 4, j.val < 3 - rem →
            NarrNodeM s5 (136 + j.val) (if j.val = s0 then cur sib else uPath j) := fun j hj => by
          by_cases hEq : j.val = s0
          · rw [if_pos hEq, hEq]
            exact narrNodeM_of_memEqOutside hnarrS3 (fun a ha => (hmemNext a).trans (hmem4 a ha)) (by omega)
              (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl <;> (simp only [ADDR_TOP, ADDR_NARR, BitVec.toNat_ofNat]; omega))
          · rw [if_neg hEq]
            exact narrNodeM_of_memEqOutside (hup j (by omega)) hmem05 (by omega)
              (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl <;> (simp only [ADDR_TOP, ADDR_NARR, BitVec.toNat_ofNat]; omega))
        have hrest := ih (by omega) next (fun j => if j.val = s0 then cur sib else uPath j) s5 hs5_pc hs5_8
          ((hregNext .x20 (by decide)).trans ((hreg4 .x20 (by decide)).trans hs3_20))
          ((hreg05 .x21 (by decide)).trans h21) ((hreg05 .x22 (by decide)).trans h22)
          (fun i hi => by
            have ht := htop4 i (Nat.zero_le _) hi
            exact ⟨(hmemNext _).trans ht.1, (hmemNext _).trans ht.2.1, (hmemNext _).trans ht.2.2⟩)
          hup5
        refine (SimRun.steps_then hstNext hrest).conseq (by simp only [bsSymTMNext.res]; omega) ?_
        rintro t out c2 ⟨c2', ⟨ht_pc, hm0, hm8, hm16, hm24, hupT, hregRest, hmemRest, hc2_st, hc2_cyc, hc2_blk⟩, _, hc2_eq⟩ _
        have hpow2 : 2 ^ (rem + 2) = 2 * 2 ^ (rem + 1) := by ring
        refine ⟨ht_pc, hm0, hm8, hm16, hm24, hupT,
          fun reg hreg => (hregRest reg hreg).trans (hreg05 reg hreg),
          fun a ha => by
            have hH := ha (0x1000, 0x1060) (by simp)
            have hT := ha (ADDR_TOP.toNat, ADDR_TOP.toNat + 32 * 32) (by simp)
            have hN := ha (ADDR_NARR.toNat + 32 * (136 + s0), ADDR_NARR.toNat + 32 * 140) (by simp)
            rw [hmemRest a (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl <;> [exact hH; exact hT; omega]),
                hmem05 a (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl <;> [exact hH; exact hT; omega])],
          by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, bsSymTMTapA.res, bsSymTMTapB.res, bsSymTMTapC.res, bsSymTMNext.res] at hc1_st hc2_st ⊢; omega,
          by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, bsSymTMTapA.res, bsSymTMTapB.res, bsSymTMTapC.res, bsSymTMNext.res] at hc1_cyc hc2_cyc ⊢; omega,
          by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc1_blk, hc2_blk]; omega⟩)).conseq
      (by have hpow2 : 2 ^ (rem + 2) = 2 * 2 ^ (rem + 1) := by ring
          simp only [bsSymTMTapA.res, bsSymTMTapB.res, bsSymTMTapC.res]; omega)
      (fun _ _ _ h _ => h)

/-! ### Section 7: Top-Level `bgsSign_spec` -/

/-- Full specification of `bgs_sign` (`SG_CODE_bgs_sign`, `0x1f54#64`, 151 insns). -/
theorem bgsSign_spec (skSeed : Node) (d : HMsgDecoded) (s : MachineState)
    (hpc : s.pc = SG_BS_BASE) (hsp : s.getReg .x2 = DATA_BASE)
    (hsk : SkSeedInMem s skSeed) (hro : RodataAt s) (hdec : DecodedInMem s d) :
    SimRun signImage s (bgsSignIdeal skSeed d) 73000000
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = DATA_BASE ∧
        ClaimInMem t res.root ∧
        NarrNodeC t 135 res.uPath0 ∧
        (∀ j : Fin 4, NarrNodeM t (136 + j.val) (res.uPath j)) ∧
        (∀ ri : Fin 12, BgsRoundNarr t ri (res.roundRes ri)) ∧
        RegsPreserved bgsSignClob s t ∧
        MemEqOutside bgsSignMemRanges s t ∧
        c.steps ≤ 73000000 ∧
        c.cycles ≤ 350000000 ∧
        c.blocks = BGS_SIGN_BLOCKS) := by
  rw [bgsSignIdeal_eq]
  -- 1. `[0..11]` Prologue
  have hstProl := symRun_reloc bsSymProl bsIndepProl (bsSub 0 12 bsBlkProl rfl (by decide)) s hpc
    (by simp only [Result.obligs, bsSymProl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]; decide)
  set s1 := bsSymProl.res.st.toState s (bsSymProl.res.pc.eval s + (SG_BS_BASE - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hs1, SymState.toState_pc]; simp only [bsSymProl.res, E.eval]; decide
  have hregProl : RegsPreserved [.x2, .x8, .x9, .x18] s s1 := SymState.regsPreserved (by decide) s _
  have hmemProl : MemEqOutside [(BS_SP_FRAME.toNat, DATA_BASE.toNat)] s s1 := by
    rw [hs1]; apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha (BS_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    simp only [bsSymProl.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, hsp] at heq; subst heq; revert h0; decide)
  have hs1_saved : ∀ off : Nat, ∀ reg : Reg,
      ((off = 0 ∧ reg = .x1) ∨ (off = 8 ∧ reg = .x8) ∨ (off = 16 ∧ reg = .x9) ∨
       (off = 24 ∧ reg = .x18) ∨ (off = 32 ∧ reg = .x19) ∨ (off = 40 ∧ reg = .x20) ∨
       (off = 48 ∧ reg = .x21) ∨ (off = 56 ∧ reg = .x22)) →
      s1.getMem (BS_SP_FRAME + BitVec.ofNat 64 off) = s.getReg reg := by
    intro off reg hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (rw [hs1, SymState.toState_getMem]; simp [bsSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, BS_SP_FRAME, DATA_BASE])
  -- 2. `[12..38]` 12 BGS rounds
  have hrounds := bs_rounds_spec skSeed d 11 (by decide) ADDR_ROW_A ADDR_ROW_B (Or.inl ⟨rfl, rfl⟩)
    (fun _ => zeroNodeC) (fun _ => defaultBgsOwnerRes) s1 hs1_pc
    (by rw [hs1, SymState.toState_getReg]; simp [bsSymProl.res, RegFile.get, E.eval, BinOp.eval, hsp, BS_SP_FRAME, DATA_BASE])
    (by rw [hs1, SymState.toState_getReg]; simp [bsSymProl.res, RegFile.get, E.eval])
    (by rw [hs1, SymState.toState_getReg]; simp [bsSymProl.res, RegFile.get, E.eval, ADDR_ROW_A])
    (by rw [hs1, SymState.toState_getReg]; simp [bsSymProl.res, RegFile.get, E.eval, ADDR_ROW_B])
    (hsk.of_memEqOutside hmemProl (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide))
    (hro.of_memEqOutside hmemProl (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide))
    (hdec.of_memEqOutside hmemProl (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide))
    (fun hne => absurd rfl hne)
    (fun r hr => by omega)
  refine (SimRun.bind_flat (SimRun.steps_then hstProl hrounds) (m₂ := 10000)
    (fun s2 rOut c1 hP1 _ => by
      obtain ⟨c1', ⟨hs2_pc, hs2_sp, hs2_18, hrow2, hacc2, hreg2, hmem2, hc1_st, hc1_cyc, hc1_blk⟩, _, hc1_eq⟩ := hP1
      simp only [show ¬ 11 % 2 = 0 by decide, ↓reduceIte] at hs2_18 hrow2
      have hdec2 : DecodedInMem s2 d :=
        (hdec.of_memEqOutside hmemProl (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)).of_memEqOutside
          hmem2 (fun rng hrng => by
            unfold bsRdWorkRanges at hrng; simp only [show 11 < 12 by decide, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl | rfl <;> decide)
      -- 3. `[39..55]` Copy `uPath0 = row0 (uInit ^^^ 1)` to `NARR[135]` (`0x30e0`)
      set uSib := d.uInit.val ^^^ 1
      have huSib_lt : uSib < 32 := Nat.xor_lt_two_pow (n := 5) d.uInit.isLt (by decide)
      have hu64 : d.uInit.val < 32 := d.uInit.isLt
      have hux : BitVec.ofNat 64 d.uInit.val ^^^ 1#64 = BitVec.ofNat 64 uSib := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega),
          show (1#64 : Word).toNat = 1 from rfl, bv_ofNat_toNat_of_lt (by omega)]
      have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
      have hs2_pos : s2.getMem (4352#64 : Word) = BitVec.ofNat 64 d.pos.val := hdec2.1
      have hs2_uinit : s2.getMem (4360#64 : Word) = BitVec.ofNat 64 d.uInit.val := hdec2.2.1
      have hstU0A := symRun_reloc bsSymU0A bsIndepU0A (bsSub 39 13 bsBlkU0A rfl (by decide)) s2 hs2_pc
        (by simp only [Result.obligs, bsSymU0A.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hs2_18, hs2_uinit, hux, hsh5, bs_row_addr ADDR_ROW_B uSib (by omega), BitVec.add_zero, and_true, true_and]
            apply accessValid_of_nat <;> (simp only [ADDR_ROW_B, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
      set s3a := bsSymU0A.res.st.toState s2 (bsSymU0A.res.pc.eval s2 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hs3a
      have hs3a_pc : s3a.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 52) := by rw [hs3a, SymState.toState_pc]; simp only [bsSymU0A.res, E.eval]; decide
      have hregU0A : RegsPreserved [.x5, .x6, .x7, .x21, .x22] s2 s3a := SymState.regsPreserved (by decide) s2 _
      have hs3a_5 : s3a.getReg .x5 = ADDR_ROW_B + BitVec.ofNat 64 (32 * uSib) := by
        rw [hs3a, SymState.toState_getReg]; simp only [bsSymU0A.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hs2_18, hs2_uinit, hux, hsh5, bs_row_addr ADDR_ROW_B uSib (by omega), BitVec.add_zero]
      have hs3a_6 : s3a.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * 135) := by
        rw [hs3a, SymState.toState_getReg]; simp only [bsSymU0A.res, RegFile.get, E.eval]; decide
      have hmemU0A : MemEqOutside [(ADDR_NARR.toNat + 32 * 135, ADDR_NARR.toNat + 32 * 136)] s2 s3a := by
        rw [hs3a]; apply SymState.memEqOutside s2 _
        intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * 135, ADDR_NARR.toNat + 32 * 136) (by simp)
        simp only [bsSymU0A.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq
        have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_ofNat] at h0 this; omega
      have hstU0B := symRun_reloc bsSymU0B bsIndepU0B (bsSub 52 2 bsBlkU0B rfl (by decide)) s3a hs3a_pc
        (by simp only [Result.obligs, bsSymU0B.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3a_5, hs3a_6, and_true, true_and]
            refine ⟨by decide, ?_⟩
            apply accessValid_of_nat <;> (simp only [ADDR_ROW_B, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
      set s3b := bsSymU0B.res.st.toState s3a (bsSymU0B.res.pc.eval s3a + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 52)) - 0x1000#64)) with hs3b
      have hs3b_pc : s3b.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hs3b, SymState.toState_pc]; simp only [bsSymU0B.res, E.eval]; decide
      have hregU0B : RegsPreserved [.x7] s3a s3b := SymState.regsPreserved (by decide) s3a _
      have hmemU0B : MemEqOutside [(ADDR_NARR.toNat + 32 * 135, ADDR_NARR.toNat + 32 * 136)] s3a s3b := by
        rw [hs3b]; apply SymState.memEqOutside s3a _
        intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * 135, ADDR_NARR.toNat + 32 * 136) (by simp)
        simp only [bsSymU0B.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        intro heq; simp only [Addr.eval, E.eval, hs3a_6] at heq
        have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
      have hs3b_5 : s3b.getReg .x5 = ADDR_ROW_B + BitVec.ofNat 64 (32 * uSib) := (hregU0B .x5 (by decide)).trans hs3a_5
      have hs3b_6 : s3b.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * 135) := (hregU0B .x6 (by decide)).trans hs3a_6
      have hstU0C := symRun_reloc bsSymU0C bsIndepU0C (bsSub 54 2 bsBlkU0C rfl (by decide)) s3b hs3b_pc
        (by simp only [Result.obligs, bsSymU0C.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3b_5, hs3b_6, and_true, true_and]
            refine ⟨by decide, ?_⟩
            apply accessValid_of_nat <;> (simp only [ADDR_ROW_B, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
      set s3 := bsSymU0C.res.st.toState s3b (bsSymU0C.res.pc.eval s3b + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 54)) - 0x1000#64)) with hs3
      have hs3_pc : s3.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 56) := by rw [hs3, SymState.toState_pc]; simp only [bsSymU0C.res, E.eval]; decide
      have hregU0C : RegsPreserved [.x7] s3b s3 := SymState.regsPreserved (by decide) s3b _
      have hmemU0C : MemEqOutside [(ADDR_NARR.toNat + 32 * 135, ADDR_NARR.toNat + 32 * 136)] s3b s3 := by
        rw [hs3]; apply SymState.memEqOutside s3b _
        intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * 135, ADDR_NARR.toNat + 32 * 136) (by simp)
        simp only [bsSymU0C.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        intro heq; simp only [Addr.eval, E.eval, hs3b_6] at heq
        have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
      have hmem23 : MemEqOutside [(ADDR_NARR.toNat + 32 * 135, ADDR_NARR.toNat + 32 * 136)] s2 s3 := fun a ha => by
        rw [hmemU0C a ha, hmemU0B a ha, hmemU0A a ha]
      have hreg23 : RegsPreserved [.x5, .x6, .x7, .x21, .x22] s2 s3 := fun reg hreg => by
        rw [hregU0C reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
          hregU0B reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hregU0A reg hreg]
      have hu0Node := hrow2 uSib huSib_lt
      have hnarr135_3 : NarrNodeC s3 135 (rOut.1 uSib) := by
        have hne08 : ADDR_NARR + BitVec.ofNat 64 (32 * 135) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * 135 + 8) := by decide
        have hne016 : ADDR_NARR + BitVec.ofNat 64 (32 * 135) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * 135 + 16) := by decide
        have hne816 : ADDR_NARR + BitVec.ofNat 64 (32 * 135 + 8) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * 135 + 16) := by decide
        have ha1 : s3a.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * 135)) = (rOut.1 uSib).1 := by
          rw [hs3a, SymState.toState_getMem]
          simp only [bsSymU0A.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_18, hs2_uinit, hux, hsh5,
            bs_row_addr ADDR_ROW_B uSib (by omega), BitVec.add_zero, show (12512#64 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * 135) from rfl, ↓reduceIte]
          exact hu0Node.1
        have hrow8 : ADDR_ROW_B + BitVec.ofNat 64 (32 * uSib) + 8#64 = ADDR_ROW_B + BitVec.ofNat 64 (32 * uSib + 8) := by rw [BitVec.add_assoc, bv_ofNat_add]
        have hrow16 : ADDR_ROW_B + BitVec.ofNat 64 (32 * uSib) + 16#64 = ADDR_ROW_B + BitVec.ofNat 64 (32 * uSib + 16) := by rw [BitVec.add_assoc, bv_ofNat_add]
        have hn8 : ADDR_NARR + BitVec.ofNat 64 (32 * 135) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * 135 + 8) := by decide
        have hn16 : ADDR_NARR + BitVec.ofNat 64 (32 * 135) + 16#64 = ADDR_NARR + BitVec.ofNat 64 (32 * 135 + 16) := by decide
        have ha2 : s3b.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * 135 + 8)) = (rOut.1 uSib).2.1.zeroExtend 64 := by
          rw [hs3b, SymState.toState_getMem]; simp only [bsSymU0B.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3a_5, hs3a_6, hrow8, hn8, ↓reduceIte]
          rw [hmemU0A _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_ROW_B, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          exact hu0Node.2.1
        have ha3 : s3.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * 135 + 16)) = quint64 (rOut.1 uSib).2.2 := by
          rw [hs3, SymState.toState_getMem]; simp only [bsSymU0C.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3b_5, hs3b_6, hrow16, hn16, ↓reduceIte]
          rw [hmemU0B _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_ROW_B, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
            hmemU0A _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_ROW_B, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          exact hu0Node.2.2
        refine ⟨?_, ?_, ha3⟩
        · rw [hs3, SymState.toState_getMem]; simp only [bsSymU0C.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3b_6, hn16, if_neg hne016]
          rw [hs3b, SymState.toState_getMem]; simp only [bsSymU0B.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3a_6, hn8, if_neg hne08]; exact ha1
        · rw [hs3, SymState.toState_getMem]; simp only [bsSymU0C.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3b_6, hn16, if_neg hne816]; exact ha2
      -- 4. `[56..78]` Top level 5
      have hstT5I := symRun_reloc bsSymT5Init bsIndepT5Init (bsSub 56 2 bsBlkT5Init rfl (by decide)) s3 hs3_pc
        (by simp [Result.obligs, bsSymT5Init.res, Oblig.all])
      set s4 := bsSymT5Init.res.st.toState s3 (bsSymT5Init.res.pc.eval s3 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 56)) - 0x1000#64)) with hs4
      have hs4_pc : s4.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 58) := by rw [hs4, SymState.toState_pc]; simp only [bsSymT5Init.res, E.eval]; decide
      have hregT5I : RegsPreserved [.x19, .x20] s3 s4 := SymState.regsPreserved (by decide) s3 _
      have hmemT5I : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil bsMemNilT5Init s3 _
      have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 d.uInit.val := by
        rw [hregU0C .x21 (by decide), hregU0B .x21 (by decide), hs3a, SymState.toState_getReg]
        simp only [bsSymU0A.res, RegFile.get, E.eval, Addr.eval, BitVec.add_zero, hs2_uinit]
      have hs3_22 : s3.getReg .x22 = BitVec.ofNat 64 d.pos.val := by
        rw [hregU0C .x22 (by decide), hregU0B .x22 (by decide), hs3a, SymState.toState_getReg]
        simp only [bsSymU0A.res, RegFile.get, E.eval, Addr.eval, BitVec.add_zero, hs2_pos]
      have hrow4 : RowBufHolds s4 ADDR_ROW_B 32 rOut.1 :=
        (hrow2.of_memEqOutside hmem23 (by decide) (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)).of_memEqOutside
          (fun a _ => hmemT5I a) (by decide) (ranges := []) (fun _ h => by cases h)
      have htop5 := bs_top5_spec (BitVec.ofNat 64 d.pos.val) rOut.1 15 0 (by decide) s4 hs4_pc
        ((hregT5I .x18 (by decide)).trans ((hreg23 .x18 (by decide)).trans hs2_18))
        (by rw [hs4, SymState.toState_getReg]; simp [bsSymT5Init.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [bsSymT5Init.res, RegFile.get, E.eval])
        ((hregT5I .x22 (by decide)).trans hs3_22) hrow4
      refine (SimRun.bind_flat (SimRun.steps_then (((hstU0A.trans hstU0B).trans hstU0C).trans hstT5I) htop5) (m₂ := 3500)
        (fun s5 top0 c2 hP2 _ => by
          obtain ⟨c2', ⟨hs5_pc, htop5_mem, hreg5, hmem5, hc2_st, hc2_cyc, hc2_blk⟩, _, hc2_eq⟩ := hP2
          -- 5. `[79..128]` Top levels `0..3`
          have hstTMI := symRun_reloc bsSymTMInit bsIndepTMInit (bsSub 79 2 bsBlkTMInit rfl (by decide)) s5 hs5_pc
            (by simp [Result.obligs, bsSymTMInit.res, Oblig.all])
          set s6 := bsSymTMInit.res.st.toState s5 (bsSymTMInit.res.pc.eval s5 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 79)) - 0x1000#64)) with hs6
          have hs6_pc : s6.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 81) := by rw [hs6, SymState.toState_pc]; simp only [bsSymTMInit.res, E.eval]; decide
          have hregTMI : RegsPreserved [.x8, .x20] s5 s6 := SymState.regsPreserved (by decide) s5 _
          have hmemTMI : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil bsMemNilTMInit s5 _
          have hclimb := bs_topClimb_spec (BitVec.ofNat 64 d.pos.val) d.uInit.val d.uInit.isLt 3 (by decide)
            top0 (fun _ => zeroNodeM) s6 hs6_pc
            (by rw [hs6, SymState.toState_getReg]; simp [bsSymTMInit.res, RegFile.get, E.eval])
            (by rw [hs6, SymState.toState_getReg]; simp [bsSymTMInit.res, RegFile.get, E.eval])
            ((hregTMI .x21 (by decide)).trans ((hreg5 .x21 (by decide)).trans ((hregT5I .x21 (by decide)).trans hs3_21)))
            ((hregTMI .x22 (by decide)).trans ((hreg5 .x22 (by decide)).trans ((hregT5I .x22 (by decide)).trans hs3_22)))
            (fun i hi => by
              have ht := htop5_mem i (Nat.zero_le _) hi
              exact ⟨(hmemTMI _).trans ht.1, (hmemTMI _).trans ht.2.1, (hmemTMI _).trans ht.2.2⟩)
            (fun _ hj => by omega)
          refine (SimRun.bind_flat (SimRun.steps_then hstTMI hclimb) (m₂ := 30)
            (fun s7 clOut c3 hP3 _ => by
              obtain ⟨c3', ⟨hs7_pc, hm0, hm8, hm16, hm24, hup7, hreg7, hmem7, hc3_st, hc3_cyc, hc3_blk⟩, _, hc3_eq⟩ := hP3
              -- 6. `[129..140]` Copy 32B root `ADDR_HOUT` -> `ADDR_CLAIM`
              have hstCp0 := symRun_reloc bsSymCp0 bsIndepCp0 (bsSub 129 6 bsBlkCp0 rfl (by decide)) s7 hs7_pc
                (by simp [Result.obligs, bsSymCp0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
              set s8a := bsSymCp0.res.st.toState s7 (bsSymCp0.res.pc.eval s7 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 129)) - 0x1000#64)) with hs8a
              have hs8a_pc : s8a.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 135) := by rw [hs8a, SymState.toState_pc]; simp only [bsSymCp0.res, E.eval]; decide
              have hregCp0 : RegsPreserved [.x5, .x6, .x7] s7 s8a := SymState.regsPreserved (by decide) s7 _
              have hs8a_5 : s8a.getReg .x5 = ADDR_HOUT := by rw [hs8a, SymState.toState_getReg]; simp [bsSymCp0.res, RegFile.get, E.eval, ADDR_HOUT]
              have hs8a_6 : s8a.getReg .x6 = ADDR_CLAIM := by rw [hs8a, SymState.toState_getReg]; simp [bsSymCp0.res, RegFile.get, E.eval, ADDR_CLAIM]
              have hmemCp0 : MemEqOutside [(ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s7 s8a := by
                rw [hs8a]; apply SymState.memEqOutside s7 _
                intro kv hkv a ha; have h0 := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
                simp only [bsSymCp0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
                intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq
                have := congrArg BitVec.toNat heq; simp only [ADDR_CLAIM, BitVec.toNat_ofNat] at h0 this; omega
              have hstCp1 := symRun_reloc bsSymCp1 bsIndepCp1 (bsSub 135 2 bsBlkCp1 rfl (by decide)) s8a hs8a_pc
                (by simp [Result.obligs, bsSymCp1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs8a_5, hs8a_6]; decide)
              set s8b := bsSymCp1.res.st.toState s8a (bsSymCp1.res.pc.eval s8a + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 135)) - 0x1000#64)) with hs8b
              have hs8b_pc : s8b.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 137) := by rw [hs8b, SymState.toState_pc]; simp only [bsSymCp1.res, E.eval]; decide
              have hregCp1 : RegsPreserved [.x7] s8a s8b := SymState.regsPreserved (by decide) s8a _
              have hmemCp1 : MemEqOutside [(ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s8a s8b := by
                rw [hs8b]; apply SymState.memEqOutside s8a _
                intro kv hkv a ha; have h0 := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
                simp only [bsSymCp1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
                intro heq; simp only [Addr.eval, E.eval, hs8a_6] at heq
                have := congrArg BitVec.toNat heq; simp only [ADDR_CLAIM, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
              have hs8b_5 : s8b.getReg .x5 = ADDR_HOUT := (hregCp1 .x5 (by decide)).trans hs8a_5
              have hs8b_6 : s8b.getReg .x6 = ADDR_CLAIM := (hregCp1 .x6 (by decide)).trans hs8a_6
              have hstCp2 := symRun_reloc bsSymCp2 bsIndepCp2 (bsSub 137 2 bsBlkCp2 rfl (by decide)) s8b hs8b_pc
                (by simp [Result.obligs, bsSymCp2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs8b_5, hs8b_6]; decide)
              set s8c := bsSymCp2.res.st.toState s8b (bsSymCp2.res.pc.eval s8b + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 137)) - 0x1000#64)) with hs8c
              have hs8c_pc : s8c.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 139) := by rw [hs8c, SymState.toState_pc]; simp only [bsSymCp2.res, E.eval]; decide
              have hregCp2 : RegsPreserved [.x7] s8b s8c := SymState.regsPreserved (by decide) s8b _
              have hmemCp2 : MemEqOutside [(ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s8b s8c := by
                rw [hs8c]; apply SymState.memEqOutside s8b _
                intro kv hkv a ha; have h0 := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
                simp only [bsSymCp2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
                intro heq; simp only [Addr.eval, E.eval, hs8b_6] at heq
                have := congrArg BitVec.toNat heq; simp only [ADDR_CLAIM, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
              have hs8c_5 : s8c.getReg .x5 = ADDR_HOUT := (hregCp2 .x5 (by decide)).trans hs8b_5
              have hs8c_6 : s8c.getReg .x6 = ADDR_CLAIM := (hregCp2 .x6 (by decide)).trans hs8b_6
              have hstCp3 := symRun_reloc bsSymCp3 bsIndepCp3 (bsSub 139 2 bsBlkCp3 rfl (by decide)) s8c hs8c_pc
                (by simp [Result.obligs, bsSymCp3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs8c_5, hs8c_6]; decide)
              set s8 := bsSymCp3.res.st.toState s8c (bsSymCp3.res.pc.eval s8c + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 139)) - 0x1000#64)) with hs8
              have hs8_pc : s8.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 141) := by rw [hs8, SymState.toState_pc]; simp only [bsSymCp3.res, E.eval]; decide
              have hregCp3 : RegsPreserved [.x7] s8c s8 := SymState.regsPreserved (by decide) s8c _
              have hmemCp3 : MemEqOutside [(ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s8c s8 := by
                rw [hs8]; apply SymState.memEqOutside s8c _
                intro kv hkv a ha; have h0 := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
                simp only [bsSymCp3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
                intro heq; simp only [Addr.eval, E.eval, hs8c_6] at heq
                have := congrArg BitVec.toNat heq; simp only [ADDR_CLAIM, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
              have hmem78 : MemEqOutside [(ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s7 s8 := fun a ha => by
                rw [hmemCp3 a ha, hmemCp2 a ha, hmemCp1 a ha, hmemCp0 a ha]
              have hreg78 : RegsPreserved [.x5, .x6, .x7] s7 s8 := fun reg hreg => by
                rw [hregCp3 reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
                  hregCp2 reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
                  hregCp1 reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hregCp0 reg hreg]
              have hclaim8 : ClaimInMem s8 clOut.1 := by
                have hc0 : s8a.getMem ADDR_CLAIM = clOut.1.extractLsb' 0 64 := by
                  rw [hs8a, SymState.toState_getMem]; simp [bsSymCp0.res, memEval, Addr.eval, E.eval, ADDR_CLAIM, ADDR_HOUT, hm0]
                have hc1 : s8b.getMem (ADDR_CLAIM + 8#64) = clOut.1.extractLsb' 64 64 := by
                  rw [hs8b, SymState.toState_getMem]; simp only [bsSymCp1.res, memEval, Addr.eval, E.eval, hs8a_5, hs8a_6, ↓reduceIte]
                  rw [hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hm8
                have hc2 : s8c.getMem (ADDR_CLAIM + 16#64) = clOut.1.extractLsb' 128 64 := by
                  rw [hs8c, SymState.toState_getMem]; simp only [bsSymCp2.res, memEval, Addr.eval, E.eval, hs8b_5, hs8b_6, ↓reduceIte]
                  rw [hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
                    hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hm16
                have hc3 : s8.getMem (ADDR_CLAIM + 24#64) = clOut.1.extractLsb' 192 64 := by
                  rw [hs8, SymState.toState_getMem]; simp only [bsSymCp3.res, memEval, Addr.eval, E.eval, hs8c_5, hs8c_6, ↓reduceIte]
                  rw [hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
                    hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
                    hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hm24
                refine ⟨?_, ?_, ?_, hc3⟩
                · rw [hs8, SymState.toState_getMem]; simp only [bsSymCp3.res, memEval, Addr.eval, E.eval, hs8c_6, show ADDR_CLAIM ≠ ADDR_CLAIM + 24#64 by decide, ↓reduceIte]
                  rw [hs8c, SymState.toState_getMem]; simp only [bsSymCp2.res, memEval, Addr.eval, E.eval, hs8b_6, show ADDR_CLAIM ≠ ADDR_CLAIM + 16#64 by decide, ↓reduceIte]
                  rw [hs8b, SymState.toState_getMem]; simp only [bsSymCp1.res, memEval, Addr.eval, E.eval, hs8a_6, show ADDR_CLAIM ≠ ADDR_CLAIM + 8#64 by decide, ↓reduceIte]; exact hc0
                · rw [hs8, SymState.toState_getMem]; simp only [bsSymCp3.res, memEval, Addr.eval, E.eval, hs8c_6, show ADDR_CLAIM + 8#64 ≠ ADDR_CLAIM + 24#64 by decide, ↓reduceIte]
                  rw [hs8c, SymState.toState_getMem]; simp only [bsSymCp2.res, memEval, Addr.eval, E.eval, hs8b_6, show ADDR_CLAIM + 8#64 ≠ ADDR_CLAIM + 16#64 by decide, ↓reduceIte]; exact hc1
                · rw [hs8, SymState.toState_getMem]; simp only [bsSymCp3.res, memEval, Addr.eval, E.eval, hs8c_6, show ADDR_CLAIM + 16#64 ≠ ADDR_CLAIM + 24#64 by decide, ↓reduceIte]; exact hc2
              -- 7. `[141..150]` Epilogue + `ret`
              have hs8_sp : s8.getReg .x2 = BS_SP_FRAME := by
                rw [hreg78 .x2 (by decide), hreg7 .x2 (by decide), hregTMI .x2 (by decide),
                  hreg5 .x2 (by decide), hregT5I .x2 (by decide), hreg23 .x2 (by decide), hs2_sp]
              have hstEp := symRun_reloc bsSymEp bsIndepEp (bsSub 141 9 bsBlkEp rfl (by decide)) s8 hs8_pc
                (by simp only [Result.obligs, bsSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs8_sp, BitVec.add_zero]; decide)
              set s9 := bsSymEp.res.st.toState s8 (bsSymEp.res.pc.eval s8 + ((SG_BS_BASE + BitVec.ofNat 64 (4 * 141)) - 0x1000#64)) with hs9
              have hs9_pc : s9.pc = SG_BS_BASE + BitVec.ofNat 64 (4 * 150) := by rw [hs9, SymState.toState_pc]; simp only [bsSymEp.res, E.eval]; decide
              have hregEp : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22] s8 s9 := SymState.regsPreserved (by decide) s8 _
              have hmemEp : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil bsMemNilEp s8 _
              have hret := Steps.of_ret codeAt_SG_bgs_sign 150 rfl s9 hs9_pc
              set t := s9.setPC (s9.getReg .x1 &&& ~~~1#64) with ht
              have hmem1t : MemEqOutside [(0x1000, 0x1060), (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32),
                  (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 128),
                  (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * 49),
                  (ADDR_NARR.toNat + 32 * 135, ADDR_NARR.toNat + 32 * 140),
                  (ADDR_ROW_A.toNat, ADDR_TOP.toNat + 32 * 32),
                  (BO_SP_FRAME.toNat, BS_SP_FRAME.toNat)] s1 t := fun a ha => by
                have hH := ha (0x1000, 0x1060) (by simp)
                have hC := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
                have hO := ha (ADDR_OSTACK.toNat, ADDR_OSTACK.toNat + 128) (by simp)
                have hN0 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * 49) (by simp)
                have hN1 := ha (ADDR_NARR.toNat + 32 * 135, ADDR_NARR.toNat + 32 * 140) (by simp)
                have hRT := ha (ADDR_ROW_A.toNat, ADDR_TOP.toNat + 32 * 32) (by simp)
                have hS := ha (BO_SP_FRAME.toNat, BS_SP_FRAME.toNat) (by simp)
                rw [ht, MachineState.getMem_setPC, hmemEp a,
                  hmem78 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hC),
                  hmem7 a (fun rng hrng => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl | rfl
                    · exact hH
                    · simp only [ADDR_ROW_A, ADDR_TOP, BitVec.toNat_ofNat] at hRT ⊢; omega
                    · rcases hN1 with h | h
                      · exact Or.inl (Nat.lt_of_lt_of_le h (by decide))
                      · exact Or.inr h),
                  hmemTMI a,
                  hmem5 a (fun rng hrng => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl
                    · exact hH
                    · simp only [ADDR_ROW_A, ADDR_TOP, BitVec.toNat_ofNat] at hRT ⊢; omega),
                  hmemT5I a,
                  hmem23 a (fun rng hrng => by
                    simp only [List.mem_singleton] at hrng; subst hrng
                    rcases hN1 with h | h
                    · exact Or.inl h
                    · exact Or.inr (Nat.le_trans (by decide) h)),
                  hmem2 a (fun rng hrng => by
                    unfold bsRdWorkRanges at hrng
                    simp only [show 11 < 12 by decide, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl | rfl | rfl | rfl
                    · exact hH
                    · exact hO
                    · exact hN0
                    · simp only [ADDR_ROW_A, ADDR_ROW_B, ADDR_TOP, BitVec.toNat_ofNat] at hRT ⊢; omega
                    · exact hS)]
              have hsaved8 : ∀ off : Nat, off < 64 → s8.getMem (BS_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (BS_SP_FRAME + BitVec.ofNat 64 off) :=
                fun off hoff => by
                  have hto : (BS_SP_FRAME + BitVec.ofNat 64 off).toNat = BS_SP_FRAME.toNat + off := by
                    simp only [BS_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  have hEq := hmem1t (BS_SP_FRAME + BitVec.ofNat 64 off) (fun rng hrng => by
                    rw [hto]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      (simp only [ADDR_CLAIM, ADDR_OSTACK, ADDR_NARR, ADDR_ROW_A, ADDR_TOP, BO_SP_FRAME, BS_SP_FRAME, BitVec.toNat_ofNat]; omega))
                  rw [ht, MachineState.getMem_setPC, hmemEp] at hEq; exact hEq
              have hs9_1 : s9.getReg .x1 = s.getReg .x1 := by
                rw [hs9, SymState.toState_getReg]; simp only [bsSymEp.res, RegFile.get, E.eval, Addr.eval, hs8_sp, BitVec.add_zero]
                have h0 := hsaved8 0 (by decide); simp only [BitVec.add_zero] at h0; rw [h0]; exact hs1_saved 0 .x1 (by simp)
              have hmem8t : ∀ a, t.getMem a = s8.getMem a := fun a => by rw [ht, MachineState.getMem_setPC, hmemEp]
              refine (SimRun.of_steps_val ({ root := clOut.1, uPath0 := rOut.1 uSib, uPath := clOut.2, roundRes := rOut.2 } : BgsSignRes)
                (((((hstCp0.trans hstCp1).trans hstCp2).trans hstCp3).trans hstEp).trans hret)).conseq
                (by simp only [bsSymCp0.res, bsSymCp1.res, bsSymCp2.res, bsSymCp3.res, bsSymEp.res]; decide) ?_
              rintro t' res' c0 ⟨rfl, rfl, rfl⟩ _
              refine ⟨by change s9.getReg .x1 &&& ~~~1#64 = _; rw [hs9_1],
                by rw [ht, MachineState.getReg_setPC, hs9, SymState.toState_getReg]; simp [bsSymEp.res, RegFile.get, E.eval, BinOp.eval, hs8_sp, BS_SP_FRAME, DATA_BASE],
                ⟨(hmem8t _).trans hclaim8.1, (hmem8t _).trans hclaim8.2.1, (hmem8t _).trans hclaim8.2.2.1, (hmem8t _).trans hclaim8.2.2.2⟩,
                ?_, ?_, ?_, ?_, ?_,
                by rw [hc1_eq, hc2_eq, hc3_eq]
                   change c1'.steps ≤ bsRoundSteps 12 at hc1_st
                   have := bsRoundSteps_12
                   simp only [ExecCost.add, bsSymProl.res, bsSymU0A.res, bsSymU0B.res, bsSymU0C.res, bsSymT5Init.res,
                     bsSymTMInit.res, bsSymCp0.res, bsSymCp1.res, bsSymCp2.res, bsSymCp3.res, bsSymEp.res] at hc1_st hc2_st hc3_st ⊢; omega,
                by rw [hc1_eq, hc2_eq, hc3_eq]
                   change c1'.cycles ≤ bsRoundCycles 12 at hc1_cyc
                   have := bsRoundCycles_12
                   simp only [ExecCost.add, bsSymProl.res, bsSymU0A.res, bsSymU0B.res, bsSymU0C.res, bsSymT5Init.res,
                     bsSymTMInit.res, bsSymCp0.res, bsSymCp1.res, bsSymCp2.res, bsSymCp3.res, bsSymEp.res] at hc1_cyc hc2_cyc hc3_cyc ⊢; omega,
                by rw [hc1_eq, hc2_eq, hc3_eq]; change c1'.blocks = bgsRoundsBlocks 12 at hc1_blk
                   simp only [ExecCost.add, hc1_blk, hc2_blk, hc3_blk]; have := bgsRoundsBlocks_12; omega⟩
              · -- `NarrNodeC t 135 (rOut.1 uSib)`
                have hmem3t : MemEqOutside [(0x1000, 0x1060), (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32),
                    (ADDR_TOP.toNat, ADDR_TOP.toNat + 32 * 32),
                    (ADDR_NARR.toNat + 32 * 136, ADDR_NARR.toNat + 32 * 140)] s3 t := fun a ha => by
                  have hH := ha (0x1000, 0x1060) (by simp)
                  have hC := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
                  have hT := ha (ADDR_TOP.toNat, ADDR_TOP.toNat + 32 * 32) (by simp)
                  have hN := ha (ADDR_NARR.toNat + 32 * 136, ADDR_NARR.toNat + 32 * 140) (by simp)
                  rw [hmem8t a, hmem78 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hC),
                    hmem7 a (fun rng hrng => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl | rfl <;> [exact hH; exact hT; exact hN]),
                    hmemTMI a,
                    hmem5 a (fun rng hrng => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl
                      · exact hH
                      · simpa only [Nat.mul_zero, Nat.add_zero] using hT),
                    hmemT5I a]
                exact narrNodeC_of_memEqOutside hnarr135_3 hmem3t (by decide) (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl <;> (simp only [ADDR_CLAIM, ADDR_TOP, ADDR_NARR, BitVec.toNat_ofNat]; omega))
              · -- `∀ j : Fin 4, NarrNodeM t (136 + j.val) (clOut.2 j)`
                intro j
                exact narrNodeM_of_memEqOutside (hup7 j) (fun a ha => (hmem8t a).trans (hmem78 a ha)) (by omega)
                  (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_CLAIM, ADDR_NARR, BitVec.toNat_ofNat]; omega)
              · -- `∀ ri : Fin 12, BgsRoundNarr t ri (rOut.2 ri)`
                intro ri
                have hmem2t : MemEqOutside [(0x1000, 0x1060), (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32),
                    (ADDR_TOP.toNat, ADDR_TOP.toNat + 32 * 32),
                    (ADDR_NARR.toNat + 32 * 135, ADDR_NARR.toNat + 32 * 140)] s2 t := fun a ha => by
                  have hH := ha (0x1000, 0x1060) (by simp)
                  have hC := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
                  have hT := ha (ADDR_TOP.toNat, ADDR_TOP.toNat + 32 * 32) (by simp)
                  have hN := ha (ADDR_NARR.toNat + 32 * 135, ADDR_NARR.toNat + 32 * 140) (by simp)
                  rw [hmem8t a, hmem78 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hC),
                    hmem7 a (fun rng hrng => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl | rfl
                      · exact hH
                      · exact hT
                      · rcases hN with h | h
                        · exact Or.inl (Nat.lt_of_lt_of_le h (by decide))
                        · exact Or.inr h),
                    hmemTMI a,
                    hmem5 a (fun rng hrng => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl
                      · exact hH
                      · simpa only [Nat.mul_zero, Nat.add_zero] using hT),
                    hmemT5I a,
                    hmem23 a (fun rng hrng => by
                      simp only [List.mem_singleton] at hrng; subst hrng
                      rcases hN with h | h
                      · exact Or.inl h
                      · exact Or.inr (Nat.le_trans (by decide) h))]
                have h49 := (bgsRoundNarr_bounds ri).2
                exact (hacc2 ri).of_memEqOutside hmem2t (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl <;> (simp only [ADDR_CLAIM, ADDR_TOP, ADDR_NARR, BitVec.toNat_ofNat]; omega))
              · -- `RegsPreserved bgsSignClob s t`
                intro reg hreg
                rw [ht, MachineState.getReg_setPC]
                by_cases h1 : reg = .x1; · subst h1; exact hs9_1
                by_cases h2 : reg = .x2; · subst h2; rw [hs9, SymState.toState_getReg]; simp [bsSymEp.res, RegFile.get, E.eval, BinOp.eval, hs8_sp, BS_SP_FRAME, DATA_BASE, hsp]
                by_cases h8 : reg = .x8; · subst h8; rw [hs9, SymState.toState_getReg]; simp only [bsSymEp.res, RegFile.get, E.eval, Addr.eval, hs8_sp]; exact (hsaved8 8 (by decide)).trans (hs1_saved 8 .x8 (by simp))
                by_cases h9 : reg = .x9; · subst h9; rw [hs9, SymState.toState_getReg]; simp only [bsSymEp.res, RegFile.get, E.eval, Addr.eval, hs8_sp]; exact (hsaved8 16 (by decide)).trans (hs1_saved 16 .x9 (by simp))
                by_cases h18 : reg = .x18; · subst h18; rw [hs9, SymState.toState_getReg]; simp only [bsSymEp.res, RegFile.get, E.eval, Addr.eval, hs8_sp]; exact (hsaved8 24 (by decide)).trans (hs1_saved 24 .x18 (by simp))
                by_cases h19 : reg = .x19; · subst h19; rw [hs9, SymState.toState_getReg]; simp only [bsSymEp.res, RegFile.get, E.eval, Addr.eval, hs8_sp]; exact (hsaved8 32 (by decide)).trans (hs1_saved 32 .x19 (by simp))
                by_cases h20 : reg = .x20; · subst h20; rw [hs9, SymState.toState_getReg]; simp only [bsSymEp.res, RegFile.get, E.eval, Addr.eval, hs8_sp]; exact (hsaved8 40 (by decide)).trans (hs1_saved 40 .x20 (by simp))
                by_cases h21 : reg = .x21; · subst h21; rw [hs9, SymState.toState_getReg]; simp only [bsSymEp.res, RegFile.get, E.eval, Addr.eval, hs8_sp]; exact (hsaved8 48 (by decide)).trans (hs1_saved 48 .x21 (by simp))
                by_cases h22 : reg = .x22; · subst h22; rw [hs9, SymState.toState_getReg]; simp only [bsSymEp.res, RegFile.get, E.eval, Addr.eval, hs8_sp]; exact (hsaved8 56 (by decide)).trans (hs1_saved 56 .x22 (by simp))
                have hreg' : reg ∉ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x28, .x29, .x30, .x31] := by
                  intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    first | exact h1 rfl | exact h2 rfl | exact h8 rfl | exact h9 rfl | exact h18 rfl | exact h19 rfl | exact h20 rfl | exact h21 rfl | exact h22 rfl | exact hreg (by decide)
                rw [hregEp reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
                  hreg78 reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
                  hreg7 reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
                  hregTMI reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
                  hreg5 reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
                  hregT5I reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
                  hreg23 reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
                  hreg2 reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
                  hregProl reg (fun hm => hreg' (reg_mem_of_subset rfl hm))]
              · -- `MemEqOutside bgsSignMemRanges s t`
                intro a ha
                have hS := ha (BO_SP_FRAME.toNat, DATA_BASE.toNat) (by unfold bgsSignMemRanges; simp)
                rw [hmem1t a (fun rng hrng => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ha _ (by unfold bgsSignMemRanges; simp)
                      · exact ha _ (by unfold bgsSignMemRanges; simp)
                      · exact ha _ (by unfold bgsSignMemRanges; simp)
                      · exact ha _ (by unfold bgsSignMemRanges; simp)
                      · exact ha _ (by unfold bgsSignMemRanges; simp)
                      · exact ha _ (by unfold bgsSignMemRanges; simp)
                      · simp only [BO_SP_FRAME, BS_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat] at hS ⊢; omega),
                    hmemProl a (fun rng hrng => by
                      simp only [List.mem_singleton] at hrng; subst hrng
                      simp only [BO_SP_FRAME, BS_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat] at hS ⊢; omega)])).conseq
            (by simp only [bsSymTMInit.res]; omega) (fun _ _ _ h _ => h))).conseq
        (by simp only [bsSymU0A.res, bsSymU0B.res, bsSymU0C.res, bsSymT5Init.res]; omega) (fun _ _ _ h _ => h))).conseq
    (by exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left bsRoundSteps_12 _) _) (by simp only [bsSymProl.res]; decide))
    (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.F5_2871.Machine.BgsSignProof



