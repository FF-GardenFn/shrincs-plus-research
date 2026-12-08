import ShrincsGolfCandidate.Tail7.Machine.SearchBlocks

/-!
# Tail7 `match_search` refines `matchSearch` (package M-search)

`matchSearch_spec : MatchSearchSpec` (statement in `SearchStmt.lean`).

Proof shape: the setup block (words `0..41`) establishes the loop invariant `MsLoopInv` at `ms_loop` (word `42`)
with counter `0`; `ms_loop` is an induction on the remaining fuel `n` against `matchLoop … n c`
(`c + n = 28672`); one trial is `ms_iter` (block A, HASH `F1`) → `ms_segB` (block B, HASH `F2`) →
`ms_segC` (block C, HASH `F3`) → `ms_tail` (the `f7` test; on a match block F and `ret`, else block E and
either the next trial or block X and `ret`). The cache-update lemma is `ms_l3CacheAt_setSpine`
(`SearchLemmas.lean`).

Cost per trial: `34` steps and `427` cycles on a miss, `48` and `444` on the match, `+2` at the cap; the loop
bound for fuel `n ≥ 1` is `34 n + 14` steps and `427 n + 17` cycles, and the whole call
`42 + 34 · 28672 + 14 = 974,904 ≤ MS_MAX_STEPS`, `42 + 427 · 28672 + 17 = 12,243,003 ≤ MS_MAX_CYCLES`.
-/

namespace ShrincsGolfCandidate.Tail7.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache
open ShrincsGolfCandidate.Tail7

set_option maxRecDepth 100000

/-! ### A HASH after straight-line steps, then a continuation -/

theorem SimRun.ms_hash_seq {image : Image} {u uE : MachineState} {k cyc : Nat} {q : Query} {β : Type}
    {cont : BitVec 256 → OracleComp HashSpec β} {m mc : Nat} {Q : MachineState → β → Prop}
    (hst : Steps image u k cyc uE) (hf : fetch image uE = some (.base .ECALL))
    (h5 : uE.getReg .x5 = 0#64) (hv : hashArgumentsValid uE = true) (hq : hashInput uE = q)
    (hb : q.blocks = 1)
    (hk : ∀ a, SimRun image (writeHash uE a) (cont a) m
      (fun t r c => Q t r ∧ c.steps ≤ m ∧ c.cycles ≤ mc)) :
    SimRun image u (qQuery q >>= cont) (k + 1 + m)
      (fun t r c => Q t r ∧ c.steps ≤ k + 1 + m ∧ c.cycles ≤ cyc + 130 + mc) := by
  have h1 := SimRun.steps_then hst (SimRun.of_hash hf h5 hv hq)
  refine (SimRun.bind (m₂ := m) (P₂ := fun _ _ _ t r c => Q t r ∧ c.steps ≤ m ∧ c.cycles ≤ mc) h1
    (fun t a c₁ hP _ => ?_)).conseq le_rfl ?_
  · obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
    exact hk a
  · rintro t r c ⟨t1, a, c₁, c₂, ⟨c', ⟨_, rfl⟩, _, rfl⟩, _, ⟨hQ, hs, hcy⟩, _, rfl⟩ _
    refine ⟨hQ, ?_, ?_⟩ <;> simp only [ExecCost.add, hb, ORACLE_QUERY_RISCV_CYCLES] <;> omega

/-! ### Frames, the trial's writes, and the invariant -/

/-- The 19 dwords of the three frames that stay constant through the loop. -/
structure MsFrameAt (u : MachineState) (kl kr s6 s7 : Node) : Prop where
  h1 : u.getMem 0x1000#64 = 0x50073200#64
  b1w2 : u.getMem 0x1010#64 = nodeLo0 kl
  b1w3 : u.getMem 0x1018#64 = nodeLo1 kl
  b1w4 : u.getMem 0x1020#64 = nodeLo0 kr
  b1w5 : u.getMem 0x1028#64 = nodeLo1 kr
  b1w6 : u.getMem 0x1030#64 = 0#64
  b1w7 : u.getMem 0x1038#64 = 0#64
  h2 : u.getMem 0x1040#64 = 0x60033200#64
  b2w1 : u.getMem 0x1048#64 = 0#64
  b2w2 : u.getMem 0x1050#64 = nodeLo0 s6
  b2w3 : u.getMem 0x1058#64 = nodeLo1 s6
  b2w6 : u.getMem 0x1070#64 = 0#64
  b2w7 : u.getMem 0x1078#64 = 0#64
  h3 : u.getMem 0x1080#64 = 0x70013200#64
  b3w1 : u.getMem 0x1088#64 = 0#64
  b3w2 : u.getMem 0x1090#64 = nodeLo0 s7
  b3w3 : u.getMem 0x1098#64 = nodeLo1 s7
  b3w6 : u.getMem 0x10b0#64 = 0#64
  b3w7 : u.getMem 0x10b8#64 = 0#64

/-- `v` agrees with `u` on every dword but `B1.w1`, `B2.w4/5`, `B3.w4/5` and `HOUT`. -/
def MsTrialMemEq (u v : MachineState) : Prop :=
  ∀ a : Word, a ≠ 0x1008#64 → a ≠ 0x1060#64 → a ≠ 0x1068#64 → a ≠ 0x10a0#64 → a ≠ 0x10a8#64 →
    (a.toNat < 0x1200 ∨ 0x1220 ≤ a.toNat) → v.getMem a = u.getMem a

theorem MsTrialMemEq.of_eq {u v : MachineState} (h : ∀ a, v.getMem a = u.getMem a) : MsTrialMemEq u v :=
  fun a _ _ _ _ _ _ => h a

theorem MsTrialMemEq.writeHash (u : MachineState) (h12 : u.getReg .x12 = 0x1200#64) (a : BitVec 256) :
    MsTrialMemEq u (writeHash u a) := by
  intro addr _ _ _ _ _ hout
  apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert hout <;> decide

theorem MsFrameAt.of_trialMemEq {u v : MachineState} {kl kr s6 s7 : Node} (hf : MsFrameAt u kl kr s6 s7)
    (hm : MsTrialMemEq u v) : MsFrameAt v kl kr s6 s7 where
  h1 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.h1
  b1w2 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b1w2
  b1w3 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b1w3
  b1w4 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b1w4
  b1w5 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b1w5
  b1w6 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b1w6
  b1w7 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b1w7
  h2 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.h2
  b2w1 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b2w1
  b2w2 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b2w2
  b2w3 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b2w3
  b2w6 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b2w6
  b2w7 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b2w7
  h3 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.h3
  b3w1 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b3w1
  b3w2 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b3w2
  b3w3 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b3w3
  b3w6 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b3w6
  b3w7 := (hm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf.b3w7

/-- Registers a trial may change. -/
def msTrialClob : List Reg := [.x6, .x7, .x10, .x13, .x28, .x29, .x30, .x31]

theorem msTrialClob_sub : ∀ r ∈ msTrialClob, r ∈ matchSearchClob := by decide

/-- What holds at every point of the loop, relative to the entry state `s0`. -/
structure MsCommon (s0 u : MachineState) (kl kr s6 s7 xL : Node) : Prop where
  r5 : u.getReg .x5 = 0#64
  r11 : u.getReg .x11 = 64#64
  r12 : u.getReg .x12 = 0x1200#64
  r14 : u.getReg .x14 = 28672#64
  r15 : u.getReg .x15 = 130#64
  r16 : u.getReg .x16 = nodeLo1 xL
  r17 : u.getReg .x17 = 0x1000#64
  frame : MsFrameAt u kl kr s6 s7
  regs : RegsPreserved matchSearchClob s0 u
  mem : MemEqOutside [(0x1000, 0x10c0), (0x1200, 0x1220)] s0 u

theorem ms_ne_of_out {a : Word} {lo hi : Nat} (h : a.toNat < lo ∨ hi ≤ a.toNat) (b : Word)
    (hb : lo ≤ b.toNat ∧ b.toNat < hi) : a ≠ b := by
  rintro rfl; omega

theorem MsCommon.step {s0 u v : MachineState} {kl kr s6 s7 xL : Node} {R : List Reg}
    (hc : MsCommon s0 u kl kr s6 s7 xL) (hr : RegsPreserved R u v) (hR : ∀ r ∈ R, r ∈ msTrialClob)
    (hm : MsTrialMemEq u v) : MsCommon s0 v kl kr s6 s7 xL := by
  have keep : ∀ r, r ∉ msTrialClob → v.getReg r = u.getReg r := fun r h => hr r (fun hm => h (hR r hm))
  refine ⟨(keep .x5 (by decide)).trans hc.r5, (keep .x11 (by decide)).trans hc.r11,
    (keep .x12 (by decide)).trans hc.r12, (keep .x14 (by decide)).trans hc.r14,
    (keep .x15 (by decide)).trans hc.r15, (keep .x16 (by decide)).trans hc.r16,
    (keep .x17 (by decide)).trans hc.r17, hc.frame.of_trialMemEq hm,
    hc.regs.trans hr (fun _ h => h) (fun r h => msTrialClob_sub r (hR r h)), ?_⟩
  intro a ha
  have h1 := ha (0x1000, 0x10c0) (by simp)
  have h2 := ha (0x1200, 0x1220) (by simp)
  rw [hm a (ms_ne_of_out h1 _ (by decide)) (ms_ne_of_out h1 _ (by decide)) (ms_ne_of_out h1 _ (by decide))
    (ms_ne_of_out h1 _ (by decide)) (ms_ne_of_out h1 _ (by decide)) h2]
  exact hc.mem a ha

/-- The first three dwords of `HOUT` hold the answer `a`. -/
def MsHoutW (v : MachineState) (a : BitVec 256) : Prop :=
  v.getMem 0x1200#64 = a.extractLsb' 0 64 ∧ v.getMem 0x1208#64 = a.extractLsb' 64 64 ∧
    v.getMem 0x1210#64 = a.extractLsb' 128 64

theorem ms_houtW_writeHash (u : MachineState) (h12 : u.getReg .x12 = 0x1200#64) (a : BitVec 256) :
    MsHoutW (writeHash u a) a := by
  have hw := writeHash_getMem_words u a
  rw [h12] at hw
  exact ⟨hw.1, by simpa using hw.2.1, by simpa using hw.2.2.1⟩

theorem MsCommon.writeHash {s0 u : MachineState} {kl kr s6 s7 xL : Node} (hc : MsCommon s0 u kl kr s6 s7 xL)
    (a : BitVec 256) : MsCommon s0 (writeHash u a) kl kr s6 s7 xL :=
  hc.step (R := []) (writeHash_regsPreserved [] u a) (by decide) (MsTrialMemEq.writeHash u hc.r12 a)

theorem ms_pc_add4 (base : Word) (k k' : Nat) (h : k + 1 = k') :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * k') := by
  rw [BitVec.add_assoc, bv_ofNat_add, show 4 * k + 4 = 4 * k' by omega]

/-- The loop invariant at `ms_loop` (word `42`) with counter `c`. -/
def MsLoopInv (base : Word) (s0 : MachineState) (kl kr s6 s7 xL : Node) (c : Nat) (u : MachineState) : Prop :=
  u.pc = base + BitVec.ofNat 64 (4 * 42) ∧ u.getReg .x13 = BitVec.ofNat 64 c ∧ MsCommon s0 u kl kr s6 s7 xL

/-- What the loop guarantees at its exit, by result. -/
def MsLoopRes (s0 t : MachineState) : Option (BitVec 256 × BitVec 256 × BitVec 256) → Prop
  | none => t.getReg .x10 = 1#64 ∧ MemEqOutside [(0x1000, 0x10c0), (0x1200, 0x1220)] s0 t
  | some (a, b, y) => t.getReg .x10 = 0#64 ∧ MemEqOutside matchSearchMem s0 t ∧
      t.getMem 0x801e0#64 = nodeLo0 (merkleNodeOf a) ∧ t.getMem 0x801e8#64 = nodeLo1 (merkleNodeOf a) ∧
      t.getMem 0x800e0#64 = nodeLo0 (merkleNodeOf b) ∧ t.getMem 0x800e8#64 = nodeLo1 (merkleNodeOf b) ∧
      t.getMem 0x80060#64 = nodeLo0 (merkleNodeOf y) ∧ t.getMem 0x80068#64 = nodeLo1 (merkleNodeOf y)

/-- Returned to `ra`, registers outside the clobber list preserved, and the result-specific facts. -/
def MsLoopCore (s0 t : MachineState) (r : Option (BitVec 256 × BitVec 256 × BitVec 256)) : Prop :=
  t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved matchSearchClob s0 t ∧ MsLoopRes s0 t r

theorem ms_ret_core {s0 w : MachineState} (hw : RegsPreserved matchSearchClob s0 w) :
    (w.setPC (w.getReg .x1 &&& ~~~1#64)).pc = s0.getReg .x1 &&& ~~~1#64 ∧
    RegsPreserved matchSearchClob s0 (w.setPC (w.getReg .x1 &&& ~~~1#64)) :=
  ⟨by show w.getReg .x1 &&& ~~~1#64 = _; rw [hw .x1 (by decide)],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hw r hr⟩

/-! ### One trial -/

section Loop

variable {image : Image} {base : Word} (hcode : CodeAt image base matchSearchCode)
  (s0 : MachineState) (kl kr s6 s7 xL : Node)
include hcode

set_option maxHeartbeats 1000000 in
/-- From word `69` (after the third HASH): the test; on a match the cache writes and `ret`, else the
    counter step and either the next trial (`ih`) or the cap exit. -/
theorem ms_tail (m c : Nat) (hcm : c + (m + 1) = 28672) (a b y : BitVec 256) (w : MachineState)
    (hpc : w.pc = base + BitVec.ofNat 64 (4 * 69)) (hx13 : w.getReg .x13 = BitVec.ofNat 64 c)
    (hcom : MsCommon s0 w kl kr s6 s7 xL) (hh : MsHoutW w y)
    (hx6 : w.getReg .x6 = nodeLo0 (merkleNodeOf a)) (hx7 : w.getReg .x7 = nodeLo1 (merkleNodeOf a))
    (hx28 : w.getReg .x28 = nodeLo0 (merkleNodeOf b)) (hx29 : w.getReg .x29 = nodeLo1 (merkleNodeOf b))
    (ih : 1 ≤ m → ∀ u', MsLoopInv base s0 kl kr s6 s7 xL (c + 1) u' →
      SimRun image u' (matchLoop kl kr s6 s7 xL m (c + 1)) (34 * m + 14)
        (fun t r cost => MsLoopCore s0 t r ∧ cost.steps ≤ 34 * m + 14 ∧ cost.cycles ≤ 427 * m + 17)) :
    SimRun image w (if f7 (merkleNodeOf y) = f7 xL then pure (some (a, b, y))
        else matchLoop kl kr s6 s7 xL m (c + 1)) (34 * m + 21)
      (fun t r cost => MsLoopCore s0 t r ∧ cost.steps ≤ 34 * m + 21 ∧ cost.cycles ≤ 427 * m + 24) := by
  obtain ⟨w1, hstD, hpcD, hD30, hDmem, hDregs⟩ := msBlkD_spec hcode w hpc hcom.r12
  have htest : msTestWord (w.getMem 0x1208#64) (w.getReg .x16) = 0#64 ↔ f7 (merkleNodeOf y) = f7 xL := by
    rw [hh.2.1, hcom.r16]; exact msTest_eq_zero_iff y xL
  have hcom1 : MsCommon s0 w1 kl kr s6 s7 xL := hcom.step hDregs (by decide) (MsTrialMemEq.of_eq hDmem)
  by_cases hit : f7 (merkleNodeOf y) = f7 xL
  · rw [if_pos hit]
    have hpc1 : w1.pc = base + BitVec.ofNat 64 (4 * 78) := by rw [hpcD, if_pos (htest.mpr hit)]
    obtain ⟨w2, hstF, hpcF, hF10, hF1e0, hF1e8, hFe0, hFe8, hF60, hF68, hFmem, hFregs⟩ :=
      msBlkF_spec hcode w1 hpc1 hcom1.r12 hcom1.r15
    have hret := Steps.of_ret hcode 93 msWord93 w2 hpcF
    have hall : Steps image w 21 24 (w2.setPC (w2.getReg .x1 &&& ~~~1#64)) :=
      Steps.of_eq ((hstD.trans hstF).trans hret) rfl rfl
    refine (SimRun.of_steps_val (some (a, b, y)) hall).conseq (by omega) ?_
    rintro t r cost ⟨rfl, rfl, rfl⟩ _
    have hregs2 : RegsPreserved matchSearchClob s0 w2 :=
      hcom1.regs.trans hFregs (fun _ h => h) (by decide)
    obtain ⟨hpcR, hregsR⟩ := ms_ret_core hregs2
    obtain ⟨e0, e1, _⟩ := merkleNodeOf_regs y
    refine ⟨⟨hpcR, hregsR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by show 21 ≤ 34 * m + 21; omega,
      by show 24 ≤ 427 * m + 24; omega⟩
    · rw [MachineState.getReg_setPC, hF10]
    · intro addr haddr
      have g1 := haddr (0x80060, 0x80070) (by simp [matchSearchMem])
      have g2 := haddr (0x800e0, 0x800f0) (by simp [matchSearchMem])
      have g3 := haddr (0x801e0, 0x801f0) (by simp [matchSearchMem])
      rw [MachineState.getMem_setPC, hFmem addr (ms_ne_of_out g3 _ (by decide)) (ms_ne_of_out g3 _ (by decide))
        (ms_ne_of_out g2 _ (by decide)) (ms_ne_of_out g2 _ (by decide)) (ms_ne_of_out g1 _ (by decide))
        (ms_ne_of_out g1 _ (by decide)), hDmem addr]
      exact hcom.mem addr (fun r hr => haddr r (by
        simp only [matchSearchMem, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))
    · rw [MachineState.getMem_setPC, hF1e0, hDregs .x6 (by decide), hx6]
    · rw [MachineState.getMem_setPC, hF1e8, hDregs .x7 (by decide), hx7]
    · rw [MachineState.getMem_setPC, hFe0, hDregs .x28 (by decide), hx28]
    · rw [MachineState.getMem_setPC, hFe8, hDregs .x29 (by decide), hx29]
    · rw [MachineState.getMem_setPC, hF60, hDmem, hh.1, e0]
    · rw [MachineState.getMem_setPC, hF68, hD30, hDmem, hh.2.1, hh.2.2, e1]
  · rw [if_neg hit]
    have hpc1 : w1.pc = base + BitVec.ofNat 64 (4 * 74) := by
      rw [hpcD, if_neg (fun h => hit (htest.mp h))]
    obtain ⟨w2, hstE, hpcE, hE13, hEmem, hEregs⟩ := msBlkE_spec hcode w1 hpc1
    have hcom2 : MsCommon s0 w2 kl kr s6 s7 xL := hcom1.step hEregs (by decide) (MsTrialMemEq.of_eq hEmem)
    have hult : BitVec.ult (w1.getReg .x13 + 1#64) (w1.getReg .x14) = true ↔ c + 1 < 28672 := by
      rw [hDregs .x13 (by decide), hx13, hcom1.r14]; exact ms_ult_iff c (by omega)
    have h13 : w2.getReg .x13 = BitVec.ofNat 64 (c + 1) := by
      rw [hE13, hDregs .x13 (by decide), hx13]; exact bv_ofNat_add c 1
    cases m with
    | zero =>
      rw [show matchLoop kl kr s6 s7 xL 0 (c + 1) = pure none from rfl]
      have hpc2 : w2.pc = base + BitVec.ofNat 64 (4 * 76) := by
        rw [hpcE, if_neg (fun h => by have := hult.mp h; omega)]
      obtain ⟨w3, hstX, hpcX, hX10, hXmem, hXregs⟩ := msBlkX_spec hcode w2 hpc2
      have hret := Steps.of_ret hcode 77 msWord77 w3 hpcX
      have hall : Steps image w 9 9 (w3.setPC (w3.getReg .x1 &&& ~~~1#64)) :=
        Steps.of_eq (((hstD.trans hstE).trans hstX).trans hret) rfl rfl
      refine (SimRun.of_steps_val none hall).conseq (by omega) ?_
      rintro t r cost ⟨rfl, rfl, rfl⟩ _
      have hregs3 : RegsPreserved matchSearchClob s0 w3 :=
        hcom2.regs.trans hXregs (fun _ h => h) (by decide)
      obtain ⟨hpcR, hregsR⟩ := ms_ret_core hregs3
      refine ⟨⟨hpcR, hregsR, ?_, ?_⟩, by show 9 ≤ 34 * 0 + 21; omega, by show 9 ≤ 427 * 0 + 24; omega⟩
      · rw [MachineState.getReg_setPC, hX10]
      · intro addr haddr
        rw [MachineState.getMem_setPC, hXmem addr]
        exact hcom2.mem addr haddr
    | succ m' =>
      have hpc2 : w2.pc = base + BitVec.ofNat 64 (4 * 42) := by
        rw [hpcE, if_pos (hult.mpr (by omega))]
      have hrec := ih (by omega) w2 ⟨hpc2, h13, hcom2⟩
      refine (SimRun.steps_then (hstD.trans hstE) hrec).conseq (by omega) ?_
      rintro t r cost ⟨c', ⟨hcore, hs, hcy⟩, _, rfl⟩ _
      refine ⟨hcore, ?_, ?_⟩ <;> simp only [ExecCost.add] <;> omega

set_option maxHeartbeats 1000000 in
/-- From word `57` (after the second HASH): block C, HASH `F3`, then `ms_tail`. -/
theorem ms_segC (hs7 : nodeHiBit s7 = 0) (m c : Nat) (hcm : c + (m + 1) = 28672) (a b : BitVec 256)
    (v : MachineState) (hpc : v.pc = base + BitVec.ofNat 64 (4 * 57))
    (hx13 : v.getReg .x13 = BitVec.ofNat 64 c) (hcom : MsCommon s0 v kl kr s6 s7 xL) (hh : MsHoutW v b)
    (hx6 : v.getReg .x6 = nodeLo0 (merkleNodeOf a)) (hx7 : v.getReg .x7 = nodeLo1 (merkleNodeOf a))
    (ih : 1 ≤ m → ∀ u', MsLoopInv base s0 kl kr s6 s7 xL (c + 1) u' →
      SimRun image u' (matchLoop kl kr s6 s7 xL m (c + 1)) (34 * m + 14)
        (fun t r cost => MsLoopCore s0 t r ∧ cost.steps ≤ 34 * m + 14 ∧ cost.cycles ≤ 427 * m + 17)) :
    SimRun image v (hQuery (wireH 3 0 1 7 s7 (merkleNodeOf b)) >>= fun y =>
        if f7 (merkleNodeOf y) = f7 xL then pure (some (a, b, y)) else matchLoop kl kr s6 s7 xL m (c + 1))
      (11 + 1 + (34 * m + 21))
      (fun t r cost => MsLoopCore s0 t r ∧ cost.steps ≤ 11 + 1 + (34 * m + 21) ∧
        cost.cycles ≤ 14 + 130 + (427 * m + 24)) := by
  obtain ⟨uC, hstC, hpcC, hC28, hC29, hC10, hCa0, hCa8, hCmem, hCregs⟩ :=
    msBlkC_spec hcode v hpc hcom.r12 hcom.r15 hcom.r17
  obtain ⟨e0, e1, _⟩ := merkleNodeOf_regs b
  have hcomC : MsCommon s0 uC kl kr s6 s7 xL :=
    hcom.step hCregs (by decide) (fun a _ _ _ h4 h5 _ => hCmem a h4 h5)
  have hfC : fetch image uC = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 68 _ msWord68 uC hpcC, decode_ecall]
  have h11C : uC.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by rw [hcomC.r11]
  have hvC : hashArgumentsValid uC = true :=
    hashArgumentsValid_of uC 0x1080#64 0x1200#64 1 hC10 h11C hcomC.r12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hqC : hashInput uC = wireH 3 0 1 7 s7 (merkleNodeOf b) := by
    apply ms_hashInput_wireH 3 0 1 7 s7 (merkleNodeOf b) hC10 hcomC.r11 (by decide) (by decide)
    · rw [ms_hiMaskOf_pair_zero hs7 (ms_nodeHiBit_merkleNodeOf b), hdr_F3]; exact hcomC.frame.h3
    · rw [show (0x1080#64 : Word) + 8#64 = 0x1088#64 by decide]; exact hcomC.frame.b3w1
    · rw [show (0x1080#64 : Word) + 16#64 = 0x1090#64 by decide]; exact hcomC.frame.b3w2
    · rw [show (0x1080#64 : Word) + 24#64 = 0x1098#64 by decide]; exact hcomC.frame.b3w3
    · rw [show (0x1080#64 : Word) + 32#64 = 0x10a0#64 by decide, hCa0, hh.1, e0]
    · rw [show (0x1080#64 : Word) + 40#64 = 0x10a8#64 by decide, hCa8, hh.2.1, hh.2.2, e1]
    · rw [show (0x1080#64 : Word) + 48#64 = 0x10b0#64 by decide]; exact hcomC.frame.b3w6
    · rw [show (0x1080#64 : Word) + 56#64 = 0x10b8#64 by decide]; exact hcomC.frame.b3w7
  have hk := fun y => ms_tail hcode s0 kl kr s6 s7 xL m c hcm a b y (writeHash uC y)
    (by rw [writeHash_pc, hpcC]; exact ms_pc_add4 base 68 69 rfl)
    (by rw [writeHash_getReg, hCregs .x13 (by decide), hx13])
    (hcomC.writeHash y) (ms_houtW_writeHash uC hcomC.r12 y)
    (by rw [writeHash_getReg, hCregs .x6 (by decide), hx6])
    (by rw [writeHash_getReg, hCregs .x7 (by decide), hx7])
    (by rw [writeHash_getReg, hC28, hh.1, e0])
    (by rw [writeHash_getReg, hC29, hh.2.1, hh.2.2, e1])
    ih
  exact SimRun.ms_hash_seq hstC hfC hcomC.r5 hvC hqC rfl hk

set_option maxHeartbeats 1000000 in
/-- From word `45` (after the first HASH): block B, HASH `F2`, then `ms_segC`. -/
theorem ms_segB (hs6 : nodeHiBit s6 = 0) (hs7 : nodeHiBit s7 = 0) (m c : Nat) (hcm : c + (m + 1) = 28672)
    (a : BitVec 256) (v : MachineState) (hpc : v.pc = base + BitVec.ofNat 64 (4 * 45))
    (hx13 : v.getReg .x13 = BitVec.ofNat 64 c) (hcom : MsCommon s0 v kl kr s6 s7 xL) (hh : MsHoutW v a)
    (ih : 1 ≤ m → ∀ u', MsLoopInv base s0 kl kr s6 s7 xL (c + 1) u' →
      SimRun image u' (matchLoop kl kr s6 s7 xL m (c + 1)) (34 * m + 14)
        (fun t r cost => MsLoopCore s0 t r ∧ cost.steps ≤ 34 * m + 14 ∧ cost.cycles ≤ 427 * m + 17)) :
    SimRun image v (hQuery (wireH 3 0 3 6 s6 (merkleNodeOf a)) >>= fun b =>
        hQuery (wireH 3 0 1 7 s7 (merkleNodeOf b)) >>= fun y =>
          if f7 (merkleNodeOf y) = f7 xL then pure (some (a, b, y)) else matchLoop kl kr s6 s7 xL m (c + 1))
      (11 + 1 + (11 + 1 + (34 * m + 21)))
      (fun t r cost => MsLoopCore s0 t r ∧ cost.steps ≤ 11 + 1 + (11 + 1 + (34 * m + 21)) ∧
        cost.cycles ≤ 14 + 130 + (14 + 130 + (427 * m + 24))) := by
  obtain ⟨uB, hstB, hpcB, hB6, hB7, hB10, hBa0, hBa8, hBmem, hBregs⟩ :=
    msBlkB_spec hcode v hpc hcom.r12 hcom.r15 hcom.r17
  obtain ⟨e0, e1, _⟩ := merkleNodeOf_regs a
  have hcomB : MsCommon s0 uB kl kr s6 s7 xL :=
    hcom.step hBregs (by decide) (fun a _ h2 h3 _ _ _ => hBmem a h2 h3)
  have hfB : fetch image uB = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 56 _ msWord56 uB hpcB, decode_ecall]
  have h11B : uB.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by rw [hcomB.r11]
  have hvB : hashArgumentsValid uB = true :=
    hashArgumentsValid_of uB 0x1040#64 0x1200#64 1 hB10 h11B hcomB.r12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hqB : hashInput uB = wireH 3 0 3 6 s6 (merkleNodeOf a) := by
    apply ms_hashInput_wireH 3 0 3 6 s6 (merkleNodeOf a) hB10 hcomB.r11 (by decide) (by decide)
    · rw [ms_hiMaskOf_pair_zero hs6 (ms_nodeHiBit_merkleNodeOf a), hdr_F2]; exact hcomB.frame.h2
    · rw [show (0x1040#64 : Word) + 8#64 = 0x1048#64 by decide]; exact hcomB.frame.b2w1
    · rw [show (0x1040#64 : Word) + 16#64 = 0x1050#64 by decide]; exact hcomB.frame.b2w2
    · rw [show (0x1040#64 : Word) + 24#64 = 0x1058#64 by decide]; exact hcomB.frame.b2w3
    · rw [show (0x1040#64 : Word) + 32#64 = 0x1060#64 by decide, hBa0, hh.1, e0]
    · rw [show (0x1040#64 : Word) + 40#64 = 0x1068#64 by decide, hBa8, hh.2.1, hh.2.2, e1]
    · rw [show (0x1040#64 : Word) + 48#64 = 0x1070#64 by decide]; exact hcomB.frame.b2w6
    · rw [show (0x1040#64 : Word) + 56#64 = 0x1078#64 by decide]; exact hcomB.frame.b2w7
  have hk := fun b => ms_segC hcode s0 kl kr s6 s7 xL hs7 m c hcm a b (writeHash uB b)
    (by rw [writeHash_pc, hpcB]; exact ms_pc_add4 base 56 57 rfl)
    (by rw [writeHash_getReg, hBregs .x13 (by decide), hx13])
    (hcomB.writeHash b) (ms_houtW_writeHash uB hcomB.r12 b)
    (by rw [writeHash_getReg, hB6, hh.1, e0])
    (by rw [writeHash_getReg, hB7, hh.2.1, hh.2.2, e1])
    ih
  exact SimRun.ms_hash_seq hstB hfB hcomB.r5 hvB hqB rfl hk

set_option maxHeartbeats 1000000 in
/-- One trial from the loop head: block A, HASH `F1`, then `ms_segB`. -/
theorem ms_iter (hkl : nodeHiBit kl = 0) (hkr : nodeHiBit kr = 0) (hs6 : nodeHiBit s6 = 0)
    (hs7 : nodeHiBit s7 = 0) (m c : Nat) (hcm : c + (m + 1) = 28672) (u : MachineState)
    (hinv : MsLoopInv base s0 kl kr s6 s7 xL c u)
    (ih : 1 ≤ m → ∀ u', MsLoopInv base s0 kl kr s6 s7 xL (c + 1) u' →
      SimRun image u' (matchLoop kl kr s6 s7 xL m (c + 1)) (34 * m + 14)
        (fun t r cost => MsLoopCore s0 t r ∧ cost.steps ≤ 34 * m + 14 ∧ cost.cycles ≤ 427 * m + 17)) :
    SimRun image u (matchLoop kl kr s6 s7 xL (m + 1) c) (34 * (m + 1) + 14)
      (fun t r cost => MsLoopCore s0 t r ∧ cost.steps ≤ 34 * (m + 1) + 14 ∧
        cost.cycles ≤ 427 * (m + 1) + 17) := by
  obtain ⟨hpc, hx13, hcom⟩ := hinv
  obtain ⟨uA, hstA, hpcA, hA10, hA8, hAmem, hAregs⟩ := msBlkA_spec hcode u hpc hcom.r17
  have hcomA : MsCommon s0 uA kl kr s6 s7 xL :=
    hcom.step hAregs (by decide) (fun a h1 _ _ _ _ _ => hAmem a h1)
  have hfA : fetch image uA = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 44 _ msWord44 uA hpcA, decode_ecall]
  have h11A : uA.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by rw [hcomA.r11]
  have hvA : hashArgumentsValid uA = true :=
    hashArgumentsValid_of uA 0x1000#64 0x1200#64 1 hA10 h11A hcomA.r12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hqA : hashInput uA = wireH 3 c 7 5 kl kr := by
    apply ms_hashInput_wireH 3 c 7 5 kl kr hA10 hcomA.r11 (by decide) (by decide)
    · rw [ms_hiMaskOf_pair_zero hkl hkr, hdr_F1]; exact hcomA.frame.h1
    · rw [show (0x1000#64 : Word) + 8#64 = 0x1008#64 by decide, hA8, hx13]
    · rw [show (0x1000#64 : Word) + 16#64 = 0x1010#64 by decide]; exact hcomA.frame.b1w2
    · rw [show (0x1000#64 : Word) + 24#64 = 0x1018#64 by decide]; exact hcomA.frame.b1w3
    · rw [show (0x1000#64 : Word) + 32#64 = 0x1020#64 by decide]; exact hcomA.frame.b1w4
    · rw [show (0x1000#64 : Word) + 40#64 = 0x1028#64 by decide]; exact hcomA.frame.b1w5
    · rw [show (0x1000#64 : Word) + 48#64 = 0x1030#64 by decide]; exact hcomA.frame.b1w6
    · rw [show (0x1000#64 : Word) + 56#64 = 0x1038#64 by decide]; exact hcomA.frame.b1w7
  have hk := fun a => ms_segB hcode s0 kl kr s6 s7 xL hs6 hs7 m c hcm a (writeHash uA a)
    (by rw [writeHash_pc, hpcA]; exact ms_pc_add4 base 44 45 rfl)
    (by rw [writeHash_getReg, hAregs .x13 (by decide), hx13])
    (hcomA.writeHash a) (ms_houtW_writeHash uA hcomA.r12 a) ih
  rw [matchLoop_succ]
  refine (SimRun.ms_hash_seq hstA hfA hcomA.r5 hvA hqA rfl hk).conseq (by omega) ?_
  rintro t r cost ⟨hQ, hs, hcy⟩ _
  exact ⟨hQ, by omega, by omega⟩

/-- The loop: induction on the remaining fuel. -/
theorem ms_loop (hkl : nodeHiBit kl = 0) (hkr : nodeHiBit kr = 0) (hs6 : nodeHiBit s6 = 0)
    (hs7 : nodeHiBit s7 = 0) :
    ∀ n c u, 1 ≤ n → c + n = 28672 → MsLoopInv base s0 kl kr s6 s7 xL c u →
      SimRun image u (matchLoop kl kr s6 s7 xL n c) (34 * n + 14)
        (fun t r cost => MsLoopCore s0 t r ∧ cost.steps ≤ 34 * n + 14 ∧ cost.cycles ≤ 427 * n + 17) := by
  intro n
  induction n with
  | zero => intro c u h; omega
  | succ m ih =>
    intro c u _ hcn hinv
    exact ms_iter hcode s0 kl kr s6 s7 xL hkl hkr hs6 hs7 m c hcn u hinv
      (fun hm u' hinv' => ih (c + 1) u' hm (by omega) hinv')

end Loop

/-! ### The whole routine -/

theorem memEqOutside_ms_of_two {s t : MachineState}
    (h : MemEqOutside [(0x1000, 0x10c0), (0x1200, 0x1220)] s t) : MemEqOutside matchSearchMem s t :=
  fun a ha => h a (fun r hr => ha r (by
    simp only [matchSearchMem, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))

set_option maxHeartbeats 4000000 in
theorem matchSearch_spec : MatchSearchSpec := by
  intro image base hcode tr s hpc hc
  rcases tr with v | ⟨v, L, R⟩
  · exact hc.elim
  rcases R with yv | ⟨yv, R0, R1⟩
  · exact hc.2.2.elim
  rcases R1 with bv | ⟨bv, R10, R11⟩
  · exact hc.2.2.2.2.elim
  rcases R11 with av | ⟨av, K0, K1⟩
  · exact hc.2.2.2.2.2.2.elim
  have hc0 := hc
  obtain ⟨_, hL, hR⟩ := hc0
  obtain ⟨_, hR0, hR1⟩ := hR
  obtain ⟨_, hR10, hR11⟩ := hR1
  obtain ⟨_, hK0, hK1⟩ := hR11
  -- the cache dwords the setup reads
  obtain ⟨gkl0, gkl1⟩ := ms_slot_read 0x803c0#64 0x803c8#64 (by decide) (by decide) hK0.root_slot
  obtain ⟨gkr0, gkr1⟩ := ms_slot_read 0x803e0#64 0x803e8#64 (by decide) (by decide) hK1.root_slot
  obtain ⟨gs60, gs61⟩ := ms_slot_read 0x801c0#64 0x801c8#64 (by decide) (by decide) hR10.root_slot
  obtain ⟨gs70, gs71⟩ := ms_slot_read 0x800c0#64 0x800c8#64 (by decide) (by decide) hR0.root_slot
  obtain ⟨_, gxL1⟩ := ms_slot_read 0x80040#64 0x80048#64 (by decide) (by decide) hL.root_slot
  -- setup block
  obtain ⟨u0, hst0, hpc0, h5, h11, h12, h13, h14, h15, h16, h17,
    m1000, m1010, m1018, m1020, m1028, m1030, m1038, m1040, m1048, m1050, m1058, m1070, m1078,
    m1080, m1088, m1090, m1098, m10b0, m10b8, hregs0, hmem0⟩ := msSetup_spec hcode s hpc
  set kl := merkleNodeOf K0.root
  set kr := merkleNodeOf K1.root
  set s6 := merkleNodeOf R10.root
  set s7 := merkleNodeOf R0.root
  set xL := merkleNodeOf L.root
  have hinv : MsLoopInv base s kl kr s6 s7 xL 0 u0 := by
    refine ⟨hpc0, h13, h5, h11, h12, h14, h15, by rw [h16, gxL1], h17, ?_, hregs0, ?_⟩
    · exact ⟨m1000, m1010.trans gkl0, m1018.trans gkl1, m1020.trans gkr0, m1028.trans gkr1, m1030, m1038,
        m1040, m1048, m1050.trans gs60, m1058.trans gs61, m1070, m1078,
        m1080, m1088, m1090.trans gs70, m1098.trans gs71, m10b0, m10b8⟩
    · exact fun a ha => hmem0 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp))
  have hloop := ms_loop hcode s kl kr s6 s7 xL (ms_nodeHiBit_merkleNodeOf _) (ms_nodeHiBit_merkleNodeOf _)
    (ms_nodeHiBit_merkleNodeOf _) (ms_nodeHiBit_merkleNodeOf _) 28672 0 u0 (by decide) rfl hinv
  have h1 := SimRun.steps_then hst0 hloop
  set T : MerkleTree := .node v L (.node yv R0 (.node bv R10 (.node av K0 K1))) with hT
  have hms : matchSearch T = matchLoop kl kr s6 s7 xL SEARCH_CAP 0 >>= fun r =>
      match r with
      | none => pure none
      | some (a, b, y) => pure (some (setSpine a b y T)) := rfl
  rw [hms]
  refine (SimRun.bind (m₂ := 0)
    (P₂ := fun _ _ _ t' r' c₂ =>
      (t'.pc = s.getReg .x1 &&& ~~~1#64 ∧ t'.getReg .x2 = s.getReg .x2 ∧
        RegsPreserved matchSearchClob s t' ∧ MemEqOutside matchSearchMem s t' ∧
        (match r' with
          | none => t'.getReg .x10 = 1#64 ∧ L3CacheAt t' T
          | some tr' => t'.getReg .x10 = 0#64 ∧ L3CacheAt t' tr')) ∧ c₂ = ⟨0, 0, 0, 0⟩)
    h1 (fun t r c₁ hP _ => ?_)).conseq (by unfold MS_MAX_STEPS; omega) ?_
  · obtain ⟨c', ⟨⟨hpcT, hregsT, hres⟩, _, _⟩, _, _⟩ := hP
    have hx2 : t.getReg .x2 = s.getReg .x2 := hregsT .x2 (by decide)
    rcases r with _ | ⟨a, b, y⟩
    · obtain ⟨hx10, hmemT⟩ := hres
      refine (SimRun.of_steps_val none (Steps.refl t)).conseq le_rfl ?_
      rintro t' r' c₂ ⟨rfl, rfl, rfl⟩ _
      refine ⟨⟨hpcT, hx2, hregsT, memEqOutside_ms_of_two hmemT, hx10, ?_⟩, rfl⟩
      exact L3CacheAt.of_memEqOutside hc hmemT (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (left; decide))
    · obtain ⟨hx10, hmemT, ha0, ha1, hb0, hb1, hy0, hy1⟩ := hres
      refine (SimRun.of_steps_val (some (setSpine a b y T)) (Steps.refl t)).conseq le_rfl ?_
      rintro t' r' c₂ ⟨rfl, rfl, rfl⟩ _
      refine ⟨⟨hpcT, hx2, hregsT, hmemT, hx10, ?_⟩, rfl⟩
      exact ms_l3CacheAt_setSpine hc hmemT a b y ha0 ha1 hb0 hb1 hy0 hy1
  · rintro t' r' cost ⟨t, r, c₁, c₂, ⟨c', ⟨_, hs, hcy⟩, _, rfl⟩, _, ⟨hfin, rfl⟩, _, rfl⟩ _
    obtain ⟨f1, f2, f3, f4, f5⟩ := hfin
    refine ⟨f1, f2, f3, f4, f5, ?_, ?_⟩
    · simp only [ExecCost.add, MS_MAX_STEPS]; omega
    · simp only [ExecCost.add, MS_MAX_CYCLES]; omega

end ShrincsGolfCandidate.Tail7.Machine
