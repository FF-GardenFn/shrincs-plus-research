import ShrincsGolfCandidate.F5_2871.Machine.GcSignDefs

/-!
# gc-F5 sign: pre-walk top-table build `gc_tb` (`GcTbProof.lean`)

`SG_CODE_gc_tb` (`0x2704#64`, 50 insns) builds the layer-3 tree (tree address `0`) into the heap-ordered
table at `TBL_BASE`: 256 leaves via `wots_leaf_sign(3, j, 0, tap = false)` (heap `256 + j`), then levels
`k = 1..7` via `hash_merge_m` + `hout_nodem` (heap `2^(8-k) + j`). The root is not built.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.GcTbProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.BgsBuildOwnerProof
open ShrincsGolfCandidate.F5_2871.Machine.WotsLeafSignProof
open ShrincsGolfCandidate.F5_2871.Machine.GcSignDefs

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! ### Section 1: Ideal -/

/-- Point update of the (height, index) table. -/
def tbUpd (tbl : Nat → Nat → NodeM) (k j : Nat) (n : NodeM) : Nat → Nat → NodeM :=
  fun k' j' => if k' = k ∧ j' = j then n else tbl k' j'

/-- Leaves `j .. j + rem - 1` of layer 3 (tree address 0), in machine order. -/
def gcTbLeafLoop (skSeed : Node) : Nat → Nat → (Nat → Nat → NodeM) → OracleComp HashSpec (Nat → Nat → NodeM)
  | 0, _, tbl => pure tbl
  | rem + 1, j, tbl =>
    wotsLeafSignIdeal skSeed ⟨3, by decide⟩ j 0#64 false (fun _ => 0) >>= fun res =>
    gcTbLeafLoop skSeed rem (j + 1) (tbUpd tbl 0 j res.1)

/-- Nodes `(k' + 1, j .. j + rem - 1)` from the children at height `k'`. -/
def gcTbNodeLoop (k' : Nat) : Nat → Nat → (Nat → Nat → NodeM) → OracleComp HashSpec (Nat → Nat → NodeM)
  | 0, _, tbl => pure tbl
  | rem + 1, j, tbl =>
    qQuery (reqXmssNode 3 (k' + 1) j 0#64 (tbl k' (2 * j)) (tbl k' (2 * j + 1))) >>= fun ans =>
    gcTbNodeLoop k' rem (j + 1) (tbUpd tbl (k' + 1) j (loNodeM ans))

/-- Heights `k' + 1 .. k' + rem` (each with `2 ^ (7 - k')` nodes). -/
def gcTbLvlLoop : Nat → Nat → (Nat → Nat → NodeM) → OracleComp HashSpec (Nat → Nat → NodeM)
  | 0, _, tbl => pure tbl
  | rem + 1, k', tbl =>
    gcTbNodeLoop k' (2 ^ (7 - k')) 0 tbl >>= fun tbl' =>
    gcTbLvlLoop rem (k' + 1) tbl'

def gcTbIdeal (skSeed : Node) : OracleComp HashSpec (Nat → Nat → NodeM) :=
  gcTbLeafLoop skSeed 256 0 (fun _ _ => zeroNodeM) >>= fun tbl => gcTbLvlLoop 7 0 tbl

abbrev TB_BLOCKS : Nat := 256 * wotsLeafBlocks ⟨3, by decide⟩ + 254
abbrev TB_CALLS : Nat := 256 * wotsLeafCalls ⟨3, by decide⟩ + 254
abbrev TB_MAX_STEPS : Nat := 10240000
abbrev TB_MAX_CYCLES : Nat := 59700000

def gcTbClob : List Reg := [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
  .x18, .x19, .x20, .x21, .x22, .x28, .x29, .x30, .x31]
def gcTbMemRanges : List (Nat × Nat) :=
  [(TBL_LO, TBL_HI), (0x1000, 0x1060), (0x1600, 0x1780), (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)]

/-! ### Section 2: Ideal semantics -/

theorem tb_eval_leafLoop (h : Hash) (skSeed : Node) :
    ∀ (rem j : Nat) (tbl : Nat → Nat → NodeM) (k' j' : Nat),
      evalWithAnswerFn h (gcTbLeafLoop skSeed rem j tbl) k' j' =
        if k' = 0 ∧ j ≤ j' ∧ j' < j + rem then wotsLeafF h skSeed ⟨3, by decide⟩ 0#64 j' else tbl k' j' := by
  intro rem; induction rem with
  | zero =>
    intro j tbl k' j'
    simp only [gcTbLeafLoop, evalWithAnswerFn_pure]
    rw [if_neg (by omega)]
  | succ r ih =>
    intro j tbl k' j'
    simp only [gcTbLeafLoop, evalWithAnswerFn_bind]
    rw [ih]
    have hres := evalWithAnswerFn_wotsLeafSignIdeal h skSeed ⟨3, by decide⟩ j 0#64 false (fun _ => 0)
      (fun h => by cases h)
    simp only at hres
    unfold tbUpd; rw [hres.1]
    by_cases hk : k' = 0
    · by_cases hjj : j' = j
      · rw [if_neg (by omega), if_pos ⟨hk, hjj⟩, if_pos ⟨hk, by omega, by omega⟩, hjj]
      · by_cases hlo : j + 1 ≤ j' ∧ j' < j + 1 + r
        · rw [if_pos ⟨hk, hlo⟩, if_pos ⟨hk, by omega, by omega⟩]
        · rw [if_neg (fun h => hlo h.2), if_neg (fun h => hjj h.2), if_neg (by omega)]
    · rw [if_neg (fun h => hk h.1), if_neg (fun h => hk h.1), if_neg (fun h => hk h.1)]

theorem tb_eval_nodeLoop (h : Hash) (skSeed : Node) (k' : Nat) :
    ∀ (rem j : Nat) (tbl : Nat → Nat → NodeM),
      (∀ j'', j'' < 2 * (j + rem) → tbl k' j'' = xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 k' j'') →
      ∀ (k j' : Nat), evalWithAnswerFn h (gcTbNodeLoop k' rem j tbl) k j' =
        if k = k' + 1 ∧ j ≤ j' ∧ j' < j + rem then xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 (k' + 1) j'
        else tbl k j' := by
  intro rem; induction rem with
  | zero =>
    intro j tbl _ k j'
    simp only [gcTbNodeLoop, evalWithAnswerFn_pure]
    rw [if_neg (by omega)]
  | succ r ih =>
    intro j tbl htbl k j'
    simp only [gcTbNodeLoop, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    have hl : tbl k' (2 * j) = xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 k' (2 * j) := htbl _ (by omega)
    have hr : tbl k' (2 * j + 1) = xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 k' (2 * j + 1) := htbl _ (by omega)
    rw [ih (j + 1) _ (fun j'' hj'' => by
      unfold tbUpd; rw [if_neg (by omega)]; exact htbl j'' (by omega))]
    have hnode : loNodeM (h (reqXmssNode 3 (k' + 1) j 0#64 (tbl k' (2 * j)) (tbl k' (2 * j + 1)))) =
        xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 (k' + 1) j := by
      rw [hl, hr]; rfl
    unfold tbUpd; rw [hnode]
    by_cases hk : k = k' + 1
    · by_cases hjj : j' = j
      · rw [if_neg (by omega), if_pos ⟨hk, hjj⟩, if_pos ⟨hk, by omega, by omega⟩, hjj]
      · by_cases hlo : j + 1 ≤ j' ∧ j' < j + 1 + r
        · rw [if_pos ⟨hk, hlo⟩, if_pos ⟨hk, by omega, by omega⟩]
        · rw [if_neg (fun h => hlo h.2), if_neg (fun h => hjj h.2), if_neg (by omega)]
    · rw [if_neg (fun h => hk h.1), if_neg (fun h => hk h.1), if_neg (fun h => hk h.1)]

theorem tb_pow_succ (k' : Nat) (hk : k' ≤ 6) : 2 ^ (8 - k') = 2 * 2 ^ (7 - k') := by
  rw [show 8 - k' = (7 - k') + 1 by omega, Nat.pow_succ, Nat.mul_comm]

theorem tb_eval_lvlLoop (h : Hash) (skSeed : Node) :
    ∀ (rem k' : Nat) (tbl : Nat → Nat → NodeM), k' + rem = 7 →
      (∀ k j, k ≤ k' → j < 2 ^ (8 - k) → tbl k j = xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 k j) →
      ∀ k j, k ≤ 7 → j < 2 ^ (8 - k) →
        evalWithAnswerFn h (gcTbLvlLoop rem k' tbl) k j = xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 k j := by
  intro rem; induction rem with
  | zero =>
    intro k' tbl hk' htbl k j hk hj
    simp only [gcTbLvlLoop, evalWithAnswerFn_pure]
    exact htbl k j (by omega) hj
  | succ r ih =>
    intro k' tbl hk' htbl k j hk hj
    simp only [gcTbLvlLoop, evalWithAnswerFn_bind]
    refine ih (k' + 1) _ (by omega) (fun k j hk1 hj1 => ?_) k j hk hj
    have hp := tb_pow_succ k' (by omega)
    rw [tb_eval_nodeLoop h skSeed k' (2 ^ (7 - k')) 0 tbl (fun j'' hj'' => htbl k' j'' le_rfl (by omega))]
    by_cases hkk : k = k' + 1
    · subst hkk
      rw [if_pos ⟨rfl, Nat.zero_le _, by
        have : 8 - (k' + 1) = 7 - k' := by omega
        rw [this] at hj1; omega⟩]
    · rw [if_neg (fun h => hkk h.1)]; exact htbl k j (by omega) hj1

theorem evalWithAnswerFn_gcTbIdeal (h : Hash) (skSeed : Node) :
    TblVals h skSeed (evalWithAnswerFn h (gcTbIdeal skSeed)) := by
  intro k j hk hj
  unfold gcTbIdeal; rw [evalWithAnswerFn_bind]
  refine tb_eval_lvlLoop h skSeed 7 0 _ rfl (fun k0 j0 hk0 hj0 => ?_) k j hk hj
  have hk00 : k0 = 0 := by omega
  subst hk00
  have hj0' : j0 < 256 := by simpa using hj0
  rw [tb_eval_leafLoop, if_pos ⟨rfl, Nat.zero_le _, by omega⟩]
  simp only [xmssNodeMF]

theorem tb_leafLoop_bounded (skSeed : Node) :
    ∀ rem j tbl, AllQueriesBounded (gcTbLeafLoop skSeed rem j tbl) := by
  intro rem; induction rem with
  | zero => intro _ _; exact trivial
  | succ r ih =>
    intro j tbl; simp only [gcTbLeafLoop]
    exact allQueriesBounded_bind (wotsLeafSignIdeal_bounded ..) fun _ => ih _ _

theorem tb_nodeLoop_bounded (k' : Nat) :
    ∀ rem j tbl, AllQueriesBounded (gcTbNodeLoop k' rem j tbl) := by
  intro rem; induction rem with
  | zero => intro _ _; exact trivial
  | succ r ih =>
    intro j tbl; simp only [gcTbNodeLoop]
    exact allQueriesBounded_bind ⟨by simp [reqXmssNode, qBlock1, Query.blocks], fun _ => trivial⟩ fun _ => ih _ _

theorem tb_lvlLoop_bounded : ∀ rem k' tbl, AllQueriesBounded (gcTbLvlLoop rem k' tbl) := by
  intro rem; induction rem with
  | zero => intro _ _; exact trivial
  | succ r ih =>
    intro k' tbl; simp only [gcTbLvlLoop]
    exact allQueriesBounded_bind (tb_nodeLoop_bounded ..) fun _ => ih _ _

theorem gcTbIdeal_bounded (skSeed : Node) : AllQueriesBounded (gcTbIdeal skSeed) :=
  allQueriesBounded_bind (tb_leafLoop_bounded ..) fun _ => tb_lvlLoop_bounded ..

/-! ### Section 3: Symbolic blocks of `SG_CODE_gc_tb` (`0x2704#64`, 50 insns) -/

theorem tbSub (k n : Nat) (blk : List (BitVec 32))
    (h : blk = (SG_CODE_gc_tb.drop k).take n) (hle : k + n ≤ 50) :
    CodeAt signImage (SG_PC_gc_tb + BitVec.ofNat 64 (4 * k)) blk := by
  rw [h]; exact CodeAt.sub codeAt_SG_gc_tb k n hle

def tbBlkInit : List (BitVec 32) := SG_CODE_gc_tb.take 4
def tbBlkLfPre : List (BitVec 32) := (SG_CODE_gc_tb.drop 4).take 4
def tbBlkLfPost : List (BitVec 32) := (SG_CODE_gc_tb.drop 9).take 8
def tbBlkLvInit : List (BitVec 32) := (SG_CODE_gc_tb.drop 17).take 2
def tbBlkLvHdr : List (BitVec 32) := (SG_CODE_gc_tb.drop 19).take 1
def tbBlkNdPre : List (BitVec 32) := (SG_CODE_gc_tb.drop 20).take 14
def tbBlkNdPost : List (BitVec 32) := (SG_CODE_gc_tb.drop 36).take 7
def tbBlkLvTail : List (BitVec 32) := (SG_CODE_gc_tb.drop 43).take 4
def tbBlkFin : List (BitVec 32) := (SG_CODE_gc_tb.drop 47).take 3

shrincs_block tbSymInit := symRun {} tbBlkInit 0x1000#64 6
shrincs_block tbSymLfPre := symRun {} tbBlkLfPre 0x1000#64 6
shrincs_block tbSymLfPost := symRun {} tbBlkLfPost 0x1000#64 10
shrincs_block tbSymLvInit := symRun {} tbBlkLvInit 0x1000#64 4
shrincs_block tbSymLvHdr := symRun {} tbBlkLvHdr 0x1000#64 3
shrincs_block tbSymNdPre := symRun {} tbBlkNdPre 0x1000#64 16
shrincs_block tbSymNdPost := symRun {} tbBlkNdPost 0x1000#64 9
shrincs_block tbSymLvTail := symRun {} tbBlkLvTail 0x1000#64 6
shrincs_block tbSymFin := symRun {} tbBlkFin 0x1000#64 5

theorem tbIndepInit : allPcIndep tbBlkInit = true := rfl
theorem tbIndepLfPre : allPcIndep tbBlkLfPre = true := rfl
theorem tbIndepLfPost : allPcIndep tbBlkLfPost = true := rfl
theorem tbIndepLvInit : allPcIndep tbBlkLvInit = true := rfl
theorem tbIndepLvHdr : allPcIndep tbBlkLvHdr = true := rfl
theorem tbIndepNdPre : allPcIndep tbBlkNdPre = true := rfl
theorem tbIndepNdPost : allPcIndep tbBlkNdPost = true := rfl
theorem tbIndepLvTail : allPcIndep tbBlkLvTail = true := rfl
theorem tbIndepFin : allPcIndep tbBlkFin = true := rfl

/-! ### Section 4: Helpers (costs, frames, table invariant, addresses) -/

theorem tb_bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

theorem tb_wls : wotsLeafSteps ⟨3, by decide⟩ = 39910 := by decide
theorem tb_wlc : wotsLeafCycles ⟨3, by decide⟩ = 232960 := by decide
theorem tb_wlb : wotsLeafBlocks ⟨3, by decide⟩ = 1386 := by decide
theorem tb_wlk : wotsLeafCalls ⟨3, by decide⟩ = 1381 := by decide

def tbClob : List Reg := .x2 :: gcTbClob

def tbNodes : Nat → Nat
  | 0 => 0
  | r + 1 => 2 ^ (r + 1) + tbNodes r

theorem tbNodes_seven : tbNodes 7 = 254 := by decide

theorem tb_ranges_sk : ∀ rng ∈ gcTbMemRanges, 16 ≤ rng.1 := by decide
theorem tb_ranges_ro : ∀ rng ∈ gcTbMemRanges, rng.2 ≤ RODATA_LO := by decide
theorem tb_wl_sub : ∀ rng ∈ wotsLeafSignMemRanges ⟨3, by decide⟩ false, rng ∈ gcTbMemRanges := by decide
theorem tb_wl_tbl : ∀ rng ∈ wotsLeafSignMemRanges ⟨3, by decide⟩ false, rng.2 ≤ TBL_LO ∨ TBL_HI ≤ rng.1 := by decide
theorem tb_hb_sub : ∀ rng ∈ hashBufRange, rng ∈ gcTbMemRanges := by decide
theorem tb_hb_tbl : ∀ rng ∈ hashBufRange, rng.2 ≤ TBL_LO ∨ TBL_HI ≤ rng.1 := by decide

/-- Table entries written so far: all of heights `< K`, and `(K, j)` for `j < J`. -/
def TblPre (s : MachineState) (tbl : Nat → Nat → NodeM) (K J : Nat) : Prop :=
  ∀ k j, k ≤ 7 → j < 2 ^ (8 - k) → (k < K ∨ (k = K ∧ j < J)) → TblNode s (tblIdx k j) (tbl k j)

theorem tb_idx_inj {k j k' j' : Nat} (h : tblIdx k j = tblIdx k' j') (hk : k ≤ 7) (hk' : k' ≤ 7)
    (hj : j < 2 ^ (8 - k)) (hj' : j' < 2 ^ (8 - k')) : k = k' ∧ j = j' := by
  unfold tblIdx at h
  interval_cases k <;> interval_cases k' <;> simp only [Nat.reducePow, Nat.reduceSub] at hj hj' h <;> omega

theorem TblPre.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {tbl : Nat → Nat → NodeM} {K J : Nat} (h : TblPre s tbl K J) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ TBL_LO ∨ TBL_HI ≤ rng.1) : TblPre t tbl K J :=
  fun k j hk hj hlt =>
    have hb := tblIdx_bounds k j hk hj
    (h k j hk hj hlt).of_memEqOutside hm hb.1 hb.2 hr

theorem TblPre.of_getMem_eq {s t : MachineState} {tbl : Nat → Nat → NodeM} {K J : Nat}
    (h : TblPre s tbl K J) (hm : ∀ a, t.getMem a = s.getMem a) : TblPre t tbl K J :=
  fun k j hk hj hlt =>
    ⟨(hm _).trans (h k j hk hj hlt).1, (hm _).trans (h k j hk hj hlt).2.1, (hm _).trans (h k j hk hj hlt).2.2⟩

theorem TblPre.next {s : MachineState} {tbl : Nat → Nat → NodeM} {K : Nat}
    (h : TblPre s tbl K (2 ^ (8 - K))) : TblPre s tbl (K + 1) 0 := fun k j hk hj hlt => by
  refine h k j hk hj ?_
  rcases hlt with h1 | ⟨_, h2⟩
  · by_cases hkK : k = K
    · subst hkK; exact Or.inr ⟨rfl, hj⟩
    · exact Or.inl (by omega)
  · omega

theorem TblPre.write {s s' : MachineState} {tbl : Nat → Nat → NodeM} {K J : Nat} {n : NodeM}
    (hK : K ≤ 7) (hJ : J < 2 ^ (8 - K)) (hpre : TblPre s tbl K J)
    (hm : ∀ a : Word, (a.toNat < 0x20000 + 32 * tblIdx K J ∨ 0x20000 + 32 * tblIdx K J + 24 ≤ a.toNat) →
      s'.getMem a = s.getMem a)
    (hn : TblNode s' (tblIdx K J) n) :
    TblPre s' (tbUpd tbl K J n) K (J + 1) := by
  intro k j hk hj hlt
  unfold tbUpd
  by_cases heq : k = K ∧ j = J
  · rw [if_pos heq]; obtain ⟨rfl, rfl⟩ := heq; exact hn
  · rw [if_neg heq]
    have hlt' : k < K ∨ (k = K ∧ j < J) := by
      rcases hlt with h | ⟨h1, h2⟩
      · exact Or.inl h
      · right; refine ⟨h1, ?_⟩
        by_contra hc; exact heq ⟨h1, by omega⟩
    have hold := hpre k j hk hj hlt'
    have hne : tblIdx k j ≠ tblIdx K J := fun h => heq (tb_idx_inj h hk hK hj hJ)
    have hb1 := tblIdx_bounds k j hk hj
    have hout : ∀ off, off < 32 →
        ((TBL_BASE + BitVec.ofNat 64 (32 * tblIdx k j + off)).toNat < 0x20000 + 32 * tblIdx K J ∨
          0x20000 + 32 * tblIdx K J + 24 ≤ (TBL_BASE + BitVec.ofNat 64 (32 * tblIdx k j + off)).toNat) := by
      intro off hoff; rw [tblAddr_toNat _ off hb1.2 hoff]; omega
    refine ⟨?_, ?_, ?_⟩
    · have := hm _ (hout 0 (by norm_num)); rw [Nat.add_zero] at this; rw [this]; exact hold.1
    · rw [hm _ (hout 8 (by norm_num))]; exact hold.2.1
    · rw [hm _ (hout 16 (by norm_num))]; exact hold.2.2

theorem tb_base_eq (x : Word) (i : Nat) (hi : i < 512) (hx : x.toNat = 0x20000 + 32 * i) :
    x = TBL_BASE + BitVec.ofNat 64 (32 * i) := by
  apply BitVec.eq_of_toNat_eq
  have := tblAddr_toNat i 0 hi (by norm_num)
  simp only [Nat.add_zero] at this
  rw [hx, this]

theorem tb_addr_toNat (i off : Nat) (hi : i < 512) (hoff : off < 64) :
    (TBL_BASE + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 off).toNat = 0x20000 + 32 * i + off := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, TBL_BASE, Nat.reducePow]; omega

theorem tb_addr0_toNat (i : Nat) (hi : i < 512) :
    (TBL_BASE + BitVec.ofNat 64 (32 * i)).toNat = 0x20000 + 32 * i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, TBL_BASE, Nat.reducePow]; omega

theorem tb_valid (i off : Nat) (hi : i < 512) (hoff : off < 64) (h8 : off % 8 = 0) :
    accessValid (TBL_BASE + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 off) 8 = true := by
  have h := tb_addr_toNat i off hi hoff
  apply accessValid_of_nat
  · rw [h]; simp only [MEMORY_BYTES, Nat.reducePow]; omega
  · rw [h]; omega

theorem tb_valid0 (i : Nat) (hi : i < 512) :
    accessValid (TBL_BASE + BitVec.ofNat 64 (32 * i)) 8 = true := by
  have h := tb_addr0_toNat i hi
  apply accessValid_of_nat
  · rw [h]; simp only [MEMORY_BYTES, Nat.reducePow]; omega
  · rw [h]; omega

/-- A 3-word store block `sd {v0,v8,v16}, {0,8,16}(base)` into table slot `i`. -/
theorem tb_store3 (s : MachineState) (st : SymState) (pc : Word) (base v0 v8 v16 : E) (i : Nat) (hi : i < 512)
    (hmem : st.mem = [({ base := some base, off := 16#64 }, v16), ({ base := some base, off := 8#64 }, v8),
      ({ base := some base, off := 0#64 }, v0)])
    (hbase : base.eval s = TBL_BASE + BitVec.ofNat 64 (32 * i)) :
    (∀ a : Word, (a.toNat < 0x20000 + 32 * i ∨ 0x20000 + 32 * i + 24 ≤ a.toNat) →
      (st.toState s pc).getMem a = s.getMem a) ∧
    (st.toState s pc).getMem (TBL_BASE + BitVec.ofNat 64 (32 * i)) = v0.eval s ∧
    (st.toState s pc).getMem (TBL_BASE + BitVec.ofNat 64 (32 * i + 8)) = v8.eval s ∧
    (st.toState s pc).getMem (TBL_BASE + BitVec.ofNat 64 (32 * i + 16)) = v16.eval s := by
  have ha0 := tb_addr0_toNat i hi
  have ha8 := tblAddr_toNat i 8 hi (by norm_num)
  have ha16 := tblAddr_toNat i 16 hi (by norm_num)
  have e0 : Addr.eval s { base := some base, off := 0#64 } = TBL_BASE + BitVec.ofNat 64 (32 * i) := by
    simp only [Addr.eval, hbase, BitVec.add_zero]
  have e8 : Addr.eval s { base := some base, off := 8#64 } = TBL_BASE + BitVec.ofNat 64 (32 * i + 8) := by
    simp only [Addr.eval, hbase]; rw [BitVec.add_assoc, bv_ofNat_add]
  have e16 : Addr.eval s { base := some base, off := 16#64 } = TBL_BASE + BitVec.ofNat 64 (32 * i + 16) := by
    simp only [Addr.eval, hbase]; rw [BitVec.add_assoc, bv_ofNat_add]
  have n0_8 : TBL_BASE + BitVec.ofNat 64 (32 * i) ≠ TBL_BASE + BitVec.ofNat 64 (32 * i + 8) := by
    intro h; have := congrArg BitVec.toNat h; rw [ha0, ha8] at this; omega
  have n0_16 : TBL_BASE + BitVec.ofNat 64 (32 * i) ≠ TBL_BASE + BitVec.ofNat 64 (32 * i + 16) := by
    intro h; have := congrArg BitVec.toNat h; rw [ha0, ha16] at this; omega
  have n8_16 : TBL_BASE + BitVec.ofNat 64 (32 * i + 8) ≠ TBL_BASE + BitVec.ofNat 64 (32 * i + 16) := by
    intro h; have := congrArg BitVec.toNat h; rw [ha8, ha16] at this; omega
  refine ⟨fun a ha => ?_, ?_, ?_, ?_⟩
  · have m0 : a ≠ TBL_BASE + BitVec.ofNat 64 (32 * i) := fun h => by rw [h, ha0] at ha; omega
    have m8 : a ≠ TBL_BASE + BitVec.ofNat 64 (32 * i + 8) := fun h => by rw [h, ha8] at ha; omega
    have m16 : a ≠ TBL_BASE + BitVec.ofNat 64 (32 * i + 16) := fun h => by rw [h, ha16] at ha; omega
    rw [SymState.toState_getMem, hmem]
    simp only [memEval, e0, e8, e16, m0, m8, m16, ↓reduceIte]
  · rw [SymState.toState_getMem, hmem]
    simp only [memEval, e0, e8, e16, n0_8, n0_16, eq_self_iff_true, ↓reduceIte]
  · rw [SymState.toState_getMem, hmem]
    simp only [memEval, e0, e8, e16, n8_16, eq_self_iff_true, ↓reduceIte]
  · rw [SymState.toState_getMem, hmem]
    simp only [memEval, e0, e8, e16, eq_self_iff_true, ↓reduceIte]

theorem tb_w0 (ht p : Nat) (hht : ht ≤ 8) (hp : p < 256) :
    ((BitVec.ofNat 64 ht <<< 12) ||| 0x320#64) ||| (BitVec.ofNat 64 p <<< 16) =
      w0XmssNode 3 ht p := by
  have h1 : (0x320 : Nat) < 2 ^ 12 := by decide
  rw [BitVec.or_comm (BitVec.ofNat 64 ht <<< 12), show (0x320#64 : Word) = BitVec.ofNat 64 0x320 from rfl,
    bv_or_shift_eq_add h1 (by decide) (by omega),
    bv_or_shift_eq_add (by omega : 0x320 + ht * 2 ^ 12 < 2 ^ 16) (by decide) (by omega)]
  unfold w0XmssNode; congr 1
  rw [Nat.mod_eq_of_lt (by omega : ht < 16), Nat.mod_eq_of_lt (by omega : p < 4096)]; omega

theorem tb_ult (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

/-! ### Section 5: Leaf loop (`[4..16]`, 256 x `wots_leaf_sign(3, j, 0, false)`) -/

theorem tb_leaf_loop (skSeed : Node) (s₀ : MachineState) (hsk₀ : SkSeedInMem s₀ skSeed) (hro₀ : RodataAt s₀) :
    ∀ (rem j : Nat) (_hj : j + rem = 256) (_hpos : 0 < rem) (tbl : Nat → Nat → NodeM) (s : MachineState),
      s.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 4) →
      s.getReg .x2 = HS_SP_FRAME →
      s.getReg .x8 = BitVec.ofNat 64 j →
      s.getReg .x9 = 0x20000#64 →
      s.getReg .x18 = 0x22000#64 →
      RegsPreserved tbClob s₀ s →
      MemEqOutside gcTbMemRanges s₀ s →
      TblPre s tbl 0 j →
      SimRun signImage s (gcTbLeafLoop skSeed rem j tbl) (rem * 39923)
        (fun t tbl' c =>
          t.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 17) ∧
          t.getReg .x2 = HS_SP_FRAME ∧ t.getReg .x9 = 0x20000#64 ∧
          RegsPreserved tbClob s₀ t ∧ MemEqOutside gcTbMemRanges s₀ t ∧
          TblPre t tbl' 0 256 ∧
          c.steps ≤ rem * 39923 ∧ c.cycles ≤ rem * 232973 ∧
          c.blocks = rem * 1386 ∧ c.calls = rem * 1381) := by
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ r ih =>
    intro j hj _ tbl s hpc hsp h8 h9 h18 hreg hmem hpre
    have hj256 : j < 256 := by omega
    have hsk : SkSeedInMem s skSeed := hsk₀.of_memEqOutside hmem tb_ranges_sk
    have hro : RodataAt s := hro₀.of_memEqOutside hmem tb_ranges_ro
    -- `[4..7]`: a0 = 3, a1 = j, a2 = 0, a3 = 0; `[8]`: `jal ra, wots_leaf_sign`
    have hstA := symRun_reloc tbSymLfPre tbIndepLfPre (tbSub 4 4 tbBlkLfPre rfl (by decide)) s hpc
      (by simp [Result.obligs, tbSymLfPre.res, Oblig.all])
    set s1 := tbSymLfPre.res.st.toState s (tbSymLfPre.res.pc.eval s + ((SG_PC_gc_tb + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 8) := by
      rw [hs1, SymState.toState_pc]; simp only [tbSymLfPre.res, E.eval]; decide
    have hregA : RegsPreserved [.x10, .x11, .x12, .x13] s s1 := SymState.regsPreserved (by decide) s _
    have hmemA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hfj : fetch signImage s1 = some (.base (.JAL .x1 (-1396#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_gc_tb 8 0xa8dff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ := Steps.of_jal_ra hfj
    set s1a := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-1396#21)) with hs1a
    have hwl := wotsLeafSign_spec skSeed ⟨3, by decide⟩ j (by omega) 0#64 (by decide) false (fun _ => 0)
      (fun h => by cases h) s1a
      (by change s1.pc + _ = _; rw [hs1_pc]; decide)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hregA .x2 (by decide), hsp])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp [tbSymLfPre.res, RegFile.get, E.eval])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp [tbSymLfPre.res, RegFile.get, E.eval, h8])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp [tbSymLfPre.res, RegFile.get, E.eval])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp [tbSymLfPre.res, RegFile.get, E.eval])
      ⟨by rw [hs1a, jal_getMem, hmemA]; exact hsk.1, by rw [hs1a, jal_getMem, hmemA]; exact hsk.2⟩
      (hro.of_memEqOutside (ranges := []) (fun a _ => by rw [hs1a, jal_getMem, hmemA]) (fun _ h => by cases h))
      (fun h => by cases h)
    simp only [gcTbLeafLoop]
    refine (tb_bind_flat (SimRun.steps_then (hstA.trans hstJ) hwl) (m₂ := 8 + r * 39923) ?_).conseq ?_
      (fun _ _ _ h _ => h)
    · rintro s2 res c1 ⟨c1', ⟨hs2_pc, hs2_sp, hs2_10, hs2_11, hs2_12, _, hregWL, hmemWL, hc1_st, hc1_cyc,
        hc1_blk, hc1_cal⟩, _, hc1_eq⟩ _
      have hc1s : c1.steps ≤ 39915 ∧ c1.cycles ≤ 232965 ∧ c1.blocks = 1386 ∧ c1.calls = 1381 := by
        rw [tb_wls] at hc1_st; rw [tb_wlc] at hc1_cyc; rw [tb_wlb] at hc1_blk; rw [tb_wlk] at hc1_cal
        rw [hc1_eq]; simp only [ExecCost.add, tbSymLfPre.res]; omega
      have hs2_pc' : s2.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 9) := by
        rw [hs2_pc, hs1a, jal_getReg_x1, hs1_pc]; decide
      have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 j := by
        rw [hregWL .x8 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregA .x8 (by decide), h8]
      have hs2_9 : s2.getReg .x9 = 0x20000#64 := by
        rw [hregWL .x9 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregA .x9 (by decide), h9]
      have hs2_18 : s2.getReg .x18 = 0x22000#64 := by
        rw [hregWL .x18 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregA .x18 (by decide), h18]
      have hbase : BitVec.ofNat 64 j <<< 5 + 0x22000#64 = TBL_BASE + BitVec.ofNat 64 (32 * (256 + j)) := by
        refine tb_base_eq _ _ (by omega) ?_
        rw [BitVec.toNat_add, bv_shl_ofNat_toNat j 5 (by decide) (by omega)]
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
      have hobl : tbSymLfPost.res.obligs s2 := by
        simp only [Result.obligs, tbSymLfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hs2_8, hs2_18, hsh5, hbase, BitVec.add_zero]
        exact ⟨tb_valid _ 16 (by omega) (by decide) (by decide), tb_valid _ 8 (by omega) (by decide) (by decide),
          tb_valid0 _ (by omega)⟩
      have hstB := symRun_reloc tbSymLfPost tbIndepLfPost (tbSub 9 8 tbBlkLfPost rfl (by decide)) s2 hs2_pc' hobl
      obtain ⟨hmemB, hw0, hw8, hw16⟩ := tb_store3 s2 tbSymLfPost.res.st
        (tbSymLfPost.res.pc.eval s2 + ((SG_PC_gc_tb + BitVec.ofNat 64 (4 * 9)) - 0x1000#64))
        _ (E.reg .x10) (E.reg .x11) (E.reg .x12) (256 + j) (by omega) rfl
        (by simp only [E.eval, BinOp.eval, hs2_8, hs2_18, hsh5, hbase])
      set u := tbSymLfPost.res.st.toState s2 (tbSymLfPost.res.pc.eval s2 + ((SG_PC_gc_tb + BitVec.ofNat 64 (4 * 9)) - 0x1000#64)) with hu
      have hregB : RegsPreserved [.x5, .x8] s2 u := SymState.regsPreserved (by decide) s2 _
      have hu_8 : u.getReg .x8 = BitVec.ofNat 64 (j + 1) := by
        rw [hu, SymState.toState_getReg]; simp only [tbSymLfPost.res, RegFile.get, E.eval, BinOp.eval, hs2_8, bv_ofNat_add]
      have hidx : tblIdx 0 j = 256 + j := by simp [tblIdx]
      have hmem_s_s2 : MemEqOutside (wotsLeafSignMemRanges ⟨3, by decide⟩ false) s s2 := fun a ha => by
        rw [hmemWL a ha, hs1a, jal_getMem, hmemA]
      have hpre2 : TblPre s2 tbl 0 j := hpre.of_memEqOutside hmem_s_s2 tb_wl_tbl
      have hpreU : TblPre u (tbUpd tbl 0 j res.1) 0 (j + 1) := TblPre.write (by norm_num) (by norm_num; omega) hpre2
        (by rw [hidx]; exact hmemB)
        (by rw [hidx]; exact ⟨hw0.trans hs2_10, hw8.trans hs2_11, hw16.trans hs2_12⟩)
      have hregU : RegsPreserved tbClob s₀ u := fun r hr => by
        rw [hregB r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregWL r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hs1a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
          hregA r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg r hr]
      have hmemU : MemEqOutside gcTbMemRanges s₀ u := fun a ha => by
        have hT := ha (TBL_LO, TBL_HI) (by simp [gcTbMemRanges])
        simp only [TBL_LO, TBL_HI] at hT
        exact (hmemB a (by omega)).trans ((hmem_s_s2 a (fun rng hrng => ha rng (tb_wl_sub rng hrng))).trans
          (hmem a ha))
      have hu_2 : u.getReg .x2 = HS_SP_FRAME := by rw [hregB .x2 (by decide), hs2_sp]
      have hu_9 : u.getReg .x9 = 0x20000#64 := by rw [hregB .x9 (by decide), hs2_9]
      have hu_18 : u.getReg .x18 = 0x22000#64 := by rw [hregB .x18 (by decide), hs2_18]
      have hcmp : (BitVec.ofNat 64 (j + 1)).ult 256#64 = decide (j + 1 < 256) := tb_ult _ _ (by omega) (by decide)
      cases r with
      | zero =>
        have hu_pc : u.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 17) := by
          rw [hu, SymState.toState_pc]
          simp only [tbSymLfPost.res, E.eval, BinOp.eval, CmpOp.eval, hs2_8, bv_ofNat_add, hcmp,
            show decide (j + 1 < 256) = false by simp; omega, Bool.false_eq_true, ↓reduceIte]; decide
        simp only [gcTbLeafLoop]
        refine (SimRun.of_steps_val (tbUpd tbl 0 j res.1) hstB).conseq (by simp only [tbSymLfPost.res] <;> omega) ?_
        rintro t' tbl' c2 ⟨rfl, rfl, rfl⟩ _
        refine ⟨hu_pc, hu_2, hu_9, hregU, hmemU, by rw [show 256 = j + 1 by omega]; exact hpreU, ?_, ?_, ?_, ?_⟩ <;>
          (simp only [ExecCost.add, tbSymLfPost.res]; omega)
      | succ r' =>
        have hu_pc : u.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 4) := by
          rw [hu, SymState.toState_pc]
          simp only [tbSymLfPost.res, E.eval, BinOp.eval, CmpOp.eval, hs2_8, bv_ofNat_add, hcmp,
            show decide (j + 1 < 256) = true by simp; omega, ↓reduceIte]; decide
        have hrec := ih (j + 1) (by omega) (by omega) (tbUpd tbl 0 j res.1) u hu_pc hu_2 hu_8 hu_9 hu_18
          hregU hmemU hpreU
        refine (SimRun.steps_then hstB hrec).conseq (by simp only [tbSymLfPost.res] <;> omega) ?_
        rintro t' tbl' c2 ⟨c2', ⟨hpc', hsp', h9', hreg', hmem', hpre', hst', hcyc', hblk', hcal'⟩, _, rfl⟩ _
        refine ⟨hpc', hsp', h9', hreg', hmem', hpre', ?_, ?_, ?_, ?_⟩ <;>
          (simp only [ExecCost.add, tbSymLfPost.res]; omega)
    · simp only [tbSymLfPre.res, tb_wls]; omega

/-! ### Section 6: Node loop (`[20..42]`, `hash_merge_m` + `hout_nodem` per node) -/

theorem tb_node_loop (s₀ : MachineState) (k' m : Nat) (hk' : k' ≤ 6) (hm : m = 2 ^ (7 - k')) :
    ∀ (rem j : Nat) (_hj : j + rem = m) (_hpos : 0 < rem) (tbl : Nat → Nat → NodeM) (s : MachineState),
      s.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 20) →
      s.getReg .x2 = HS_SP_FRAME →
      s.getReg .x9 = 0x20000#64 →
      s.getReg .x19 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 (k' + 1) →
      s.getReg .x21 = BitVec.ofNat 64 j →
      RegsPreserved tbClob s₀ s →
      MemEqOutside gcTbMemRanges s₀ s →
      TblPre s tbl (k' + 1) j →
      SimRun signImage s (gcTbNodeLoop k' rem j tbl) (rem * 58)
        (fun t tbl' c =>
          t.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 43) ∧
          t.getReg .x2 = HS_SP_FRAME ∧ t.getReg .x9 = 0x20000#64 ∧
          t.getReg .x19 = BitVec.ofNat 64 m ∧ t.getReg .x20 = BitVec.ofNat 64 (k' + 1) ∧
          RegsPreserved tbClob s₀ t ∧ MemEqOutside gcTbMemRanges s₀ t ∧
          TblPre t tbl' (k' + 1) m ∧
          c.steps ≤ rem * 58 ∧ c.cycles ≤ rem * 196 ∧ c.blocks = rem ∧ c.calls = rem) := by
  have hm2 : 2 ≤ m := by
    rw [hm]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (7 - k') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm128 : m ≤ 128 := by
    rw [hm]; calc 2 ^ (7 - k') ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 128 := by norm_num
  have hpow8 : 2 ^ (8 - k') = 2 * m := by rw [hm]; exact tb_pow_succ k' hk'
  have hpow8' : 2 ^ (8 - (k' + 1)) = m := by rw [hm, show 8 - (k' + 1) = 7 - k' by omega]
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
  have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ r ih =>
    intro j hj _ tbl s hpc hsp h9 h19 h20 h21 hreg hmem hpre
    have hjm : j < m := by omega
    have hidxL : tblIdx k' (2 * j) = 2 * (m + j) := by unfold tblIdx; rw [hpow8]; omega
    have hidxR : tblIdx k' (2 * j + 1) = 2 * (m + j) + 1 := by unfold tblIdx; rw [hpow8]; omega
    have hidxN : tblIdx (k' + 1) j = m + j := by unfold tblIdx; rw [hpow8']
    have hL := hpre k' (2 * j) (by omega) (by rw [hpow8]; omega) (Or.inl (by omega))
    have hR := hpre k' (2 * j + 1) (by omega) (by rw [hpow8]; omega) (Or.inl (by omega))
    rw [hidxL] at hL; rw [hidxR] at hR
    -- `[20..33]`: heap index, child loads, `w0XmssNode 3 (k'+1) j`
    have hbaseP : (BitVec.ofNat 64 m + BitVec.ofNat 64 j) <<< 6 + 0x20000#64 =
        TBL_BASE + BitVec.ofNat 64 (32 * (2 * (m + j))) := by
      refine tb_base_eq _ _ (by omega) ?_
      rw [bv_ofNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat (m + j) 6 (by decide) (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have ha8 : TBL_BASE + BitVec.ofNat 64 (32 * (2 * (m + j))) + 8#64 =
        TBL_BASE + BitVec.ofNat 64 (32 * (2 * (m + j)) + 8) := by rw [BitVec.add_assoc, bv_ofNat_add]
    have ha16 : TBL_BASE + BitVec.ofNat 64 (32 * (2 * (m + j))) + 16#64 =
        TBL_BASE + BitVec.ofNat 64 (32 * (2 * (m + j)) + 16) := by rw [BitVec.add_assoc, bv_ofNat_add]
    have ha32 : TBL_BASE + BitVec.ofNat 64 (32 * (2 * (m + j))) + 32#64 =
        TBL_BASE + BitVec.ofNat 64 (32 * (2 * (m + j) + 1)) := by
      rw [BitVec.add_assoc, bv_ofNat_add, show 32 * (2 * (m + j)) + 32 = 32 * (2 * (m + j) + 1) by ring]
    have ha40 : TBL_BASE + BitVec.ofNat 64 (32 * (2 * (m + j))) + 40#64 =
        TBL_BASE + BitVec.ofNat 64 (32 * (2 * (m + j) + 1) + 8) := by
      rw [BitVec.add_assoc, bv_ofNat_add, show 32 * (2 * (m + j)) + 40 = 32 * (2 * (m + j) + 1) + 8 by ring]
    have ha48 : TBL_BASE + BitVec.ofNat 64 (32 * (2 * (m + j))) + 48#64 =
        TBL_BASE + BitVec.ofNat 64 (32 * (2 * (m + j) + 1) + 16) := by
      rw [BitVec.add_assoc, bv_ofNat_add, show 32 * (2 * (m + j)) + 48 = 32 * (2 * (m + j) + 1) + 16 by ring]
    have hoblP : tbSymNdPre.res.obligs s := by
      simp only [Result.obligs, tbSymNdPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        h19, h21, h9, hsh6, hbaseP, BitVec.add_zero]
      exact ⟨tb_valid _ 48 (by omega) (by decide) (by decide), tb_valid _ 40 (by omega) (by decide) (by decide),
        tb_valid _ 32 (by omega) (by decide) (by decide), tb_valid _ 16 (by omega) (by decide) (by decide),
        tb_valid _ 8 (by omega) (by decide) (by decide), tb_valid0 _ (by omega)⟩
    have hstP := symRun_reloc tbSymNdPre tbIndepNdPre (tbSub 20 14 tbBlkNdPre rfl (by decide)) s hpc hoblP
    set s1 := tbSymNdPre.res.st.toState s (tbSymNdPre.res.pc.eval s + ((SG_PC_gc_tb + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 34) := by
      rw [hs1, SymState.toState_pc]; simp only [tbSymNdPre.res, E.eval]; decide
    have hregP : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x22] s s1 :=
      SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hfj2 : fetch signImage s1 = some (.base (.JAL .x1 (-5620#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_gc_tb 34 0xa0dfe0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ2 := Steps.of_jal_ra hfj2
    set s1a := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-5620#21)) with hs1a
    have hreg1 : ∀ r : Reg, r ≠ .x1 → s1a.getReg r = (tbSymNdPre.res.st.regs.get r).eval s := fun r hr => by
      rw [hs1a, jal_getReg_ne _ _ _ hr, hs1, SymState.toState_getReg]
    have hhm := hashMergeM_spec codeAt_SG_hash_merge_m s1a (by change s1.pc + _ = _; rw [hs1_pc]; decide)
      (w0XmssNode 3 (k' + 1) j) 0#64 (tbl k' (2 * j)) (tbl k' (2 * j + 1))
      (by rw [hreg1 .x10 (by decide)]
          simp only [tbSymNdPre.res, RegFile.get, E.eval, BinOp.eval, h20, h21, hsh12, hsh16]
          exact tb_w0 (k' + 1) j (by omega) (by omega))
      (by rw [hreg1 .x11 (by decide)]; simp only [tbSymNdPre.res, RegFile.get, E.eval])
      (by rw [hreg1 .x12 (by decide)]
          simp only [tbSymNdPre.res, RegFile.get, E.eval, BinOp.eval, h19, h21, h9, hsh6, hbaseP]
          exact hL.1)
      (by rw [hreg1 .x13 (by decide)]
          simp only [tbSymNdPre.res, RegFile.get, E.eval, BinOp.eval, h19, h21, h9, hsh6, hbaseP, ha8]
          exact hL.2.1)
      (by rw [hreg1 .x14 (by decide)]
          simp only [tbSymNdPre.res, RegFile.get, E.eval, BinOp.eval, h19, h21, h9, hsh6, hbaseP, ha16]
          exact hL.2.2)
      (by rw [hreg1 .x15 (by decide)]
          simp only [tbSymNdPre.res, RegFile.get, E.eval, BinOp.eval, h19, h21, h9, hsh6, hbaseP, ha32]
          exact hR.1)
      (by rw [hreg1 .x16 (by decide)]
          simp only [tbSymNdPre.res, RegFile.get, E.eval, BinOp.eval, h19, h21, h9, hsh6, hbaseP, ha40]
          exact hR.2.1)
      (by rw [hreg1 .x17 (by decide)]
          simp only [tbSymNdPre.res, RegFile.get, E.eval, BinOp.eval, h19, h21, h9, hsh6, hbaseP, ha48]
          exact hR.2.2)
    simp only [gcTbNodeLoop]
    refine (tb_bind_flat (SimRun.steps_then (hstP.trans hstJ2) hhm) (m₂ := 23 + r * 58) ?_).conseq ?_
      (fun _ _ _ h _ => h)
    · rintro s3 ans c1 ⟨c1', ⟨hs3_pc, hm0, hm8, hm16, hm24, hregHM, hmemHM, hc1'⟩, _, hc1_eq⟩ _
      have hc1v : c1 = ⟨35, 164, 1, 1⟩ := by
        rw [hc1_eq, hc1'] <;> decide
      have hs3_pc' : s3.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 35) := by
        rw [hs3_pc, hs1a, jal_getReg_x1, hs1_pc]; decide
      have hfj3 : fetch signImage s3 = some (.base (.JAL .x1 (-5748#21))) := by
        rw [CodeAt.fetch_at codeAt_SG_gc_tb 35 0x98dfe0ef#32 rfl s3 hs3_pc']; rfl
      have hstJ3 := Steps.of_jal_ra hfj3
      set s3a := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 (-5748#21)) with hs3a
      obtain ⟨s4, hstH, hs4_pc, hs4_10, hs4_11, hs4_12, hregH, hmemH⟩ :=
        houtNodeM_spec codeAt_SG_hout_nodem s3a (by change s3.pc + _ = _; rw [hs3_pc']; decide) ans
          (by rw [hs3a, jal_getMem]; exact hm0) (by rw [hs3a, jal_getMem]; exact hm8)
          (by rw [hs3a, jal_getMem]; exact hm16) (by rw [hs3a, jal_getMem]; exact hm24)
      have hs4_pc' : s4.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 36) := by
        rw [hs4_pc, hs3a, jal_getReg_x1, hs3_pc']; decide
      have hthru : ∀ r : Reg, r ∉ [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28] →
          s4.getReg r = s1.getReg r := fun r hr => by
        rw [hregH r (fun hm => hr (reg_mem_of_subset rfl hm)), hs3a,
          jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
          hregHM r (fun hm => hr (reg_mem_of_subset rfl hm)), hs1a,
          jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide))]
      have hs4_22 : s4.getReg .x22 = BitVec.ofNat 64 (m + j) := by
        rw [hthru .x22 (by decide), hs1, SymState.toState_getReg]
        simp only [tbSymNdPre.res, RegFile.get, E.eval, BinOp.eval, h19, h21, bv_ofNat_add]
      have hs4_21 : s4.getReg .x21 = BitVec.ofNat 64 j := by rw [hthru .x21 (by decide), hregP .x21 (by decide), h21]
      have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 m := by rw [hthru .x19 (by decide), hregP .x19 (by decide), h19]
      have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 (k' + 1) := by
        rw [hthru .x20 (by decide), hregP .x20 (by decide), h20]
      have hs4_9 : s4.getReg .x9 = 0x20000#64 := by rw [hthru .x9 (by decide), hregP .x9 (by decide), h9]
      have hs4_2 : s4.getReg .x2 = HS_SP_FRAME := by rw [hthru .x2 (by decide), hregP .x2 (by decide), hsp]
      have hmem_s_s4 : MemEqOutside hashBufRange s s4 := fun a ha => by
        rw [hmemH a, hs3a, jal_getMem, hmemHM a ha, hs1a, jal_getMem, hmemP]
      -- `[36..42]`: store node at heap `m + j`, `j++`, loop
      have hbaseN : BitVec.ofNat 64 (m + j) <<< 5 + 0x20000#64 = TBL_BASE + BitVec.ofNat 64 (32 * (m + j)) := by
        refine tb_base_eq _ _ (by omega) ?_
        rw [BitVec.toNat_add, bv_shl_ofNat_toNat (m + j) 5 (by decide) (by omega)]
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
      have hoblN : tbSymNdPost.res.obligs s4 := by
        simp only [Result.obligs, tbSymNdPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hs4_22, hs4_9, hsh5, hbaseN, BitVec.add_zero]
        exact ⟨tb_valid _ 16 (by omega) (by decide) (by decide), tb_valid _ 8 (by omega) (by decide) (by decide),
          tb_valid0 _ (by omega)⟩
      have hstN := symRun_reloc tbSymNdPost tbIndepNdPost (tbSub 36 7 tbBlkNdPost rfl (by decide)) s4 hs4_pc' hoblN
      obtain ⟨hmemN, hw0, hw8, hw16⟩ := tb_store3 s4 tbSymNdPost.res.st
        (tbSymNdPost.res.pc.eval s4 + ((SG_PC_gc_tb + BitVec.ofNat 64 (4 * 36)) - 0x1000#64))
        _ (E.reg .x10) (E.reg .x11) (E.reg .x12) (m + j) (by omega) rfl
        (by simp only [E.eval, BinOp.eval, hs4_22, hs4_9, hsh5, hbaseN])
      set u := tbSymNdPost.res.st.toState s4 (tbSymNdPost.res.pc.eval s4 + ((SG_PC_gc_tb + BitVec.ofNat 64 (4 * 36)) - 0x1000#64)) with hu
      have hregN : RegsPreserved [.x5, .x21] s4 u := SymState.regsPreserved (by decide) s4 _
      have hu_21 : u.getReg .x21 = BitVec.ofNat 64 (j + 1) := by
        rw [hu, SymState.toState_getReg]; simp only [tbSymNdPost.res, RegFile.get, E.eval, BinOp.eval, hs4_21, bv_ofNat_add]
      have hpre4 : TblPre s4 tbl (k' + 1) j := hpre.of_memEqOutside hmem_s_s4 tb_hb_tbl
      have hpreU : TblPre u (tbUpd tbl (k' + 1) j (loNodeM ans)) (k' + 1) (j + 1) :=
        TblPre.write (by omega) (by rw [hpow8']; omega) hpre4
          (by rw [hidxN]; exact hmemN)
          (by rw [hidxN]; exact ⟨hw0.trans hs4_10, hw8.trans hs4_11, hw16.trans hs4_12⟩)
      have hregU : RegsPreserved tbClob s₀ u := fun r hr => by
        rw [hregN r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hthru r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregP r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg r hr]
      have hmemU : MemEqOutside gcTbMemRanges s₀ u := fun a ha => by
        have hT := ha (TBL_LO, TBL_HI) (by simp [gcTbMemRanges])
        simp only [TBL_LO, TBL_HI] at hT
        exact (hmemN a (by omega)).trans ((hmem_s_s4 a (fun rng hrng => ha rng (tb_hb_sub rng hrng))).trans
          (hmem a ha))
      have hu_2 : u.getReg .x2 = HS_SP_FRAME := by rw [hregN .x2 (by decide), hs4_2]
      have hu_9 : u.getReg .x9 = 0x20000#64 := by rw [hregN .x9 (by decide), hs4_9]
      have hu_19 : u.getReg .x19 = BitVec.ofNat 64 m := by rw [hregN .x19 (by decide), hs4_19]
      have hu_20 : u.getReg .x20 = BitVec.ofNat 64 (k' + 1) := by rw [hregN .x20 (by decide), hs4_20]
      have hcmp : (BitVec.ofNat 64 (j + 1)).ult (BitVec.ofNat 64 m) = decide (j + 1 < m) :=
        tb_ult _ _ (by omega) (by omega)
      have hstTail := (hstJ3.trans hstH).trans hstN
      cases r with
      | zero =>
        have hu_pc : u.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 43) := by
          rw [hu, SymState.toState_pc]
          simp only [tbSymNdPost.res, E.eval, BinOp.eval, CmpOp.eval, hs4_21, hs4_19, bv_ofNat_add, hcmp,
            show decide (j + 1 < m) = false by simp; omega, Bool.false_eq_true, ↓reduceIte]; decide
        simp only [gcTbNodeLoop]
        refine (SimRun.of_steps_val (tbUpd tbl (k' + 1) j (loNodeM ans)) hstTail).conseq
          (by simp only [tbSymNdPost.res] <;> omega) ?_
        rintro t' tbl' c2 ⟨rfl, rfl, rfl⟩ _
        refine ⟨hu_pc, hu_2, hu_9, hu_19, hu_20, hregU, hmemU, by rw [show m = j + 1 by omega]; exact hpreU,
          ?_, ?_, ?_, ?_⟩ <;> (rw [hc1v]; simp only [ExecCost.add, tbSymNdPost.res] <;> omega)
      | succ r' =>
        have hu_pc : u.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 20) := by
          rw [hu, SymState.toState_pc]
          simp only [tbSymNdPost.res, E.eval, BinOp.eval, CmpOp.eval, hs4_21, hs4_19, bv_ofNat_add, hcmp,
            show decide (j + 1 < m) = true by simp; omega, ↓reduceIte]; decide
        have hrec := ih (j + 1) (by omega) (by omega) (tbUpd tbl (k' + 1) j (loNodeM ans)) u hu_pc hu_2 hu_9
          hu_19 hu_20 hu_21 hregU hmemU hpreU
        refine (SimRun.steps_then hstTail hrec).conseq (by simp only [tbSymNdPost.res] <;> omega) ?_
        rintro t' tbl' c2 ⟨c2', ⟨hpc', hsp', h9', h19', h20', hreg', hmem', hpre', hst', hcyc', hblk', hcal'⟩, _, rfl⟩ _
        refine ⟨hpc', hsp', h9', h19', h20', hreg', hmem', hpre', ?_, ?_, ?_, ?_⟩ <;>
          (rw [hc1v]; simp only [ExecCost.add, tbSymNdPost.res]; omega)
    · simp only [tbSymNdPre.res]; omega

/-! ### Section 7: Level loop (`[19]`, node loop, `[43..46]`) -/

theorem tb_shr (r : Nat) (hr : r ≤ 6) : BitVec.ofNat 64 (2 ^ (r + 1)) >>> 1 = BitVec.ofNat 64 (2 ^ r) := by
  interval_cases r <;> decide

theorem tbNodes_succ (r : Nat) : tbNodes (r + 1) = 2 ^ (r + 1) + tbNodes r := rfl

theorem tb_lvl_loop (s₀ : MachineState) :
    ∀ (rem k' : Nat) (_hk : k' + rem = 7) (_hpos : 0 < rem) (tbl : Nat → Nat → NodeM) (s : MachineState),
      s.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 19) →
      s.getReg .x2 = HS_SP_FRAME →
      s.getReg .x9 = 0x20000#64 →
      s.getReg .x19 = BitVec.ofNat 64 (2 ^ rem) →
      s.getReg .x20 = BitVec.ofNat 64 (k' + 1) →
      RegsPreserved tbClob s₀ s →
      MemEqOutside gcTbMemRanges s₀ s →
      TblPre s tbl (k' + 1) 0 →
      SimRun signImage s (gcTbLvlLoop rem k' tbl) (58 * tbNodes rem + 5 * rem)
        (fun t tbl' c =>
          t.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 47) ∧
          t.getReg .x2 = HS_SP_FRAME ∧
          RegsPreserved tbClob s₀ t ∧ MemEqOutside gcTbMemRanges s₀ t ∧
          TblPre t tbl' 8 0 ∧
          c.steps ≤ 58 * tbNodes rem + 5 * rem ∧ c.cycles ≤ 196 * tbNodes rem + 5 * rem ∧
          c.blocks = tbNodes rem ∧ c.calls = tbNodes rem) := by
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ r ih =>
    intro k' hk _ tbl s hpc hsp h9 h19 h20 hreg hmem hpre
    have hk6 : k' ≤ 6 := by omega
    have hm : 2 ^ (r + 1) = 2 ^ (7 - k') := by rw [show 7 - k' = r + 1 by omega]
    have hstH := symRun_reloc tbSymLvHdr tbIndepLvHdr (tbSub 19 1 tbBlkLvHdr rfl (by decide)) s hpc
      (by simp [Result.obligs, tbSymLvHdr.res, Oblig.all])
    set s1 := tbSymLvHdr.res.st.toState s (tbSymLvHdr.res.pc.eval s + ((SG_PC_gc_tb + BitVec.ofNat 64 (4 * 19)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 20) := by
      rw [hs1, SymState.toState_pc]; simp only [tbSymLvHdr.res, E.eval]; decide
    have hregH : RegsPreserved [.x21] s s1 := SymState.regsPreserved (by decide) s _
    have hmemH : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hnl := tb_node_loop s₀ k' (2 ^ (r + 1)) hk6 hm (2 ^ (r + 1)) 0 (by omega) (by positivity) tbl s1 hs1_pc
      (by rw [hregH .x2 (by decide), hsp]) (by rw [hregH .x9 (by decide), h9])
      (by rw [hregH .x19 (by decide), h19]) (by rw [hregH .x20 (by decide), h20])
      (by rw [hs1, SymState.toState_getReg]; simp [tbSymLvHdr.res, RegFile.get, E.eval])
      (fun r hr => by rw [hregH r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg r hr])
      (fun a ha => (hmemH a).trans (hmem a ha))
      (hpre.of_getMem_eq hmemH)
    simp only [gcTbLvlLoop]
    rw [show 7 - k' = r + 1 by omega]
    refine (tb_bind_flat (SimRun.steps_then hstH hnl) (m₂ := 4 + (58 * tbNodes r + 5 * r)) ?_).conseq ?_
      (fun _ _ _ h _ => h)
    · rintro s2 tbl2 c1 ⟨c1', ⟨hs2_pc, hs2_sp, hs2_9, hs2_19, hs2_20, hreg2, hmem2, hpre2, hc_st, hc_cyc,
        hc_blk, hc_cal⟩, _, hc1_eq⟩ _
      have hc1v : c1.steps ≤ 1 + 2 ^ (r + 1) * 58 ∧ c1.cycles ≤ 1 + 2 ^ (r + 1) * 196 ∧
          c1.blocks = 2 ^ (r + 1) ∧ c1.calls = 2 ^ (r + 1) := by
        rw [hc1_eq]; simp only [ExecCost.add, tbSymLvHdr.res]; omega
      obtain ⟨hc1s, hc1c, hc1b, hc1k⟩ := hc1v
      have hstT := symRun_reloc tbSymLvTail tbIndepLvTail (tbSub 43 4 tbBlkLvTail rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, tbSymLvTail.res, Oblig.all])
      set u := tbSymLvTail.res.st.toState s2 (tbSymLvTail.res.pc.eval s2 + ((SG_PC_gc_tb + BitVec.ofNat 64 (4 * 43)) - 0x1000#64)) with hu
      have hregT : RegsPreserved [.x5, .x19, .x20] s2 u := SymState.regsPreserved (by decide) s2 _
      have hmemT : ∀ a, u.getMem a = s2.getMem a := SymState.memEq_of_nil rfl s2 _
      have hshr := tb_shr r (by omega)
      have hu_19 : u.getReg .x19 = BitVec.ofNat 64 (2 ^ r) := by
        rw [hu, SymState.toState_getReg]; simp only [tbSymLvTail.res, RegFile.get, E.eval, BinOp.eval, hs2_19, hsh1, hshr]
      have hu_20 : u.getReg .x20 = BitVec.ofNat 64 (k' + 1 + 1) := by
        rw [hu, SymState.toState_getReg]; simp only [tbSymLvTail.res, RegFile.get, E.eval, BinOp.eval, hs2_20, bv_ofNat_add]
      have hpreU : TblPre u tbl2 (k' + 1 + 1) 0 := by
        apply TblPre.next
        rw [show 8 - (k' + 1) = r + 1 by omega]
        exact hpre2.of_getMem_eq hmemT
      have hregU : RegsPreserved tbClob s₀ u := fun r hr => by
        rw [hregT r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg2 r hr]
      have hmemU : MemEqOutside gcTbMemRanges s₀ u := fun a ha => by rw [hmemT a, hmem2 a ha]
      have hu_2 : u.getReg .x2 = HS_SP_FRAME := by rw [hregT .x2 (by decide), hs2_sp]
      have hu_9 : u.getReg .x9 = 0x20000#64 := by rw [hregT .x9 (by decide), hs2_9]
      cases r with
      | zero =>
        have hu_pc : u.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 47) := by
          rw [hu, SymState.toState_pc]
          simp only [tbSymLvTail.res, E.eval, BinOp.eval, CmpOp.eval, hs2_19, hsh1, hshr]; decide
        have e1 : tbNodes (0 + 1) = 2 := rfl
        have e1' : tbNodes 1 = 2 := rfl
        have e2 : (2 : Nat) ^ (0 + 1) = 2 := rfl
        simp only [gcTbLvlLoop]
        refine (SimRun.of_steps_val tbl2 hstT).conseq (by simp only [tbSymLvTail.res, tbNodes] <;> omega) ?_
        rintro t' tbl' c2 ⟨rfl, rfl, rfl⟩ _
        refine ⟨hu_pc, hu_2, hregU, hmemU, by rw [show 8 = k' + 1 + 1 by omega]; exact hpreU, ?_, ?_, ?_, ?_⟩ <;>
          (simp only [ExecCost.add, tbSymLvTail.res]; omega)
      | succ r' =>
        have hr5 : r' ≤ 5 := by omega
        have hcmp : (!(BitVec.ofNat 64 (2 ^ (r' + 1))).ult 2#64) = true := by
          interval_cases r' <;> decide
        have hu_pc : u.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 19) := by
          rw [hu, SymState.toState_pc]
          simp only [tbSymLvTail.res, E.eval, BinOp.eval, CmpOp.eval, hs2_19, hsh1, hshr, hcmp, ↓reduceIte]; decide
        have hrec := ih (k' + 1) (by omega) (by omega) tbl2 u hu_pc hu_2 hu_9 hu_19 hu_20 hregU hmemU hpreU
        refine (SimRun.steps_then hstT hrec).conseq (by simp only [tbSymLvTail.res] <;> omega) ?_
        rintro t' tbl' c2 ⟨c2', ⟨hpc', hsp', hreg', hmem', hpre', hst', hcyc', hblk', hcal'⟩, _, rfl⟩ _
        refine ⟨hpc', hsp', hreg', hmem', hpre', ?_, ?_, ?_, ?_⟩ <;>
          (rw [tbNodes_succ (r' + 1)]; simp only [ExecCost.add, tbSymLvTail.res]; omega)
    · rw [tbNodes_succ r]; simp only [tbSymLvHdr.res]; omega

/-! ### Section 8: Top-level `gcTb_spec` -/

theorem gcTb_spec (skSeed : Node) (s : MachineState)
    (hpc : s.pc = SG_PC_gc_tb) (hsp : s.getReg .x2 = DATA_BASE)
    (hsk : SkSeedInMem s skSeed) (hro : RodataAt s) :
    SimRun signImage s (gcTbIdeal skSeed) TB_MAX_STEPS
      (fun t tbl c =>
        t.pc = 0x1004#64 ∧ t.getReg .x2 = DATA_BASE ∧ t.getReg .x5 = 0x1000#64 ∧
        TblAt t tbl ∧
        RegsPreserved gcTbClob s t ∧ MemEqOutside gcTbMemRanges s t ∧
        c.steps ≤ TB_MAX_STEPS ∧ c.cycles ≤ TB_MAX_CYCLES ∧
        c.blocks = TB_BLOCKS ∧ c.calls = TB_CALLS) := by
  have hstI := symRun_reloc tbSymInit tbIndepInit (tbSub 0 4 tbBlkInit rfl (by decide)) s
    (by rw [hpc]; rfl) (by simp [Result.obligs, tbSymInit.res, Oblig.all])
  set s1 := tbSymInit.res.st.toState s (tbSymInit.res.pc.eval s + ((SG_PC_gc_tb + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 4) := by
    rw [hs1, SymState.toState_pc]; simp only [tbSymInit.res, E.eval]; decide
  have hregI : RegsPreserved [.x2, .x8, .x9, .x18] s s1 := SymState.regsPreserved (by decide) s _
  have hmemI : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hs1_2 : s1.getReg .x2 = HS_SP_FRAME := by
    rw [hs1, SymState.toState_getReg]; simp only [tbSymInit.res, RegFile.get, E.eval, BinOp.eval, hsp]; decide
  have hleaf := tb_leaf_loop skSeed s hsk hro 256 0 rfl (by decide) (fun _ _ => zeroNodeM) s1 hs1_pc hs1_2
    (by rw [hs1, SymState.toState_getReg]; simp [tbSymInit.res, RegFile.get, E.eval])
    (by rw [hs1, SymState.toState_getReg]; simp [tbSymInit.res, RegFile.get, E.eval])
    (by rw [hs1, SymState.toState_getReg]; simp [tbSymInit.res, RegFile.get, E.eval])
    (fun r hr => hregI r (fun hm => hr (reg_mem_of_subset rfl hm)))
    (fun a _ => hmemI a)
    (fun k j _ _ h => by rcases h with h | ⟨_, h⟩ <;> omega)
  unfold gcTbIdeal
  refine (tb_bind_flat (SimRun.steps_then hstI hleaf) (m₂ := 2 + (58 * tbNodes 7 + 5 * 7) + 3) ?_).conseq ?_
    (fun _ _ _ h _ => h)
  · rintro s2 tbl c1 ⟨c1', ⟨hs2_pc, hs2_sp, hs2_9, hreg2, hmem2, hpre2, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _,
      hc1_eq⟩ _
    have hstL := symRun_reloc tbSymLvInit tbIndepLvInit (tbSub 17 2 tbBlkLvInit rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, tbSymLvInit.res, Oblig.all])
    set s3 := tbSymLvInit.res.st.toState s2 (tbSymLvInit.res.pc.eval s2 + ((SG_PC_gc_tb + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = SG_PC_gc_tb + BitVec.ofNat 64 (4 * 19) := by
      rw [hs3, SymState.toState_pc]; simp only [tbSymLvInit.res, E.eval]; decide
    have hregL : RegsPreserved [.x19, .x20] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemL : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rfl s2 _
    have hpre3 : TblPre s3 tbl (0 + 1) 0 := TblPre.next (hpre2.of_getMem_eq hmemL)
    have hlvl := tb_lvl_loop s 7 0 rfl (by decide) tbl s3 hs3_pc
      (by rw [hregL .x2 (by decide), hs2_sp]) (by rw [hregL .x9 (by decide), hs2_9])
      (by rw [hs3, SymState.toState_getReg]; simp [tbSymLvInit.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [tbSymLvInit.res, RegFile.get, E.eval])
      (fun r hr => by rw [hregL r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg2 r hr])
      (fun a ha => (hmemL a).trans (hmem2 a ha))
      hpre3
    refine ((SimRun.steps_then hstL hlvl).then_steps_var (M := 3) ?_).conseq
      (by simp only [tbSymLvInit.res] <;> omega) (fun _ _ _ h _ => h)
    rintro s4 tbl4 c2 ⟨c2', ⟨hs4_pc, hs4_sp, hreg4, hmem4, hpre4, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, hc2_eq⟩ _
    have hstF := symRun_reloc tbSymFin tbIndepFin (tbSub 47 3 tbBlkFin rfl (by decide)) s4 hs4_pc
      (by simp [Result.obligs, tbSymFin.res, Oblig.all])
    set t := tbSymFin.res.st.toState s4 (tbSymFin.res.pc.eval s4 + ((SG_PC_gc_tb + BitVec.ofNat 64 (4 * 47)) - 0x1000#64)) with ht
    have hregF : RegsPreserved [.x2, .x5] s4 t := SymState.regsPreserved (by decide) s4 _
    have hmemF : ∀ a, t.getMem a = s4.getMem a := SymState.memEq_of_nil rfl s4 _
    have ht_2 : t.getReg .x2 = DATA_BASE := by
      rw [ht, SymState.toState_getReg]; simp only [tbSymFin.res, RegFile.get, E.eval, BinOp.eval, hs4_sp]; decide
    rw [tbNodes_seven] at hc2_st hc2_cyc hc2_blk hc2_cal
    refine ⟨3, 3, t, le_rfl, Steps.of_eq hstF rfl rfl, ?_, ht_2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht, SymState.toState_pc]; simp only [tbSymFin.res, E.eval]; decide
    · rw [ht, SymState.toState_getReg]; simp [tbSymFin.res, RegFile.get, E.eval]
    · intro k j hk hj
      exact (hpre4.of_getMem_eq hmemF) k j hk hj (Or.inl (by omega))
    · intro r hr
      by_cases h2 : r = .x2
      · subst h2; rw [ht_2, hsp]
      · have hr' : r ∉ tbClob := fun hm => by
          unfold tbClob at hm; rcases List.mem_cons.mp hm with h | h
          · exact h2 h
          · exact hr h
        have hr5 : r ≠ .x5 := fun h => hr (by subst h; decide)
        rw [hregF r (fun hm => by
              rcases List.mem_cons.mp hm with h | h
              · exact h2 h
              · exact hr5 (List.mem_singleton.mp h)),
          hreg4 r hr']
    · intro a ha; rw [hmemF a, hmem4 a ha]
    all_goals (rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, tbSymInit.res, tbSymLvInit.res, tb_wlb, tb_wlk,
      TB_MAX_STEPS, TB_MAX_CYCLES, TB_BLOCKS, TB_CALLS]; omega)
  · simp only [tbSymInit.res, tbNodes_seven, TB_MAX_STEPS]; omega

end ShrincsGolfCandidate.F5_2871.Machine.GcTbProof
