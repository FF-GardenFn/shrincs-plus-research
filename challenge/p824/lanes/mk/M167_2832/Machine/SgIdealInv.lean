-- Derived from the file of the same name in submission c5cfe450 (Apache 2.0) for the 2,822-byte entry (lane MK,
-- top-heap section owned). Sections 6 (`idealInv_signHtLayerM`) and 7 (parsed signer) of the live/pilot file are
-- NOT in this file: they do not fit the 2,822 Scheme and are being rewritten by the signing lane (MS3); see the lane
-- notes for the exact cut.
import ShrincsGolfCandidate.M167_2832.Machine.Base
import ShrincsGolfCandidate.M167_2832.Machine.Z1KgFacts

/-!
# `M167_2832` Pure Ideal Invariants & Unconditional Query Boundedness (`SgIdealInv.lean`)

Provides:
1. `IdealInv` (branch-universal postcondition on `OracleComp HashSpec`) + `ExecSim.with_idealInv`.
2. `allQueriesBounded_execute`: EVERY query emitted by `Riscv.execute image steps s` automatically
   satisfies `q.blocks ≤ MEMORY_BYTES / 64`.
3. `L3HeapInMerkle`, the ordinary builder `buildL3HeapOrdM`, the frozen heap of the 2,822 top search
   (`L3Heap.freeze`, `PadSpine 3`), `buildL3HeapM_eq_ord`, `idealInv_buildL3HeapM`, `idealInv_bgsSignFtsM`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Z1KgFacts

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. `IdealInv` & `ExecSim.with_idealInv` -/

/-- Branch-universal postcondition: every leaf of `oa` satisfies `Q`. -/
def IdealInv {α : Type} (Q : α → Prop) (oa : OracleComp HashSpec α) : Prop :=
  OracleComp.construct Q (fun _ _ next => ∀ v, next v) oa

@[simp] theorem idealInv_pure {α : Type} (Q : α → Prop) (a : α) :
    IdealInv Q (pure a : OracleComp HashSpec α) ↔ Q a := Iff.rfl

@[simp] theorem idealInv_hQuery (Q : BitVec 256 → Prop) (q : Query) :
    IdealInv Q (hQuery q) ↔ ∀ v, Q v := Iff.rfl

theorem idealInv_bind {α β : Type} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (hoa : IdealInv P oa) (hf : ∀ a, P a → IdealInv Q (f a)) :
    IdealInv Q (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using hf a hoa
  | query_bind q k ih =>
    rw [bind_assoc]
    exact fun v => ih v (hoa v)

theorem idealInv_mono {α : Type} {P Q : α → Prop} {oa : OracleComp HashSpec α}
    (hPQ : ∀ a, P a → Q a) (h : IdealInv P oa) : IdealInv Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact hPQ a h
  | query_bind q k ih => exact fun v => ih v (h v)

private theorem idealInv_true {α : Type} (oa : OracleComp HashSpec α) : IdealInv (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind _ _ ih => exact fun v => ih v

private theorem idealInv_of_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) :
    IdealInv Q (pure a : OracleComp HashSpec α) := h

theorem ExecSim.with_idealInv {β : Type} {R : Execution → β → Nat → Nat → Prop} {Q : β → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (hinv : IdealInv Q ideal) :
    ExecSim (fun e b blks calls => R e b blks calls ∧ Q b) exec ideal := by
  induction hsim with
  | pure h => exact .pure ⟨h, hinv⟩
  | query_bind _ ih => exact .query_bind fun a => ih a (hinv a)

attribute [irreducible] IdealInv

/-! ### 2. Unconditional `AllQueriesBounded (Riscv.execute image steps s)` -/

theorem hashInput_blocks_le {s : MachineState} (hv : hashArgumentsValid s = true) :
    (hashInput s).blocks ≤ MEMORY_BYTES / 64 := by
  unfold hashArgumentsValid rangeValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨_, ⟨hpos, hmod⟩⟩, hrng⟩, _⟩, _⟩ := hv
  have hle : (s.getReg .x11).toNat ≤ MEMORY_BYTES := by omega
  change ((s.getReg .x11).toNat / 64 - 1) + 1 ≤ MEMORY_BYTES / 64
  omega

private theorem allQueriesBounded_bind_local {α β : Type} {p : OracleComp HashSpec α}
    {k : α → OracleComp HashSpec β} (hp : AllQueriesBounded p) (hk : ∀ a, AllQueriesBounded (k a)) :
    AllQueriesBounded (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    exact ⟨hp.1, fun v => ih v (hp.2 v)⟩

theorem allQueriesBounded_execute (image : Image) :
    ∀ (steps : Nat) (s : MachineState), AllQueriesBounded (Riscv.execute image steps s) := by
  intro steps
  induction steps with
  | zero => intro s; trivial
  | succ steps ih =>
    intro s
    unfold Riscv.execute
    split
    · trivial
    · by_cases h0 : (s.getReg .x5 = 0 && hashArgumentsValid s) = true
      · rw [if_pos h0]
        have hv : hashArgumentsValid s = true := (Bool.and_eq_true_iff.mp h0).2
        exact allQueriesBounded_bind_local (p := HashSpec.query (hashInput s))
          ⟨hashInput_blocks_le hv, fun _ => trivial⟩
          (fun ans => allQueriesBounded_bind_local (ih (writeHash s ans)) (fun _ => trivial))
      · rw [if_neg h0]; split_ifs <;> trivial
    · rename_i instr _ _
      cases ordinaryStep s instr with
      | none => trivial
      | some nxt => exact allQueriesBounded_bind_local (ih nxt) (fun _ => trivial)

/-! ### 3. Pure Node-Range Helpers -/

theorem inMerkle_zero : InMerkle 0 := by unfold InMerkle MERKLE_RADIX HI_A LO_A; decide
theorem inChain_zero  : InChain 0  := by unfold InChain CHAIN_RADIX HI_A LO_C; decide
theorem inStep1_zero  : InStep1 0  := by unfold InStep1 STEP1_RADIX HI_1 LO_C; decide

theorem inMerkle_merkleNodeOf (v : BitVec 256) : InMerkle (merkleNodeOf v) := by
  have h1 := (BitVec.extractLsb' 0 120 v).isLt
  have h2 := Nat.mod_lt (BitVec.extractLsb' 128 64 v).toNat (by decide : 0 < HI_A)
  unfold InMerkle merkleNodeOf MERKLE_RADIX HI_A LO_A at *
  rw [BitVec.toNat_ofNat]; omega

theorem inChain_chainNodeOf (v : BitVec 256) : InChain (chainNodeOf v) := by
  have h1 := (BitVec.extractLsb' 0 121 v).isLt
  have h2 := Nat.mod_lt (BitVec.extractLsb' 128 64 v).toNat (by decide : 0 < HI_A)
  unfold InChain chainNodeOf CHAIN_RADIX HI_A LO_C at *
  rw [BitVec.toNat_ofNat]; omega

theorem inStep1_step1NodeOf (v : BitVec 256) : InStep1 (step1NodeOf v) := by
  have h1 := (BitVec.extractLsb' 0 121 v).isLt
  have h2 := Nat.mod_lt (BitVec.extractLsb' 128 64 v).toNat (by decide : 0 < HI_1)
  unfold InStep1 step1NodeOf STEP1_RADIX HI_1 LO_C at *
  rw [BitVec.toNat_ofNat]; omega

theorem inChain_seedNode (v : BitVec 128) : InChain (seedNode v) := by
  have hv := v.isLt
  unfold InChain seedNode CHAIN_RADIX HI_A LO_C
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans hv (by decide : 2 ^ 128 < 2 ^ 129))]; omega

theorem inStep1_of_inChain {nd : Node} (h : InChain nd) : InStep1 nd := by
  unfold InChain InStep1 CHAIN_RADIX STEP1_RADIX HI_A HI_1 LO_C at *; omega

theorem inChain_of_inMerkle {nd : Node} (h : InMerkle nd) : InChain nd := by
  unfold InMerkle InChain MERKLE_RADIX CHAIN_RADIX HI_A LO_A LO_C at *; omega

theorem inStep1_seedNode (v : BitVec 128) : InStep1 (seedNode v) :=
  inStep1_of_inChain (inChain_seedNode v)

theorem inMerkle_lt128 {nd : Node} (h : InMerkle nd) : nd.toNat < 2 ^ 128 := by
  unfold InMerkle MERKLE_RADIX HI_A LO_A at h; omega

private theorem getD_node_pred {P : Node → Prop} (h0 : P 0) {ls : List Node}
    (h : ∀ x ∈ ls, P x) (j : Nat) : P (ls.getD j 0) := by
  by_cases hj : j < ls.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact h ls[j] (List.getElem_mem hj)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hj), Option.getD_none]
    exact h0

/-! ### 4. `L3HeapInMerkle` & `idealInv_buildL3HeapM` -/

def L3HeapInMerkle (hp : L3Heap) : Prop :=
  hp.levels.length = 9 ∧
  ∀ k < 9, (hp.level k).length = 2 ^ (9 - k) ∧ ∀ j < 2 ^ (9 - k), InMerkle ((hp.level k).getD j 0)

theorem L3HeapInMerkle.level0_lt128 {hp : L3Heap} (h : L3HeapInMerkle hp) :
    ∀ j < 512, ((hp.level 0).getD j 0).toNat < 2 ^ 128 :=
  fun j hj => inMerkle_lt128 ((h.2 0 (by decide)).2 j hj)

theorem L3HeapInMerkle.topLeft_inMerkle {hp : L3Heap} (h : L3HeapInMerkle hp) :
    InMerkle hp.topLeft := (h.2 8 (by decide)).2 0 (by decide)

theorem L3HeapInMerkle.topRight_inMerkle {hp : L3Heap} (h : L3HeapInMerkle hp) :
    InMerkle hp.topRight := (h.2 8 (by decide)).2 1 (by decide)

theorem L3HeapInMerkle.topSib_inMerkle {hp : L3Heap} (h : L3HeapInMerkle hp) (lf3 : Nat) :
    InMerkle (hp.topSib lf3) := by
  unfold L3Heap.topSib; split_ifs
  · exact h.topRight_inMerkle
  · exact h.topLeft_inMerkle

theorem L3HeapInMerkle.auth0_inMerkle {hp : L3Heap} (h : L3HeapInMerkle hp) (lf3 : Nat) (hlf : lf3 < 512) :
    InMerkle (hp.auth0 lf3) := by
  unfold L3Heap.auth0
  exact (h.2 0 (by decide)).2 (lf3 ^^^ 1) (Nat.xor_lt_two_pow hlf (by decide : (1 : Nat) < 2 ^ 9))

theorem L3HeapInMerkle.authMid_inMerkle {hp : L3Heap} (h : L3HeapInMerkle hp) (lf3 : Nat) (hlf : lf3 < 512) :
    (hp.authMid lf3).length = 7 ∧ ∀ x ∈ hp.authMid lf3, InMerkle x := by
  unfold L3Heap.authMid
  refine ⟨by simp, ?_⟩
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  have hdiv : lf3 / 2 ^ (j + 1) < 2 ^ (9 - (j + 1)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 9 - (j + 1) + (j + 1) = 9 by omega]
    exact hlf
  have h1 : (1 : Nat) < 2 ^ (9 - (j + 1)) := by
    have : 2 ^ 1 ≤ 2 ^ (9 - (j + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact (h.2 (j + 1) (by omega)).2 _ (Nat.xor_lt_two_pow hdiv h1)

private theorem idealInv_buildL3LeavesM (skSeed : BitVec 128) :
    ∀ rem acc, (∀ x ∈ acc, InMerkle x) →
      IdealInv (fun ls => ls.length = acc.length + rem ∧ ∀ x ∈ ls, InMerkle x) (buildL3LeavesM skSeed rem acc) := by
  intro rem; induction rem with
  | zero =>
    intro acc hacc; rw [buildL3LeavesM, idealInv_pure]
    exact ⟨by simp, fun x hx => hacc x (List.mem_reverse.mp hx)⟩
  | succ rem ih =>
    intro acc hacc
    rw [buildL3LeavesM]; dsimp only
    have hstep : ∀ raw, IdealInv (fun ls => ls.length = acc.length + (rem + 1) ∧ ∀ x ∈ ls, InMerkle x)
        (buildL3LeavesM skSeed rem (merkleNodeOf raw :: acc)) := fun raw =>
      idealInv_mono (fun ls ⟨hl, hm⟩ => ⟨by simp only [List.length_cons] at hl; omega, hm⟩)
        (ih (merkleNodeOf raw :: acc) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'; exact inMerkle_merkleNodeOf raw; exact hacc x hx'))
    split_ifs
    · exact idealInv_bind (idealInv_true _) (fun ⟨r, _⟩ _ => by simpa using hstep r)
    · exact idealInv_bind (idealInv_true _) (fun raw _ => hstep raw)

private theorem idealInv_htMerklePairL3M (h : Nat) :
    ∀ cur idx acc, (∀ x ∈ acc, InMerkle x) →
      IdealInv (fun ls => ls.length = acc.length + cur.length / 2 ∧ ∀ x ∈ ls, InMerkle x)
        (htMerklePairL3M h idx cur acc) := by
  intro cur; induction cur using List.twoStepInduction with
  | nil =>
    intro idx acc hacc; rw [htMerklePairL3M, idealInv_pure]
    exact ⟨by simp, fun x hx => hacc x (List.mem_reverse.mp hx)⟩
  | singleton a =>
    intro idx acc hacc; rw [htMerklePairL3M, idealInv_pure]
    exact ⟨by simp, fun x hx => hacc x (List.mem_reverse.mp hx)⟩
  | cons_cons l r rest ih =>
    intro idx acc hacc
    rw [htMerklePairL3M]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ?_)
    exact idealInv_mono (fun ls ⟨hl, hm⟩ => ⟨by simp only [List.length_cons] at hl ⊢; omega, hm⟩)
      (ih (idx + 1) (merkleNodeOf ans :: acc) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact inMerkle_merkleNodeOf ans; exact hacc x hx'))

private theorem idealInv_buildL3LevelsM :
    ∀ rem h cur acc,
      rem + h = 8 → cur.length = 2 ^ (9 - h) → acc.length = h + 1 →
      (∀ k ≤ h, (acc.reverse.getD k []).length = 2 ^ (9 - k) ∧ ∀ x ∈ acc.reverse.getD k [], InMerkle x) →
      IdealInv (fun lvls => lvls.length = 9 ∧ ∀ k < 9, (lvls.getD k []).length = 2 ^ (9 - k) ∧ ∀ x ∈ lvls.getD k [], InMerkle x)
        (buildL3LevelsM rem h cur acc) := by
  intro rem; induction rem with
  | zero =>
    intro h cur acc hrh _ hacc hinv
    have hh : h = 8 := by omega
    subst hh
    simp only [buildL3LevelsM, idealInv_pure, List.length_reverse]
    exact ⟨hacc, fun k hk => hinv k (by omega)⟩
  | succ rem ih =>
    intro h cur acc hrh hcur hacc hinv
    rw [buildL3LevelsM]
    refine idealInv_bind (idealInv_htMerklePairL3M h cur 0 [] (by simp)) (fun nxt ⟨hnlen, hnm⟩ => ?_)
    have hnlen' : nxt.length = 2 ^ (9 - (h + 1)) := by
      rw [hnlen, List.length_nil, Nat.zero_add, hcur, show 9 - h = (9 - (h + 1)) + 1 by omega, pow_succ]
      omega
    exact ih (h + 1) nxt (nxt :: acc) (by omega) hnlen' (by simp [hacc]) (fun k hk => by
      rw [List.reverse_cons]
      by_cases hkh : k ≤ h
      · have hlt : k < acc.reverse.length := by rw [List.length_reverse, hacc]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
        exact hinv k hkh
      · have hkeq : k = h + 1 := by omega
        subst hkeq
        have hlenR : acc.reverse.length = h + 1 := by rw [List.length_reverse, hacc]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenR, Nat.sub_self]
        exact ⟨hnlen', hnm⟩)

/-- The accepted ordinary builder (`build_l3_heap` itself, before the top search): every leaf and
    level, then the optional raw root of the ORDINARY halves. The machine routine still implements
    exactly this; `Scheme.buildL3HeapM` is composed from it and `searchPadM 3` (`buildL3HeapM_eq_ord`). -/
def buildL3HeapOrdM (skSeed : BitVec 128) (computeRoot : Bool) :
    OracleComp HashSpec (L3Heap × Option (BitVec 256)) := do
  let lvl0 ← buildL3LeavesM skSeed 512 []
  let lvls ← buildL3LevelsM 8 0 lvl0 [lvl0]
  let hp : L3Heap := ⟨lvls⟩
  if computeRoot then do
    let pk ← hQuery (wireH 3 0 0 8 hp.topLeft hp.topRight)
    pure (hp, some pk)
  else pure (hp, none)

theorem idealInv_buildL3HeapOrdM (skSeed : BitVec 128) (computeRoot : Bool) :
    IdealInv (fun res => L3HeapInMerkle res.1) (buildL3HeapOrdM skSeed computeRoot) := by
  unfold buildL3HeapOrdM
  refine idealInv_bind (idealInv_buildL3LeavesM skSeed 512 [] (by simp)) (fun lvl0 ⟨hl0, hm0⟩ => ?_)
  refine idealInv_bind (idealInv_buildL3LevelsM 8 0 lvl0 [lvl0] rfl (by simpa using hl0) rfl (fun k hk => by
    have hk0 : k = 0 := by omega
    subst hk0; simpa using And.intro hl0 hm0)) (fun lvls ⟨hlv, hmk⟩ => ?_)
  have hhp : L3HeapInMerkle ⟨lvls⟩ := ⟨hlv, fun k hk => by
    obtain ⟨hkl, hkm⟩ := hmk k hk
    refine ⟨hkl, fun j hj => ?_⟩
    change InMerkle ((lvls.getD k []).getD j 0)
    exact getD_node_pred inMerkle_zero hkm j⟩
  cases computeRoot
  · simp only [Bool.false_eq_true, ↓reduceIte, idealInv_pure]; exact hhp
  · simp only [↓reduceIte]
    exact idealInv_bind (idealInv_true _) (fun _ _ => idealInv_of_pure hhp)

/-! ### 4b. The frozen heap of the 2,822 top search (`L3Heap.freeze`, `PadSpine 3`) -/

theorem padLookup_67 (w : PadSpine 3) (x : Node) : w.lookup 6 7 x = w.path pI0 := by
  unfold PadSpine.lookup
  split
  · rfl
  · rename_i h; exact absurd (by decide) h

theorem padLookup_73 (w : PadSpine 3) (x : Node) : w.lookup 7 3 x = w.path pI1 := by
  unfold PadSpine.lookup
  split
  · rfl
  · rename_i h; exact absurd (by decide) h

theorem padLookup_81 (w : PadSpine 3) (x : Node) : w.lookup 8 1 x = w.path pI2 := by
  unfold PadSpine.lookup
  split
  · rfl
  · rename_i h; exact absurd (by decide) h

theorem padLookup_other (w : PadSpine 3) {k j : Nat} (x : Node)
    (h1 : ¬(k = 6 ∧ j = 7)) (h2 : ¬(k = 7 ∧ j = 3)) (h3 : ¬(k = 8 ∧ j = 1)) :
    w.lookup k j x = x := by
  unfold PadSpine.lookup
  split
  · rename_i h
    exfalso
    obtain ⟨hk1, hk2, hj⟩ := h
    rw [padBase_three] at hk1 hk2
    rw [padJoins_three] at hk2
    have hk : k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hk with rfl | rfl | rfl
    · exact h1 ⟨rfl, hj.trans (by decide)⟩
    · exact h2 ⟨rfl, hj.trans (by decide)⟩
    · exact h3 ⟨rfl, hj.trans (by decide)⟩
  · rfl

theorem L3Heap.freeze_levels_length (hp : L3Heap) (w : PadSpine 3) :
    (hp.freeze w).levels.length = hp.levels.length := by
  simp [L3Heap.freeze]

theorem L3Heap.freeze_level (hp : L3Heap) (w : PadSpine 3) (k : Nat) :
    (hp.freeze w).level k = (hp.level k).mapIdx (w.lookup k) := by
  unfold L3Heap.level L3Heap.freeze
  simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases hp.levels[k]? <;> simp

theorem L3Heap.freeze_level_length (hp : L3Heap) (w : PadSpine 3) (k : Nat) :
    ((hp.freeze w).level k).length = (hp.level k).length := by
  rw [L3Heap.freeze_level]; simp

theorem L3Heap.freeze_getD (hp : L3Heap) (w : PadSpine 3) (k j : Nat) (hj : j < (hp.level k).length) :
    ((hp.freeze w).level k).getD j 0 = w.lookup k j ((hp.level k).getD j 0) := by
  rw [L3Heap.freeze_level]
  simp [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hj]

/-- Every frozen label is the ordinary label except at `(6,7)`, `(7,3)`, `(8,1)`. -/
theorem L3Heap.freeze_getD_eq (hp : L3Heap) (w : PadSpine 3) (k j : Nat) (hj : j < (hp.level k).length) :
    ((hp.freeze w).level k).getD j 0 =
      if k = 6 ∧ j = 7 then w.path pI0
      else if k = 7 ∧ j = 3 then w.path pI1
      else if k = 8 ∧ j = 1 then w.path pI2
      else (hp.level k).getD j 0 := by
  rw [L3Heap.freeze_getD hp w k j hj]
  by_cases h67 : k = 6 ∧ j = 7
  · obtain ⟨rfl, rfl⟩ := h67
    rw [padLookup_67, if_pos (⟨rfl, rfl⟩ : (6 : Nat) = 6 ∧ (7 : Nat) = 7)]
  by_cases h73 : k = 7 ∧ j = 3
  · obtain ⟨rfl, rfl⟩ := h73
    rw [padLookup_73, if_neg (by decide : ¬((7 : Nat) = 6 ∧ (3 : Nat) = 7)),
      if_pos (⟨rfl, rfl⟩ : (7 : Nat) = 7 ∧ (3 : Nat) = 3)]
  by_cases h81 : k = 8 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h81
    rw [padLookup_81, if_neg (by decide : ¬((8 : Nat) = 6 ∧ (1 : Nat) = 7)),
      if_neg (by decide : ¬((8 : Nat) = 7 ∧ (1 : Nat) = 3)),
      if_pos (⟨rfl, rfl⟩ : (8 : Nat) = 8 ∧ (1 : Nat) = 1)]
  rw [if_neg h67, if_neg h73, if_neg h81, padLookup_other w _ h67 h73 h81]

theorem L3HeapInMerkle.freeze {hp : L3Heap} (h : L3HeapInMerkle hp) (w : PadSpine 3)
    (h0 : InMerkle (w.path pI0)) (h1 : InMerkle (w.path pI1)) (h2 : InMerkle (w.path pI2)) :
    L3HeapInMerkle (hp.freeze w) := by
  refine ⟨by rw [L3Heap.freeze_levels_length]; exact h.1, fun k hk => ?_⟩
  obtain ⟨hlen, hm⟩ := h.2 k hk
  refine ⟨by rw [L3Heap.freeze_level_length]; exact hlen, fun j hj => ?_⟩
  rw [L3Heap.freeze_getD_eq hp w k j (by rw [hlen]; exact hj)]
  split_ifs
  · exact h0
  · exact h1
  · exact h2
  · exact hm j hj

theorem inMerkle_xor_small {d : Node} (hd : InMerkle d) {t : Nat} (ht : t < 2 ^ 120) :
    InMerkle (d ^^^ BitVec.ofNat 129 t) := by
  unfold InMerkle MERKLE_RADIX HI_A LO_A at *
  have ht129 : t < 2 ^ 129 := lt_trans ht (by decide)
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht129]
  have hdiv : (d.toNat ^^^ t) / 2 ^ 120 = d.toNat / 2 ^ 120 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor]
    have hlt : t < 2 ^ (i + 120) := lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega))
    have hti : t.testBit (i + 120) = false := by
      first
        | exact Nat.testBit_lt_two_pow hlt
        | exact Nat.testBit_eq_false_of_lt hlt
    rw [hti, Bool.xor_false]
  have hd' : d.toNat / 2 ^ 120 < 136 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hd
  omega

/-- A first-hit spine is in range: the tweaked interval label and both Merkle answers. -/
abbrev PadSpine3InRange (w : PadSpine 3) : Prop :=
  InMerkle (w.path pI0) ∧ InMerkle (w.path pI1) ∧ InMerkle (w.path pI2)

private theorem idealInv_padNonzeroM3 (i : PadInputs 3) (hd : InMerkle (i.basePath pI0)) :
    ∀ fuel t, t + fuel ≤ PAD_TRIALS →
      IdealInv (fun r => match r with | .exhausted => True | .found w => PadSpine3InRange w)
        (padNonzeroM 3 0 i fuel t) := by
  intro fuel; induction fuel with
  | zero => intro t _; rw [padNonzeroM_zero3, idealInv_pure]; trivial
  | succ fuel ih =>
    intro t ht
    rw [padNonzeroM_succ3]
    refine idealInv_bind (idealInv_true _) (fun p _ => ?_)
    split_ifs
    · exact idealInv_of_pure ⟨inMerkle_xor_small hd (by unfold PAD_TRIALS at ht; omega),
        inMerkle_merkleNodeOf p.1, inMerkle_merkleNodeOf p.2⟩
    · exact ih (t + 1) (by omega)

theorem idealInv_searchPadM3 {hp : L3Heap} (h : L3HeapInMerkle hp) :
    IdealInv (fun r => match r with | .exhausted => True | .found w => PadSpine3InRange w)
      (searchPadM 3 0 (l3PadInputs hp)) := by
  have hd : InMerkle ((hp.level 6).getD 7 0) := (h.2 6 (by decide)).2 7 (by decide)
  have hp7 : InMerkle ((hp.level 7).getD 3 0) := (h.2 7 (by decide)).2 3 (by decide)
  rw [searchPadM_eq3]
  split_ifs
  · exact idealInv_of_pure ⟨hd, hp7, h.topRight_inMerkle⟩
  · exact idealInv_padNonzeroM3 _ hd _ _ (by decide)

/-- The 2,822 builder is the ordinary builder followed by the top search and the frozen root. -/
theorem buildL3HeapM_eq_ord (skSeed : BitVec 128) (root : Bool) :
    buildL3HeapM skSeed root = (do
      let res ← buildL3HeapOrdM skSeed false
      match ← searchPadM 3 0 (l3PadInputs res.1) with
      | .exhausted => pure .exhausted
      | .found w =>
          let hp := res.1.freeze w
          let rt ← l3RootM hp root
          pure (.found (hp, rt))) := by
  unfold buildL3HeapM ordinaryL3HeapM buildL3HeapOrdM
  simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, padEnabled_three]
  rfl

/-- Without the root, the machine's ordinary builder is the definition lane's `ordinaryL3HeapM`. -/
theorem buildL3HeapOrdM_false (skSeed : BitVec 128) :
    buildL3HeapOrdM skSeed false = (ordinaryL3HeapM skSeed >>= fun hp => pure (hp, none)) := by
  unfold buildL3HeapOrdM ordinaryL3HeapM
  simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] <;> rfl

theorem idealInv_buildL3HeapM (skSeed : BitVec 128) (root : Bool) :
    IdealInv (fun r => match r with | .exhausted => True | .found res => L3HeapInMerkle res.1)
      (buildL3HeapM skSeed root) := by
  rw [buildL3HeapM_eq_ord]
  refine idealInv_bind (idealInv_buildL3HeapOrdM skSeed false) (fun res hres => ?_)
  refine idealInv_bind (idealInv_searchPadM3 hres) (fun r hr => ?_)
  cases r with
  | exhausted => exact idealInv_of_pure trivial
  | found w =>
    obtain ⟨h0, h1, h2⟩ := hr
    exact idealInv_bind (idealInv_true _) (fun _ _ => idealInv_of_pure (hres.freeze w h0 h1 h2))

/-! ### 5. `idealInv_bgsSignFtsM` -/

private theorem idealInv_bgsGuardChainM_step1 (pos ri ow depth nodeIdx : Nat) :
    ∀ steps start nd, InStep1 nd →
      IdealInv InStep1 (bgsGuardChainM pos ri ow depth nodeIdx start steps nd) := by
  intro steps; induction steps with
  | zero => intro _ _ hnd; rw [bgsGuardChainM, idealInv_pure]; exact hnd
  | succ steps ih =>
    intro start nd _
    rw [bgsGuardChainM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ih (start + 1) _ ?_)
    unfold bgsGuardRed; split_ifs
    · exact inStep1_step1NodeOf ans
    · exact inStep1_of_inChain (inChain_chainNodeOf ans)

private theorem idealInv_bgsGuardChainM_chain (pos ri ow depth nodeIdx : Nat)
    (hnot : ¬ (ri = 11 ∧ depth = 2)) :
    ∀ steps start nd, InChain nd →
      IdealInv InChain (bgsGuardChainM pos ri ow depth nodeIdx start steps nd) := by
  intro steps; induction steps with
  | zero => intro _ _ hnd; rw [bgsGuardChainM, idealInv_pure]; exact hnd
  | succ steps ih =>
    intro start nd _
    rw [bgsGuardChainM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ih (start + 1) _ ?_)
    unfold bgsGuardRed; rw [if_neg (fun h => hnot ⟨h.1, h.2.1⟩)]
    exact inChain_chainNodeOf ans

private theorem idealInv_bgsGuardChainM_chain_end (pos ri ow depth nodeIdx : Nat) :
    ∀ steps start nd, (steps = 0 → InChain nd) → (steps ≥ 1 → start + steps ≥ 2) →
      IdealInv InChain (bgsGuardChainM pos ri ow depth nodeIdx start steps nd) := by
  intro steps; induction steps with
  | zero => intro start nd h0 _; rw [bgsGuardChainM, idealInv_pure]; exact h0 rfl
  | succ steps ih =>
    intro start nd _ hge
    rw [bgsGuardChainM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ?_)
    cases steps with
    | zero =>
      have hs1 : start ≥ 1 := by omega
      simp only [bgsGuardChainM, idealInv_pure, bgsGuardRed]
      rw [if_neg (by omega)]
      exact inChain_chainNodeOf ans
    | succ steps' =>
      exact ih (start + 1) _ (by omega) (by omega)

private theorem idealInv_bgsGuardWithSave_r11 (pos ow lf : Nat) (saveE : Option Nat) (sd : BitVec 128) :
    IdealInv (fun res => InChain res.1 ∧ ∀ g, res.2 = some g → InStep1 g)
      (bgsGuardWithSave pos 11 ow 2 lf (capL 2) saveE (seedNode sd)) := by
  have hc2 : capL 2 = 20 := rfl
  unfold bgsGuardWithSave
  cases saveE with
  | none =>
    refine idealInv_bind (idealInv_bgsGuardChainM_chain_end _ _ _ _ _ (capL 2) 0 _ (fun _ => inChain_seedNode sd) (by rw [hc2]; omega))
      (fun e he => idealInv_of_pure ⟨he, fun _ h => by cases h⟩)
  | some v =>
    by_cases hv : v = 0
    · subst hv
      refine idealInv_bind (idealInv_bgsGuardChainM_chain_end _ _ _ _ _ (capL 2 - 0) 0 _ (fun _ => inChain_seedNode sd) (by rw [hc2]; omega))
        (fun mid hmid => ?_)
      refine idealInv_bind (P := fun e => e = mid) (by simp [bgsGuardChainM]) (fun e he => ?_)
      subst he; exact idealInv_of_pure ⟨hmid, fun g hg => by cases hg; exact inStep1_of_inChain hmid⟩
    · refine idealInv_bind (idealInv_bgsGuardChainM_step1 _ _ _ _ _ _ 0 _ (inStep1_seedNode sd))
        (fun mid hmid => ?_)
      refine idealInv_bind (idealInv_bgsGuardChainM_chain_end _ _ _ _ _ v (capL 2 - v) mid (by omega)
        (fun _ => by rw [hc2]; omega))
        (fun e he => idealInv_of_pure ⟨he, fun g hg => by cases hg; exact hmid⟩)

private theorem idealInv_bgsRound11LeavesM (skSeed : BitVec 128) (pos ow : Nat)
    (act : Option Nat) (d2 : Nat) :
    ∀ rem acc sv, (∀ x ∈ acc, InChain x) → (∀ g, sv = some g → InStep1 g) →
      IdealInv (fun res => (∀ x ∈ res.1, InChain x) ∧ ∀ g, res.2 = some g → InStep1 g)
        (bgsRound11LeavesM skSeed pos ow act d2 rem acc sv) := by
  intro rem; induction rem with
  | zero => intro acc sv hacc hsv; simp only [bgsRound11LeavesM, idealInv_pure, List.mem_reverse]; exact ⟨hacc, hsv⟩
  | succ rem ih =>
    intro acc sv hacc hsv
    rw [bgsRound11LeavesM]
    refine idealInv_bind (idealInv_true _) (fun prf _ => ?_)
    refine idealInv_bind (idealInv_bgsGuardWithSave_r11 pos ow _ _ _) (fun ⟨e0, g0⟩ ⟨he0, hg0⟩ => ?_)
    refine idealInv_bind (idealInv_bgsGuardWithSave_r11 pos ow _ _ _) (fun ⟨e1, g1⟩ ⟨he1, hg1⟩ => ?_)
    refine ih (e1 :: e0 :: acc) _ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'; exact he1
      rcases List.mem_cons.mp hx' with rfl | hx''; exact he0; exact hacc x hx'') (fun g hg => ?_)
    cases h1 : g1 with
    | some v1 => simp [h1] at hg; subst hg; exact hg1 v1 h1
    | none =>
      cases h0 : g0 with
      | some v0 => simp [h1, h0] at hg; subst hg; exact hg0 v0 h0
      | none => simp [h1, h0] at hg; exact hsv g hg

private theorem idealInv_bgsRoundGLLeavesM (pos ri ow : Nat) (nextRoots : List Node) :
    ∀ rem acc, (∀ x ∈ acc, InChain x) →
      IdealInv (fun ls => ∀ x ∈ ls, InChain x) (bgsRoundGLLeavesM pos ri ow nextRoots rem acc) := by
  intro rem; induction rem with
  | zero => intro acc hacc; simp only [bgsRoundGLLeavesM, idealInv_pure, List.mem_reverse]; exact hacc
  | succ rem ih =>
    intro acc hacc; rw [bgsRoundGLLeavesM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ih _ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'; exact inChain_chainNodeOf ans; exact hacc x hx'))

private theorem idealInv_bgsEdgeGuardListM (pos ri ow d cap : Nat) (hnot : ¬ (ri = 11 ∧ d = 2))
    (sibPos : Option Nat) (ed : Nat) :
    ∀ j cur acc sv, (∀ x ∈ cur, InChain x) → (∀ x ∈ acc, InChain x) → (∀ g, sv = some g → InChain g) →
      IdealInv (fun res => (∀ x ∈ res.1, InChain x) ∧ ∀ g, res.2 = some g → InChain g)
        (bgsEdgeGuardListM pos ri ow d cap sibPos ed j cur acc sv) := by
  intro j cur; induction cur generalizing j with
  | nil => intro acc sv _ hacc hsv; simp only [bgsEdgeGuardListM, idealInv_pure, List.mem_reverse]; exact ⟨hacc, hsv⟩
  | cons nd rest ih =>
    intro acc sv hcur hacc hsv
    rw [bgsEdgeGuardListM]
    have hnd : InChain nd := hcur nd (List.mem_cons_self ..)
    have hsave : IdealInv (fun res => InChain res.1 ∧ ∀ g, res.2 = some g → InChain g)
        (bgsGuardWithSave pos ri ow d j cap (if sibPos = some j then some ed else none) nd) := by
      unfold bgsGuardWithSave; split_ifs
      · refine idealInv_bind (idealInv_bgsGuardChainM_chain _ _ _ _ _ hnot _ _ _ hnd) (fun mid hmid => ?_)
        refine idealInv_bind (idealInv_bgsGuardChainM_chain _ _ _ _ _ hnot _ _ _ hmid)
          (fun e he => idealInv_of_pure ⟨he, fun g hg => by cases hg; exact hmid⟩)
      · refine idealInv_bind (idealInv_bgsGuardChainM_chain _ _ _ _ _ hnot _ _ _ hnd)
          (fun e he => idealInv_of_pure ⟨he, fun _ h => by cases h⟩)
    refine idealInv_bind hsave (fun ⟨e, mid⟩ ⟨he, hmid⟩ => ?_)
    refine ih (j + 1) (e :: acc) _ (fun x hx => hcur x (List.mem_cons_of_mem _ hx))
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact he; exact hacc x hx')
      (fun g hg => by
        cases hm : mid with
        | some m => simp [hm] at hg; subst hg; exact hmid m hm
        | none => simp [hm] at hg; exact hsv g hg)

private theorem idealInv_bgsNodeMergeListM (pos ri ow d : Nat) :
    ∀ p cur acc,
      (∀ x ∈ acc, if ri = 0 ∧ d = 0 then InMerkle x else InChain x) →
      IdealInv (fun ls => ∀ x ∈ ls, if ri = 0 ∧ d = 0 then InMerkle x else InChain x)
        (bgsNodeMergeListM pos ri ow d p cur acc) := by
  intro p cur; induction cur using List.twoStepInduction generalizing p with
  | nil => intro acc hacc; simp only [bgsNodeMergeListM, idealInv_pure, List.mem_reverse]; exact hacc
  | singleton _ => intro acc hacc; simp only [bgsNodeMergeListM, idealInv_pure, List.mem_reverse]; exact hacc
  | cons_cons l r rest ih =>
    intro acc hacc; rw [bgsNodeMergeListM]
    refine idealInv_bind (idealInv_true _) (fun mh _ => ih (p + 1) _ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · split_ifs with h0; exact inMerkle_merkleNodeOf mh; exact inChain_chainNodeOf mh
      · exact hacc x hx'))

private theorem idealInv_bgsClimbOwnerM (pos ri ow L : Nat) (hL : ri = 11 → L ≤ 2)
    (act : Option Nat) (digs : List Nat) :
    ∀ rem k cur edges, rem + k = L →
      (∀ x ∈ cur, if ri = 0 ∧ rem = 0 then InMerkle x else InChain x) →
      (∀ x ∈ edges, InChain x) →
      IdealInv (fun res =>
        (∀ x ∈ res.1, if ri = 0 then InMerkle x else InChain x) ∧
        (∀ x ∈ res.2, InChain x))
        (bgsClimbOwnerM pos ri ow L act digs rem k cur edges) := by
  intro rem; induction rem with
  | zero =>
    intro k cur edges _ hcur hedges
    simp only [bgsClimbOwnerM, idealInv_pure]
    exact ⟨fun x hx => by simpa using hcur x hx, hedges⟩
  | succ rem ih =>
    intro k cur edges hrk hcur hedges
    rw [bgsClimbOwnerM]
    have hcurC : ∀ x ∈ cur, InChain x := fun x hx => by
      have h := hcur x hx; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h; exact h
    have hnot : ¬ (ri = 11 ∧ L - 1 - k = 2) := fun ⟨h11, hd⟩ => by have := hL h11; omega
    refine idealInv_bind (idealInv_bgsEdgeGuardListM pos ri ow (L - 1 - k) (bgsRoundCap ri (L - 1 - k)) hnot
      _ _ 0 cur [] none hcurC (by simp) (fun _ h => by cases h)) (fun ⟨edgeOut, saved⟩ ⟨_, hsaved⟩ => ?_)
    refine idealInv_bind (idealInv_bgsNodeMergeListM pos ri ow (L - 1 - k) 0 edgeOut [] (by simp)) (fun nxt hnxt => ?_)
    refine ih (k + 1) nxt (saved.getD 0 :: edges) (by omega) (fun x hx => ?_) (fun x hx => ?_)
    · have h := hnxt x hx
      have hd0 : L - 1 - k = 0 ↔ rem = 0 := by omega
      by_cases hr0 : ri = 0 <;> by_cases hm0 : rem = 0
      · simp only [hr0, hm0, hd0.mpr hm0, and_self, ↓reduceIte] at h ⊢; exact h
      · simp only [hr0, hm0, hd0.not.mpr hm0, and_false, ↓reduceIte] at h ⊢; exact h
      · simp only [hr0, hm0, false_and, ↓reduceIte] at h ⊢; exact h
      · simp only [hr0, hm0, false_and, ↓reduceIte] at h ⊢; exact h
    · rcases List.mem_cons.mp hx with rfl | hx'
      · cases saved with | none => exact inChain_zero | some g => exact hsaved g rfl
      · exact hedges x hx'

private theorem idealInv_bgsBuildOwnerM (skSeed : BitVec 128) (pos ri ow : Nat)
    (nextRoots : List Node) (act : Option Nat) (digs : List Nat) :
    IdealInv (fun res =>
      (if ri = 0 then InMerkle res.1 else InChain res.1) ∧
      (∀ g, res.2.1 = some g → InStep1 g) ∧
      (∀ x ∈ res.2.2, InChain x))
      (bgsBuildOwnerM skSeed pos ri ow nextRoots act digs) := by
  unfold bgsBuildOwnerM; dsimp only
  have hL : ri = 11 → bgsRoundL ri ≤ 2 := fun h => by subst h; decide
  have hLpos : bgsRoundL ri ≥ 1 := by unfold bgsRoundL; split_ifs <;> decide
  have hcont : ∀ (cur : List Node) (outGuard : Option Node),
      (∀ x ∈ cur, InChain x) → (∀ g, outGuard = some g → InStep1 g) →
      IdealInv (fun res =>
        (if ri = 0 then InMerkle res.1 else InChain res.1) ∧
        (∀ g, res.2.1 = some g → InStep1 g) ∧
        (∀ x ∈ res.2.2, InChain x))
        (do let (top, outEdges) ← bgsClimbOwnerM pos ri ow (bgsRoundL ri) act digs (bgsRoundL ri) 0 cur []
            pure (top.getD 0 0, outGuard, outEdges)) := by
    intro cur outGuard hcur hgd
    refine idealInv_bind (idealInv_bgsClimbOwnerM pos ri ow (bgsRoundL ri) hL act digs (bgsRoundL ri) 0 cur []
      (by omega) (fun x hx => by simp only [show bgsRoundL ri ≠ 0 by omega, and_false, ↓reduceIte]; exact hcur x hx) (by simp))
      (fun ⟨top, outEdges⟩ ⟨htop, hedges⟩ => idealInv_of_pure ⟨?_, hgd, hedges⟩)
    split_ifs with hr0
    · exact getD_node_pred inMerkle_zero (fun x hx => by simpa [hr0] using htop x hx) 0
    · exact getD_node_pred inChain_zero (fun x hx => by simpa [hr0] using htop x hx) 0
  by_cases h11 : ri = 11
  · rw [if_pos h11]; subst h11
    exact idealInv_bind (idealInv_bgsRound11LeavesM skSeed pos ow act _ 2 [] none (by simp) (fun _ h => by cases h))
      (fun ⟨cur, og⟩ ⟨hcur, hog⟩ => hcont cur og hcur hog)
  · rw [if_neg h11]; simp only [bind_assoc, pure_bind]
    exact idealInv_bind (idealInv_bgsRoundGLLeavesM pos ri ow nextRoots 16 [] (by simp))
      (fun ls hls => hcont ls none hls (fun _ h => by cases h))

private theorem idealInv_bgsBuildRoundOwnersM (skSeed : BitVec 128) (pos ri nOwners openOwner targetLeaf : Nat)
    (nextRoots : List Node) (digs : List Nat) :
    ∀ rem roots gd eds,
      (∀ x ∈ roots, if ri = 0 then InMerkle x else InChain x) →
      (∀ g, gd = some g → InStep1 g) →
      (∀ x ∈ eds, InChain x) →
      IdealInv (fun res =>
        (∀ x ∈ res.1, if ri = 0 then InMerkle x else InChain x) ∧
        (∀ g, res.2.1 = some g → InStep1 g) ∧
        (∀ x ∈ res.2.2, InChain x))
        (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots digs rem roots gd eds) := by
  intro rem; induction rem with
  | zero => intro roots gd eds hr hgd heds; simp only [bgsBuildRoundOwnersM, idealInv_pure, List.mem_reverse]; exact ⟨hr, hgd, heds⟩
  | succ rem ih =>
    intro roots gd eds hr hgd heds; rw [bgsBuildRoundOwnersM]
    refine idealInv_bind (idealInv_bgsBuildOwnerM skSeed pos ri _ nextRoots _ digs) (fun ⟨rt, owGd, owEds⟩ ⟨hrt, howGd, howEds⟩ => ?_)
    refine ih (rt :: roots) _ _
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hrt; exact hr x hx')
      (fun g hg => by split_ifs at hg; exact howGd g hg; exact hgd g hg)
      (fun x hx => by split_ifs at hx; exact howEds x hx; exact heds x hx)

private theorem idealInv_bgsBuildMiddleRoundsM (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem nextRoots edgesAcc, (∀ x ∈ edgesAcc, InChain x) →
      IdealInv (fun res => ∀ x ∈ res.2, InChain x)
        (bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc) := by
  intro rem; induction rem with
  | zero => intro _ edgesAcc he; rw [bgsBuildMiddleRoundsM, idealInv_pure]; exact he
  | succ rem ih =>
    intro nextRoots edgesAcc he; rw [bgsBuildMiddleRoundsM]
    refine idealInv_bind (idealInv_bgsBuildRoundOwnersM skSeed gd.posNat (rem + 1) 256 _ _ nextRoots _ 256 [] none []
      (by simp) (fun _ h => by cases h) (by simp)) (fun ⟨curRoots, _, eds⟩ ⟨_, _, heds⟩ => ?_)
    exact ih curRoots (eds ++ edgesAcc) (fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2; exact heds x h1; exact he x h2)

private theorem idealInv_bgsMerklePairM (pos k : Nat) :
    ∀ p cur acc, (∀ x ∈ acc, InMerkle x) →
      IdealInv (fun ls => ∀ x ∈ ls, InMerkle x) (bgsMerklePairM pos k p cur acc) := by
  intro p cur; induction cur using List.twoStepInduction generalizing p with
  | nil => intro acc hacc; simp only [bgsMerklePairM, idealInv_pure, List.mem_reverse]; exact hacc
  | singleton _ => intro acc hacc; simp only [bgsMerklePairM, idealInv_pure, List.mem_reverse]; exact hacc
  | cons_cons l r rest ih =>
    intro acc hacc; rw [bgsMerklePairM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ih (p + 1) _ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'; exact inMerkle_merkleNodeOf ans; exact hacc x hx'))

private theorem idealInv_bgsMerkleReduceM (pos : Nat) :
    ∀ rem k idx cur auth, (∀ x ∈ cur, InMerkle x) → (∀ x ∈ auth, InMerkle x) →
      IdealInv (fun res => (∀ x ∈ res.1, InMerkle x) ∧ (∀ x ∈ res.2, InMerkle x))
        (bgsMerkleReduceM pos rem k idx cur auth) := by
  intro rem; induction rem with
  | zero => intro _ _ cur auth hcur hauth; simp only [bgsMerkleReduceM, idealInv_pure, List.mem_reverse]; exact ⟨hcur, hauth⟩
  | succ rem ih =>
    intro k idx cur auth hcur hauth; rw [bgsMerkleReduceM]
    refine idealInv_bind (idealInv_bgsMerklePairM pos k 0 cur [] (by simp)) (fun nxt hnxt => ?_)
    exact ih (k + 1) (idx / 2) nxt (cur.getD (idx ^^^ 1) 0 :: auth) hnxt (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact getD_node_pred inMerkle_zero hcur _
      · exact hauth x hx')

theorem idealInv_bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) :
    IdealInv (fun res =>
      InStep1 res.2.1 ∧ (∀ x ∈ res.2.2.1, InChain x) ∧ (∀ x ∈ res.2.2.2, InMerkle x))
      (bgsSignFtsM skSeed gd) := by
  unfold bgsSignFtsM
  refine idealInv_bind (idealInv_bgsBuildRoundOwnersM skSeed gd.posNat 11 256 _ _ [] _ 256 [] none []
    (by simp) (fun _ h => by cases h) (by simp)) (fun ⟨roots11, gd11, eds11⟩ ⟨_, hgd11, heds11⟩ => ?_)
  refine idealInv_bind (idealInv_bgsBuildMiddleRoundsM skSeed gd 10 roots11 eds11 heds11)
    (fun ⟨roots1, edsMid⟩ hedsMid => ?_)
  refine idealInv_bind (idealInv_bgsBuildRoundOwnersM skSeed gd.posNat 0 16 _ _ roots1 _ 16 [] none []
    (by simp) (fun _ h => by cases h) (by simp)) (fun ⟨roots0, _, eds0⟩ ⟨hroots0, _, heds0⟩ => ?_)
  refine idealInv_bind (idealInv_bgsMerkleReduceM gd.posNat (BGS_U_LOG - 1) 0 gd.uInit.val roots0 []
    (fun x hx => by simpa using hroots0 x hx) (by simp)) (fun ⟨top2, auth3⟩ ⟨htop2, hauth3⟩ => idealInv_of_pure ⟨?_, fun x hx => ?_, fun x hx => ?_⟩)
  · cases gd11 with | none => exact inStep1_zero | some g => exact hgd11 g rfl
  · rcases List.mem_append.mp hx with h1 | h2; exact heds0 x h1; exact hedsMid x h2
  · rcases List.mem_append.mp hx with h1 | h2
    · exact hauth3 x h1
    · simp only [List.mem_singleton] at h2; subst h2; exact getD_node_pred inMerkle_zero htop2 _

end ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv
