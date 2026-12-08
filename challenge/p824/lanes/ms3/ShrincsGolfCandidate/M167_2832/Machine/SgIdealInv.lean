import ShrincsGolfCandidate.M167_2832.Machine.Base
import ShrincsGolfCandidate.M167_2832.Machine.Z1KgFacts

/-!
# `M167_2832` Pure Ideal Invariants & Unconditional Query Boundedness (`SgIdealInv.lean`)

Provides:
1. `IdealInv` (branch-universal postcondition on `OracleComp HashSpec`) + `ExecSim.with_idealInv`.
2. `allQueriesBounded_execute`: EVERY query emitted by `Riscv.execute image steps s` automatically
   satisfies `q.blocks ≤ MEMORY_BYTES / 64`.
3. `L3HeapInMerkle`, `idealInv_buildL3HeapM`, `idealInv_bgsSignFtsM`, `idealInv_signHtLayerM`.
4. `signAttemptParsedM` / `signTryLoopParsed` / `signIdealParsed` (returning `Option ParsedSig`
   before `encodeCompactSig`), `signIdeal_eq_map_parsed`, and `idealInv_signIdealParsed` proving every
   produced `ParsedSig` has an encodable Wide proxy.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Base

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

private theorem idealInv_query_bind {α : Type} (Q : α → Prop) (q : Query)
    (k : HashSpec.Range q → OracleComp HashSpec α) :
    IdealInv Q ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) ↔
      ∀ a, IdealInv Q (k a) := Iff.rfl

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

/-- The machine helper before selection. The flag here asks for the raw root of the ordinary halves. -/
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

/-! ### 4b. The frozen heap of the 2,822 top search (`L3Heap.freeze`, `PadSpine 3`)

`Z1TopSearch` rewrites path reads at `pI0`, `pI1`, and `pI2`. Keep those indices in the shared statements. -/

section SharedHeap
open ShrincsGolfCandidate.M167_2832.Machine.Z1KgFacts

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
    have hti : t.testBit (i + 120) = false := Nat.testBit_lt_two_pow hlt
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
  simp only [Bool.false_eq_true, ↓reduceIte, padEnabled_three, map_eq_bind_pure_comp,
    Function.comp_apply, bind_assoc, pure_bind] <;> rfl

/-- Without the root, the machine's ordinary builder is the definition lane's `ordinaryL3HeapM`. -/
theorem buildL3HeapOrdM_false (skSeed : BitVec 128) :
    buildL3HeapOrdM skSeed false = (ordinaryL3HeapM skSeed >>= fun hp => pure (hp, none)) := by
  unfold buildL3HeapOrdM ordinaryL3HeapM
  simp only [Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind] <;> rfl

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

end SharedHeap

/-! ### Signing views of the top search -/

attribute [local irreducible] buildL3HeapOrdM

theorem PadSpine.lookup_67 (w : PadSpine 3) (x : Node) : w.lookup 6 7 x = (w.path 0) := padLookup_67 w x
theorem PadSpine.lookup_73 (w : PadSpine 3) (x : Node) : w.lookup 7 3 x = (w.path 1) := padLookup_73 w x
theorem PadSpine.lookup_81 (w : PadSpine 3) (x : Node) : w.lookup 8 1 x = (w.path 2) := padLookup_81 w x

theorem PadSpine.lookup_other (w : PadSpine 3) {k j : Nat} (x : Node)
    (h1 : ¬(k = 6 ∧ j = 7)) (h2 : ¬(k = 7 ∧ j = 3)) (h3 : ¬(k = 8 ∧ j = 1)) :
    w.lookup k j x = x := padLookup_other w x h1 h2 h3

/-- Three nodes, in the order in which they feed their parents. -/
def topWitness (t : Nat) (d p y : Node) : PadSpine 3 :=
  ⟨t, fun i => if i.val = 0 then d else if i.val = 1 then p else y⟩

def topInputs (hp : L3Heap) : PadInputs 3 where
  left := hp.topLeft
  basePath := (topWitness 0 ((hp.level 6).getD 7 0) ((hp.level 7).getD 3 0) hp.topRight).path
  sibling := fun i => if i.val = 0 then (hp.level 6).getD 6 0 else (hp.level 7).getD 2 0

def trialPairM (d left6 left7 : Node) (t : Nat) : OracleComp HashSpec (BitVec 256 × BitVec 256) := do
  let a ← hQuery (wireH 3 0 3 6 left6 (d ^^^ BitVec.ofNat 129 t))
  let b ← hQuery (wireH 3 0 1 7 left7 (merkleNodeOf a))
  pure (a,b)

def topTrials (d left6 left7 : Node) (wanted : Nat) :
    Nat → Nat → OracleComp HashSpec (PadResult (PadSpine 3))
  | 0, _ => pure .exhausted
  | fuel+1, t => do
    let p ← trialPairM d left6 left7 t
    if (merkleNodeOf p.2).toNat % 161 = wanted then
      pure (.found (topWitness t (d ^^^ BitVec.ofNat 129 t) (merkleNodeOf p.1) (merkleNodeOf p.2)))
    else topTrials d left6 left7 wanted fuel (t+1)

theorem topTrials_zero (d l6 l7 : Node) (wanted t : Nat) :
    topTrials d l6 l7 wanted 0 t = pure .exhausted := by rw [topTrials]

theorem topTrials_succ (d l6 l7 : Node) (wanted fuel t : Nat) :
    topTrials d l6 l7 wanted (fuel + 1) t = (trialPairM d l6 l7 t >>= fun p =>
      if (merkleNodeOf p.2).toNat % 161 = wanted then
        pure (.found (topWitness t (d ^^^ BitVec.ofNat 129 t) (merkleNodeOf p.1) (merkleNodeOf p.2)))
      else topTrials d l6 l7 wanted fuel (t + 1)) := by rw [topTrials]

attribute [irreducible] topTrials

/-- DEF/SC interface: unfold the generic trial at layer 3 exactly once. No evaluated computations
    or probabilistic hypotheses occur in these equations. -/
structure TopEquations : Prop where
  succ (i : PadInputs 3) (fuel t : Nat) : padNonzeroM 3 0 i (fuel+1) t = (do
    let (a,b) ← trialPairM (i.basePath 0) (i.sibling ⟨0, by decide⟩) (i.sibling ⟨1, by decide⟩) t
    if (merkleNodeOf b).toNat % 161 = i.left.toNat % 161 then
      pure (.found (topWitness t (i.basePath 0 ^^^ BitVec.ofNat 129 t) (merkleNodeOf a) (merkleNodeOf b)))
    else padNonzeroM 3 0 i fuel (t+1))
  baseline (hp : L3Heap) : searchPadM 3 0 (topInputs hp) =
    if hp.topRight.toNat % 161 = hp.topLeft.toNat % 161 then
      pure (.found (topWitness 0 ((hp.level 6).getD 7 0) ((hp.level 7).getD 3 0) hp.topRight))
    else padNonzeroM 3 0 (topInputs hp) (PAD_TRIALS-1) 1

private theorem padNonzero_at_zero (l tree : Nat) (i : PadInputs l) (t : Nat) :
    padNonzeroM l tree i 0 t = pure .exhausted := by rw [padNonzeroM]

theorem topTrials_eq (laws : TopEquations) (i : PadInputs 3) :
    ∀ fuel t, padNonzeroM 3 0 i fuel t =
      topTrials (i.basePath 0) (i.sibling ⟨0, by decide⟩) (i.sibling ⟨1, by decide⟩)
        (i.left.toNat % 161) fuel t := by
  intro fuel; induction fuel with
  | zero =>
    intro t
    rw [padNonzero_at_zero, topTrials_zero]
  | succ n ih =>
    intro t
    rw [laws.succ, topTrials_succ]
    apply congrArg (Bind.bind _); funext ⟨a,b⟩
    dsimp only
    rw [ih (t + 1)]

abbrev TopInRange (w : PadSpine 3) := InMerkle (w.path 0) ∧ InMerkle (w.path 1) ∧ InMerkle (w.path 2)

private theorem idealInv_topTrials (d left6 left7 : Node) (hd : InMerkle d) (wanted : Nat) :
    ∀ fuel t, t + fuel ≤ PAD_TRIALS →
      IdealInv (fun r => match r with | .exhausted => True | .found w => TopInRange w)
        (topTrials d left6 left7 wanted fuel t) := by
  intro fuel; induction fuel with
  | zero => intro t _; rw [topTrials_zero, idealInv_pure]; trivial
  | succ n ih =>
    intro t ht
    rw [topTrials_succ]
    refine idealInv_bind (idealInv_true _) (fun ⟨a,b⟩ _ => ?_)
    dsimp only
    split_ifs
    · exact idealInv_of_pure ⟨inMerkle_xor_small hd (by unfold PAD_TRIALS at ht; omega),
        inMerkle_merkleNodeOf a, inMerkle_merkleNodeOf b⟩
    · exact ih (t+1) (by omega)

theorem idealInv_searchPadTop (laws : TopEquations) {hp : L3Heap} (h : L3HeapInMerkle hp) :
    IdealInv (fun r => match r with | .exhausted => True | .found w => TopInRange w)
      (searchPadM 3 0 (topInputs hp)) := by
  have hd := (h.2 6 (by decide)).2 7 (by decide)
  rw [laws.baseline]; split_ifs
  · exact idealInv_of_pure ⟨hd, (h.2 7 (by decide)).2 3 (by decide), h.topRight_inMerkle⟩
  · rw [topTrials_eq laws]
    exact idealInv_topTrials _ _ _ hd _ _ 1 (by decide)

/-- Fixed-oracle clients use this opaque result as their single case split. -/
def topResult (h : Hash) (hp : L3Heap) : PadResult (PadSpine 3) :=
  evalWithAnswerFn h (searchPadM 3 0 (topInputs hp))

private theorem eval_topPad (h : Hash) (hp : L3Heap) :
    evalWithAnswerFn h (searchPadM 3 0 (topInputs hp)) = topResult h hp := by
  unfold topResult
  rfl

def frozenTop (hp : L3Heap) (w : PadSpine 3) : L3Heap := hp.freeze w

private theorem freeze_eq_frozenTop (hp : L3Heap) (w : PadSpine 3) :
    hp.freeze w = frozenTop hp w := rfl

attribute [irreducible] topResult frozenTop

/-- A fixed-oracle continuation never recomputes the top search when selecting a heap. -/
theorem eval_after_top {α : Type} (h : Hash) (hp : L3Heap) (miss : OracleComp HashSpec α)
    (hit : PadSpine 3 → L3Heap → OracleComp HashSpec α) :
    evalWithAnswerFn h (do
      match ← searchPadM 3 0 (topInputs hp) with
      | .exhausted => miss
      | .found w => hit w (hp.freeze w)) =
    (match topResult h hp with
     | .exhausted => evalWithAnswerFn h miss
     | .found w => evalWithAnswerFn h (hit w (frozenTop hp w))) := by
  rw [evalWithAnswerFn_bind, eval_topPad]
  cases topResult h hp with
  | exhausted => rfl
  | found w => exact congrArg (fun x => evalWithAnswerFn h (hit w x)) (freeze_eq_frozenTop hp w)

def selectedRoot (hp : L3Heap) : (b : Bool) → OracleComp HashSpec (L3RootOutput b)
  | false => pure ()
  | true  => hQuery (wireH 3 0 0 8 hp.topLeft hp.topRight)

/-- DEF interface for the selected builder. The ordinary helper's optional raw-root interface is
    kept separate from the dependent selected-root result. -/
def TopBuildEquation : Prop := ∀ seed root, buildL3HeapM seed root = (do
  let hp ← ordinaryL3HeapM seed
  match ← searchPadM 3 0 (topInputs hp) with
  | .exhausted => pure .exhausted
  | .found w =>
    let frozen := hp.freeze w
    let raw ← selectedRoot frozen root
    pure (.found (frozen, raw)))

theorem buildL3HeapM_eq_ord_of_binding (binding : TopBuildEquation) (seed : BitVec 128) (root : Bool) :
    buildL3HeapM seed root = (do
      let res ← buildL3HeapOrdM seed false
      match ← searchPadM 3 0 (topInputs res.1) with
      | .exhausted => pure .exhausted
      | .found w =>
        let hp := res.1.freeze w
        let raw ← selectedRoot hp root
        pure (.found (hp,raw))) := by
  rw [binding]
  unfold ordinaryL3HeapM buildL3HeapOrdM
  simp only [Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]

theorem idealInv_buildL3HeapM_of_equations (laws : TopEquations) (binding : TopBuildEquation)
    (skSeed : BitVec 128) (computeRoot : Bool) :
    IdealInv (fun r => match r with | .exhausted => True | .found res => L3HeapInMerkle res.1)
      (buildL3HeapM skSeed computeRoot) := by
  rw [buildL3HeapM_eq_ord_of_binding binding]
  refine idealInv_bind (idealInv_buildL3HeapOrdM skSeed false) (fun res hres => ?_)
  refine idealInv_bind (idealInv_searchPadTop laws hres) (fun r hr => ?_)
  cases r with
  | exhausted => exact idealInv_of_pure trivial
  | found w =>
    exact idealInv_bind (idealInv_true _) (fun _ _ => idealInv_of_pure (hres.freeze w hr.1 hr.2.1 hr.2.2))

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

/-! ### 6. `idealInv_signHtLayerM` -/

private theorem wotsValidX_ne_step1Idx {l : Nat} {v : WotsDigits} (hv : wotsValidX l v)
    {c : Nat} (hc : c < htL l) (hne : c ≠ step1Idx l v) : wotsNat v c ≠ htW l - 2 := by
  intro heq
  have h1 := hv.2
  have hc22 : c < 22 := lt_of_lt_of_le hc (htL_le_22 l)
  have hvc : (v ⟨c, hc22⟩).val = htW l - 2 := by simpa [wotsNat, hc22] using heq
  have hfind : ∃ j, (List.range (htL l)).find? (fun i => wotsNat v i == htW l - 2) = some j := by
    cases hf : (List.range (htL l)).find? (fun i => wotsNat v i == htW l - 2) with
    | some j => exact ⟨j, rfl⟩
    | none =>
      have hall := List.find?_eq_none.mp hf c (List.mem_range.mpr hc)
      simp [heq] at hall
  obtain ⟨j, hj⟩ := hfind
  have hj_eq : j = step1Idx l v := by unfold step1Idx; dsimp only; rw [hj]; rfl
  have hj_lt : j < htL l := List.mem_range.mp (List.mem_of_find?_eq_some hj)
  have hj22 : j < 22 := lt_of_lt_of_le hj_lt (htL_le_22 l)
  have hj_val : (v ⟨j, hj22⟩).val = htW l - 2 := by
    have hp := List.find?_some hj; simp only [beq_iff_eq, wotsNat, hj22, ↓reduceDIte] at hp; exact hp
  have hneF : (⟨c, hc22⟩ : Fin 22) ≠ ⟨j, hj22⟩ := fun h => hne (by rw [← hj_eq]; exact congrArg Fin.val h)
  have hge2 : 2 ≤ wotsStep1Count l v := by
    unfold wotsStep1Count
    have hsub : ({⟨c, hc22⟩, ⟨j, hj22⟩} : Finset (Fin 22)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin 22 => if i.val < htL l ∧ (v i).val = htW l - 2 then 1 else 0) hsub
    rw [Finset.sum_pair hneF] at hle
    simp only [hc, hvc, hj_lt, hj_val, and_self, ↓reduceIte] at hle
    exact hle
  omega

private theorem idealInv_htChainM_step1 (layer tree lf ch : Nat) :
    ∀ steps start nd, InStep1 nd → IdealInv InStep1 (htChainM layer tree lf ch start steps nd) := by
  intro steps; induction steps with
  | zero => intro _ _ h; rw [htChainM, idealInv_pure]; exact h
  | succ steps ih =>
    intro start nd _; rw [htChainM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ih (start + 1) _ ?_)
    unfold chainRed; split_ifs
    · exact inStep1_step1NodeOf ans
    · exact inStep1_of_inChain (inChain_chainNodeOf ans)

private theorem idealInv_htChainM_chain (layer tree lf ch : Nat) :
    ∀ steps start nd, (steps = 0 → InChain nd) → (steps ≥ 1 → start + steps ≥ 2) →
      IdealInv InChain (htChainM layer tree lf ch start steps nd) := by
  intro steps; induction steps with
  | zero => intro _ _ h0 _; rw [htChainM, idealInv_pure]; exact h0 rfl
  | succ steps ih =>
    intro start nd _ hge; rw [htChainM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ?_)
    cases steps with
    | zero =>
      simp only [htChainM, idealInv_pure, chainRed]
      rw [if_neg (by omega)]; exact inChain_chainNodeOf ans
    | succ steps' => exact ih (start + 1) _ (by omega) (by omega)

private theorem idealInv_htChainM_pref (layer tree lf ch : Nat) (wdigs : WotsDigits)
    (hv : wotsValidX layer wdigs) (hch : ch < htL layer) (sd : BitVec 128) :
    IdealInv (fun m => InStep1 m ∧ (ch ≠ step1Idx layer wdigs → InChain m))
      (htChainM layer tree lf ch 0 (htW layer - 1 - wotsNat wdigs ch) (seedNode sd)) := by
  by_cases hne : ch = step1Idx layer wdigs
  · exact idealInv_mono (fun m hm => ⟨hm, fun h => absurd hne h⟩)
      (idealInv_htChainM_step1 _ _ _ _ _ 0 _ (inStep1_seedNode sd))
  · have hnd := wotsValidX_ne_step1Idx hv hch hne
    have hltW : wotsNat wdigs ch < htW layer := by
      have hc22 : ch < 22 := lt_of_lt_of_le hch (htL_le_22 layer)
      simpa [wotsNat, hc22] using hv.1.1 ⟨ch, hc22⟩
    have hpreNe1 : htW layer - 1 - wotsNat wdigs ch ≠ 1 := by omega
    exact idealInv_mono (fun m hm => ⟨inStep1_of_inChain hm, fun _ => hm⟩)
      (idealInv_htChainM_chain _ _ _ _ _ 0 _ (fun _ => inChain_seedNode sd) (fun h1 => by omega))

private theorem cons_mids_inv (layer : Nat) (wdigs : WotsDigits) (xs : List Node) (m : Node)
    (hxs : ∀ c < xs.length, InStep1 (xs.reverse.getD c 0) ∧ (c ≠ step1Idx layer wdigs → InChain (xs.reverse.getD c 0)))
    (hm : InStep1 m ∧ (xs.length ≠ step1Idx layer wdigs → InChain m)) :
    ∀ c < (m :: xs).length, InStep1 ((m :: xs).reverse.getD c 0) ∧ (c ≠ step1Idx layer wdigs → InChain ((m :: xs).reverse.getD c 0)) := by
  intro c hc; rw [List.reverse_cons]
  by_cases hlt : c < xs.length
  · have hltR : c < xs.reverse.length := by simpa using hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltR, ← List.getD_eq_getElem?_getD]
    exact hxs c hlt
  · have hceq : c = xs.length := by simp only [List.length_cons] at hc; omega
    subst hceq
    have hlenR : xs.reverse.length = xs.length := List.length_reverse
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenR, Nat.sub_self]
    exact hm

private theorem idealInv_htLeafPairsM_some (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (wdigs : WotsDigits) (hv : wotsValidX layer wdigs) (hnP : 2 * nPairs ≥ htL layer) :
    ∀ rem endsAcc midsAcc, rem ≤ nPairs →
      midsAcc.length = min (2 * (nPairs - rem)) (htL layer) →
      (∀ c < midsAcc.length, InStep1 (midsAcc.reverse.getD c 0) ∧
        (c ≠ step1Idx layer wdigs → InChain (midsAcc.reverse.getD c 0))) →
      IdealInv (fun res => res.2.length = htL layer ∧
        ∀ c < htL layer, InStep1 (res.2.getD c 0) ∧ (c ≠ step1Idx layer wdigs → InChain (res.2.getD c 0)))
        (htLeafPairsM skSeed layer tree lf nPairs (some wdigs) rem endsAcc midsAcc) := by
  intro rem; induction rem with
  | zero =>
    intro endsAcc midsAcc _ hlen hinv
    have hl : midsAcc.length = htL layer := by omega
    simp only [htLeafPairsM, idealInv_pure, List.length_reverse]
    exact ⟨hl, fun c hc => hinv c (by omega)⟩
  | succ rem ih =>
    intro endsAcc midsAcc hrem hlen hinv
    rw [htLeafPairsM]
    refine idealInv_bind (idealInv_true _) (fun prf _ => ?_)
    dsimp only
    set pair := nPairs - (rem + 1)
    set c0 := 2 * pair
    set c1 := 2 * pair + 1
    have hnext : 2 * (nPairs - rem) = c0 + 2 := by dsimp only [c0, pair]; omega
    by_cases hc0 : c0 < htL layer
    · have hl0 : midsAcc.length = c0 := by dsimp only [c0, pair] at *; omega
      simp only [hc0, ↓reduceIte]
      unfold htLeafOneChainM; dsimp only; simp only [bind_assoc, pure_bind]
      refine idealInv_bind (idealInv_htChainM_pref layer tree lf c0 wdigs hv hc0 _) (fun m0 ⟨hm0s, hm0c⟩ => ?_)
      refine idealInv_bind (idealInv_true _) (fun e0 _ => ?_)
      have hinv1 := cons_mids_inv layer wdigs midsAcc m0 hinv (by rw [hl0]; exact ⟨hm0s, hm0c⟩)
      by_cases hc1 : c1 < htL layer
      · have hl1 : (m0 :: midsAcc).length = c1 := by simp [hl0, c1, c0]
        simp only [hc1, ↓reduceIte, bind_assoc, pure_bind]
        refine idealInv_bind (idealInv_htChainM_pref layer tree lf c1 wdigs hv hc1 _) (fun m1 ⟨hm1s, hm1c⟩ => ?_)
        refine idealInv_bind (idealInv_true _) (fun e1 _ => ?_)
        exact ih _ (m1 :: m0 :: midsAcc) (by omega) (by simp only [List.length_cons, hl0, hnext]; omega)
          (cons_mids_inv layer wdigs (m0 :: midsAcc) m1 hinv1 (by rw [hl1]; exact ⟨hm1s, hm1c⟩))
      · simp only [hc1, ↓reduceIte, pure_bind]
        exact ih _ (m0 :: midsAcc) (by omega) (by simp only [List.length_cons, hl0, hnext]; dsimp only [c1, c0] at *; omega) hinv1
    · have hc1 : ¬ (c1 < htL layer) := by dsimp only [c1, c0] at *; omega
      simp only [hc0, hc1, ↓reduceIte, pure_bind]
      exact ih _ midsAcc (by omega) (by dsimp only [c0, pair] at *; omega) hinv

private theorem idealInv_htLeafSkipPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (wdigs : WotsDigits) (hv : wotsValidX layer wdigs) (hnP : 2 * nPairs ≥ htL layer) :
    ∀ rem midsAcc, rem ≤ nPairs →
      midsAcc.length = min (2 * (nPairs - rem)) (htL layer) →
      (∀ c < midsAcc.length, InStep1 (midsAcc.reverse.getD c 0) ∧
        (c ≠ step1Idx layer wdigs → InChain (midsAcc.reverse.getD c 0))) →
      IdealInv (fun ls => ls.length = htL layer ∧
        ∀ c < htL layer, InStep1 (ls.getD c 0) ∧ (c ≠ step1Idx layer wdigs → InChain (ls.getD c 0)))
        (htLeafSkipPairsM skSeed layer tree lf nPairs wdigs rem midsAcc) := by
  intro rem; induction rem with
  | zero =>
    intro midsAcc _ hlen hinv
    have hl : midsAcc.length = htL layer := by omega
    simp only [htLeafSkipPairsM, idealInv_pure, List.length_reverse]
    exact ⟨hl, fun c hc => hinv c (by omega)⟩
  | succ rem ih =>
    intro midsAcc hrem hlen hinv; rw [htLeafSkipPairsM]
    refine idealInv_bind (idealInv_true _) (fun prf _ => ?_)
    dsimp only
    set pair := nPairs - (rem + 1)
    set c0 := 2 * pair
    set c1 := 2 * pair + 1
    have hnext : 2 * (nPairs - rem) = c0 + 2 := by dsimp only [c0, pair]; omega
    by_cases hc0 : c0 < htL layer
    · have hl0 : midsAcc.length = c0 := by dsimp only [c0, pair] at *; omega
      simp only [hc0, ↓reduceIte, bind_assoc, pure_bind]
      refine idealInv_bind (idealInv_htChainM_pref layer tree lf c0 wdigs hv hc0 _) (fun m0 ⟨hm0s, hm0c⟩ => ?_)
      have hinv1 := cons_mids_inv layer wdigs midsAcc m0 hinv (by rw [hl0]; exact ⟨hm0s, hm0c⟩)
      by_cases hc1 : c1 < htL layer
      · have hl1 : (m0 :: midsAcc).length = c1 := by simp [hl0, c1, c0]
        simp only [hc1, ↓reduceIte, bind_assoc, pure_bind]
        refine idealInv_bind (idealInv_htChainM_pref layer tree lf c1 wdigs hv hc1 _) (fun m1 ⟨hm1s, hm1c⟩ => ?_)
        exact ih (m1 :: m0 :: midsAcc) (by omega) (by simp only [List.length_cons, hl0, hnext]; omega)
          (cons_mids_inv layer wdigs (m0 :: midsAcc) m1 hinv1 (by rw [hl1]; exact ⟨hm1s, hm1c⟩))
      · simp only [hc1, ↓reduceIte, pure_bind]
        exact ih (m0 :: midsAcc) (by omega) (by simp only [List.length_cons, hl0, hnext]; dsimp only [c1, c0] at *; omega) hinv1
    · have hc1 : ¬ (c1 < htL layer) := by dsimp only [c1, c0] at *; omega
      simp only [hc0, hc1, ↓reduceIte, pure_bind]
      exact ih midsAcc (by omega) (by dsimp only [c0, pair] at *; omega) hinv

private theorem idealInv_htSubtreeM (skSeed : BitVec 128) (layer tree targetLf : Nat)
    (wdigs : WotsDigits) (hv : wotsValidX layer wdigs) (precompSib : Nat) (precompNode : Node)
    (hpre : InMerkle precompNode) :
    ∀ h base,
      IdealInv (fun res =>
        InMerkle res.1 ∧
        (∀ x ∈ res.2.1, InMerkle x) ∧
        (∀ chs, res.2.2 = some chs →
          chs.length = htL layer ∧
          ∀ c < htL layer, InStep1 (chs.getD c 0) ∧ (c ≠ step1Idx layer wdigs → InChain (chs.getD c 0))))
        (htSubtreeM skSeed layer tree targetLf wdigs precompSib precompNode h base) := by
  intro h; induction h with
  | zero =>
    intro base; rw [htSubtreeM]
    split_ifs
    · exact idealInv_of_pure ⟨hpre, by simp, fun _ h => by cases h⟩
    · unfold htLeafM; dsimp only; simp only [bind_assoc]
      refine idealInv_bind (idealInv_htLeafPairsM_some skSeed layer tree base ((htL layer + 1) / 2) wdigs hv (by omega)
        ((htL layer + 1) / 2) [] [] le_rfl (by simp) (by simp)) (fun ⟨_, mids⟩ ⟨hml, hmi⟩ => ?_)
      refine idealInv_bind (idealInv_true _) (fun raw _ => ?_)
      simp only [pure_bind, idealInv_pure]
      exact ⟨inMerkle_merkleNodeOf raw, by simp, fun chs hc => by cases hc; exact ⟨hml, hmi⟩⟩
    · exact idealInv_bind (idealInv_true _) (fun ⟨raw, _⟩ _ => idealInv_of_pure ⟨inMerkle_merkleNodeOf raw, by simp, fun _ h => by cases h⟩)
    · exact idealInv_bind (idealInv_true _) (fun raw _ => idealInv_of_pure ⟨inMerkle_merkleNodeOf raw, by simp, fun _ h => by cases h⟩)
  | succ h ih =>
    intro base; rw [htSubtreeM]
    refine idealInv_bind (ih base) (fun ⟨lNd, lAuth, lCh⟩ ⟨hlM, hlA, hlC⟩ => ?_)
    refine idealInv_bind (ih (base + 2 ^ h)) (fun ⟨rNd, rAuth, rCh⟩ ⟨hrM, hrA, hrC⟩ => ?_)
    refine idealInv_bind (idealInv_true _) (fun raw _ => ?_)
    split_ifs
    · exact idealInv_of_pure ⟨inMerkle_merkleNodeOf raw, fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2; exact hlA x h1
        simp only [List.mem_singleton] at h2; subst h2; exact hrM, hlC⟩
    · exact idealInv_of_pure ⟨inMerkle_merkleNodeOf raw, fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2; exact hrA x h1
        simp only [List.mem_singleton] at h2; subst h2; exact hlM, hrC⟩
    · exact idealInv_of_pure ⟨inMerkle_merkleNodeOf raw, by simp, fun _ h => by cases h⟩

private theorem idealInv_searchLoop {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (P : β → Prop) (hdec : ∀ ans v, decode ans = some v → P v) :
    ∀ fuel ctr,
      IdealInv (fun res => ∀ c v, res = some (c, v) → c < ctr + fuel ∧ P v)
        (searchLoop inputs decode fuel ctr) := by
  intro fuel; induction fuel with
  | zero => intro ctr; simp [searchLoop]
  | succ fuel ih =>
    intro ctr; rw [searchLoop]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ?_)
    cases hd : decode ans with
    | some v =>
      simp only [idealInv_pure]
      intro c v' h; cases h; exact ⟨by omega, hdec ans v hd⟩
    | none =>
      exact idealInv_mono (fun res hr c v h => by obtain ⟨hlt, hp⟩ := hr c v h; exact ⟨by omega, hp⟩) (ih (ctr + 1))

private theorem splitStep1Chain_inv (ly : Nat) (wdigs : WotsDigits) (chs : List Node)
    (hinv : ∀ c < chs.length, InStep1 (chs.getD c 0) ∧ (c ≠ step1Idx ly wdigs → InChain (chs.getD c 0))) :
    InStep1 (splitStep1Chain ly wdigs chs).1 ∧ ∀ x ∈ (splitStep1Chain ly wdigs chs).2, InChain x := by
  unfold splitStep1Chain; dsimp only
  refine ⟨?_, ?_⟩
  · by_cases hlt : step1Idx ly wdigs < chs.length
    · exact (hinv _ hlt).1
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hlt), Option.getD_none]
      exact inStep1_zero
  · intro x hx
    simp only [List.mem_filterMap] at hx
    rcases hx with ⟨⟨nd, c⟩, hzip, hfilt⟩
    have hget : chs[c]? = some nd := (List.mem_zipIdx_iff_getElem? (l := chs)).mp hzip
    split_ifs at hfilt with hce
    cases hfilt
    have hclt : c < chs.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget; cases hget
    have hnd : chs.getD c 0 = nd := by simp [List.getD_eq_getElem?_getD, hget]
    rw [← hnd]
    exact (hinv c hclt).2 hce

/-- Lookup by (height, node index), never by base leaf. Missing keys default to zero just as
    ordinary heap getD does; the capture correctness theorem supplies all searched keys. -/
def captureAt (key : Nat × Nat) : Captures → Node
  | [] => 0
  | (k,x) :: xs => if k = key then x else captureAt key xs

private theorem captureAt_range (key : Nat × Nat) (xs : Captures) (h : ∀ p ∈ xs, InMerkle p.2) :
    InMerkle (captureAt key xs) := by
  induction xs with
  | nil => exact inMerkle_zero
  | cons p xs ih =>
    rcases p with ⟨k,x⟩
    rw [captureAt]
    by_cases hit : k = key
    · rw [if_pos hit]
      exact h (k, x) (List.mem_cons_self ..)
    · rw [if_neg hit]
      exact ih (fun p hp => h p (List.mem_cons_of_mem (k, x) hp))

def capturedInputs (l : Nat) (left : Node) (xs : Captures) : PadInputs l where
  left := left
  basePath := fun j =>
    let k := padBase l + j.val
    captureAt (k,2^(htHeight l-k)-1) xs
  sibling := fun j =>
    let k := padBase l + j.val
    captureAt (k,2^(htHeight l-k)-2) xs

def selectedAuth (l lf : Nat) (w : PadSpine l) (auth : List Node) : List Node :=
  auth.mapIdx (fun k x => w.lookup k ((lf / 2^k) ^^^ 1) x)

private theorem selectedAuth_range (l lf : Nat) (w : PadSpine l) (auth : List Node)
    (hw : ∀ j, InMerkle (w.path j)) (ha : ∀ x ∈ auth, InMerkle x) :
    ∀ x ∈ selectedAuth l lf w auth, InMerkle x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have ha' : i < auth.length := by simpa [selectedAuth] using hi
  simp only [selectedAuth, List.getElem_mapIdx]
  unfold Scheme.PadSpine.lookup
  split_ifs <;> first | exact hw _ | exact ha _ (List.getElem_mem ha')

def selectLowerM (ly tree lf : Nat) (lTop rTop : Node) (auth : List Node) (xs : Captures) :
    OracleComp HashSpec (PadResult (Node × List Node)) := do
  if padEnabled ly then
    match ← searchPadM ly tree (capturedInputs ly lTop xs) with
    | .exhausted => pure .exhausted
    | .found w => pure (.found (w.path ⟨padJoins ly, by omega⟩, selectedAuth ly lf w auth))
  else pure (.found (rTop, auth))

/-- The shared continuation after the authentication node is known. -/
def layerAfterAuth (skSeed : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (ly : Nat)
    (left right a : Node) :
    OracleComp HashSpec (PadResult (Option HtOut)) := do
  let tree := htTree ly gd.posNat
  let lf := gd.htLeafAt ly
  let sib := lf ^^^ 1
  let (a0, target) := auth0Strip ly a
  match ← searchLoop (fun c => wireHWots ly tree lf c left right) (decodeHWotsTarget ly target) (htMaxCtr ly) 0 with
  | none => pure (.found none)
  | some (ctr, ds) =>
    if ly < 3 then do
      let h := htHeight ly - 1
      let half := 2 ^ h
      let ((l, la, lc), ls) ← htSubtreeCapM skSeed ly tree lf ds sib a h 0
      let ((r, ra, rc), rs) ← htSubtreeCapM skSeed ly tree lf ds sib a h half
      let auth := (if lf < half then la else ra) ++ [if lf < half then r else l]
      match ← selectLowerM ly tree lf l r auth (ls ++ rs) with
      | .exhausted => pure .exhausted
      | .found (y,path) =>
        let (s1,chs) := splitStep1Chain ly ds ((if lf < half then lc else rc).getD [])
        pure (.found (some (ctr,a0,s1,chs,path.drop 1,l,y)))
    else do
      let ch ← htLeafSkipM skSeed 3 0 lf ds
      let (s1,chs) := splitStep1Chain 3 ds ch
      pure (.found (some (ctr,a0,s1,chs,hp.authMid lf,0,0)))

/-- A program equality is required here: equality of evaluations for a fixed oracle would not
    suffice to transport the query-by-query simulation. -/
def layerView (skSeed : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (ly : Nat) (left right : Node) :
    OracleComp HashSpec (PadResult (Option HtOut)) := do
  let lf := gd.htLeafAt ly
  let a ← if ly = 3 then pure (hp.auth0 lf) else do
    let (raw, _) ← htLeafM skSeed ly (htTree ly gd.posNat) (lf ^^^ 1) none
    pure (merkleNodeOf raw)
  layerAfterAuth skSeed hp gd ly left right a

/-- Additional, purely ideal, DEF/SC interfaces. None asserts the signer outcome. -/
structure LayerEquations : Prop where
  factor (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (ly : Nat) (left right : Node) : ly < 4 →
    signHtLayerM s hp gd ly left right = layerView s hp gd ly left right
  projection (s : BitVec 128) (l u f : Nat) (ds : WotsDigits) (sib : Nat) (a : Node) (h base : Nat) :
    Prod.fst <$> htSubtreeCapM s l u f ds sib a h base = htSubtreeM s l u f ds sib a h base
  captured (s : BitVec 128) (l u f : Nat) (ds : WotsDigits) (sib : Nat) (a : Node) (h base : Nat) (ha : InMerkle a) :
    IdealInv (fun out => ∀ p ∈ out.2, InMerkle p.2) (htSubtreeCapM s l u f ds sib a h base)
  path (l u : Nat) (i : PadInputs l) (hd : ∀ j, InMerkle (i.basePath j)) :
    IdealInv (fun r => match r with | .exhausted => True | .found w => ∀ j, InMerkle (w.path j))
      (searchPadM l u i)

private theorem idealInv_map_iff {α β : Type} (f : α → β) (Q : β → Prop) (p : OracleComp HashSpec α) :
    IdealInv Q (f <$> p) ↔ IdealInv (fun x => Q (f x)) p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp only [map_pure, idealInv_pure]
  | query_bind q k ih =>
    rw [map_bind, idealInv_query_bind Q q, idealInv_query_bind (fun x => Q (f x)) q]
    exact forall_congr' ih

private theorem idealInv_and {α : Type} {P Q : α → Prop} (p : OracleComp HashSpec α)
    (hp : IdealInv P p) (hq : IdealInv Q p) : IdealInv (fun x => P x ∧ Q x) p := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    exact (idealInv_pure _ _).mpr ⟨(idealInv_pure P x).mp hp, (idealInv_pure Q x).mp hq⟩
  | query_bind q k ih =>
    apply (idealInv_query_bind _ q k).mpr
    intro a
    exact ih a ((idealInv_query_bind P q k).mp hp a) ((idealInv_query_bind Q q k).mp hq a)

private theorem idealInv_cap (laws : LayerEquations) (s : BitVec 128) (l u f : Nat) (ds : WotsDigits) (hv : wotsValidX l ds)
    (sib : Nat) (a : Node) (ha : InMerkle a) (h base : Nat) :
    IdealInv (fun out =>
      (InMerkle out.1.1 ∧ (∀ x ∈ out.1.2.1, InMerkle x) ∧
        (∀ cs, out.1.2.2 = some cs → cs.length = htL l ∧
          ∀ c < htL l, InStep1 (cs.getD c 0) ∧ (c ≠ step1Idx l ds → InChain (cs.getD c 0)))) ∧
      ∀ p ∈ out.2, InMerkle p.2) (htSubtreeCapM s l u f ds sib a h base) := by
  have h1 := idealInv_htSubtreeM s l u f ds hv sib a ha h base
  rw [← laws.projection] at h1
  exact idealInv_and _ ((idealInv_map_iff _ _ _).mp h1) (laws.captured s l u f ds sib a h base ha)

private theorem idealInv_selectLowerM (laws : LayerEquations) (l u f : Nat) (left right : Node)
    (auth : List Node) (xs : Captures) (hr : InMerkle right)
    (ha : ∀ x ∈ auth, InMerkle x) (hx : ∀ p ∈ xs, InMerkle p.2) :
    IdealInv (fun r => match r with | .exhausted => True
                                    | .found p => InMerkle p.1 ∧ ∀ x ∈ p.2, InMerkle x)
      (selectLowerM l u f left right auth xs) := by
  unfold selectLowerM
  split_ifs
  · refine idealInv_bind (laws.path l u _ (fun j => captureAt_range _ _ hx)) (fun res hw => ?_)
    cases res with
    | exhausted => exact idealInv_of_pure trivial
    | found w => exact idealInv_of_pure ⟨hw _, selectedAuth_range _ _ w auth hw ha⟩
  · exact idealInv_of_pure ⟨hr,ha⟩

theorem idealInv_signHtLayerM (laws : LayerEquations) (skSeed : BitVec 128) (l3Heap : L3Heap) (hl3 : L3HeapInMerkle l3Heap)
    (gd : GoodDigest) (ly : Nat) (hly : ly < 4) (curLeft curRight : Node) :
    IdealInv (fun res =>
      ∀ r a0 s1 chs mks lN rN, res = .found (some (r, a0, s1, chs, mks, lN, rN)) →
        r < htMaxCtr ly ∧ a0 < htAuth0HiRadix ly * 2 ^ 104 ∧
        InStep1 s1 ∧ (∀ x ∈ chs, InChain x) ∧ (∀ x ∈ mks, InMerkle x))
      (signHtLayerM skSeed l3Heap gd ly curLeft curRight) := by
  rw [laws.factor _ _ _ _ _ _ hly]; unfold layerView; dsimp only
  have hlf3 : gd.htLeafAt 3 < 512 := lt_trans gd.lf3.isLt (by decide)
  have hcont : ∀ auth0 : Node, InMerkle auth0 →
      IdealInv (fun (res : PadResult (Option HtOut)) =>
        ∀ r a0 s1 chs mks lN rN, res = .found (some (r, a0, s1, chs, mks, lN, rN)) →
          r < htMaxCtr ly ∧ a0 < htAuth0HiRadix ly * 2 ^ 104 ∧
          InStep1 s1 ∧ (∀ x ∈ chs, InChain x) ∧ (∀ x ∈ mks, InMerkle x))
        (layerAfterAuth skSeed l3Heap gd ly curLeft curRight auth0) := by
    intro auth0 hauth0
    unfold layerAfterAuth
    dsimp only
    have ha0Lt : (auth0Strip ly auth0).1 < htAuth0HiRadix ly * 2 ^ 104 := auth0Strip_rem_lt hly hauth0
    refine idealInv_bind (idealInv_searchLoop _ (decodeHWotsTarget ly (auth0Strip ly auth0).2) (wotsValidX ly)
      (fun ans v h => ((decodeHWotsCarry_some_iff ly ans v _).mp ((decodeHWotsTarget_some_iff ly _ ans v).mp h)).1)
      (htMaxCtr ly) 0) (fun found hfound => ?_)
    cases found with
    | none => exact idealInv_of_pure (fun _ _ _ _ _ _ _ h => by cases h)
    | some p =>
      rcases p with ⟨ctr, wdigs⟩
      obtain ⟨hctr, hv⟩ := hfound ctr wdigs rfl
      have hctr' : ctr < htMaxCtr ly := by omega
      -- Reduce the continuation's match on `some (ctr, wdigs)` before choosing the layer.
      dsimp only
      by_cases hlt3 : ly < 3
      · rw [if_pos hlt3]
        refine idealInv_bind (idealInv_cap laws skSeed ly _ _ wdigs hv _ auth0 hauth0 _ 0)
          (fun ⟨⟨lTop, lAuth, lCh⟩, ls⟩ ⟨⟨hlM, hlA, hlC⟩, hls⟩ => ?_)
        refine idealInv_bind (idealInv_cap laws skSeed ly _ _ wdigs hv _ auth0 hauth0 _ _)
          (fun ⟨⟨rTop, rAuth, rCh⟩, rs⟩ ⟨⟨hrM, hrA, hrC⟩, hrs⟩ => ?_)
        have hchsInv : ∀ c < ((if gd.htLeafAt ly < 2 ^ (htHeight ly - 1) then lCh else rCh).getD []).length,
            InStep1 (((if gd.htLeafAt ly < 2 ^ (htHeight ly - 1) then lCh else rCh).getD []).getD c 0) ∧
            (c ≠ step1Idx ly wdigs → InChain (((if gd.htLeafAt ly < 2 ^ (htHeight ly - 1) then lCh else rCh).getD []).getD c 0)) := by
          split_ifs
          · cases lCh with
            | none => intro c hc; exact (Nat.not_lt_zero c hc).elim
            | some cs =>
              obtain ⟨hll, hli⟩ := hlC cs rfl
              intro c hc
              have hc' : c < cs.length := hc
              exact hli c (hll ▸ hc')
          · cases rCh with
            | none => intro c hc; exact (Nat.not_lt_zero c hc).elim
            | some cs =>
              obtain ⟨hrl, hri⟩ := hrC cs rfl
              intro c hc
              have hc' : c < cs.length := hc
              exact hri c (hrl ▸ hc')
        have hsp := splitStep1Chain_inv ly wdigs _ hchsInv
        refine idealInv_bind (idealInv_selectLowerM laws _ _ _ _ _ _ (ls ++ rs) hrM ?_ ?_) (fun res hr => ?_)
        · intro x hx
          rcases List.mem_append.mp hx with h | h
          · split_ifs at h; exact hlA x h; exact hrA x h
          · simp only [List.mem_singleton] at h; subst h; split_ifs; exact hrM; exact hlM
        · intro p hp; rcases List.mem_append.mp hp with h | h; exact hls p h; exact hrs p h
        · cases res with
          | exhausted => exact idealInv_of_pure (fun _ _ _ _ _ _ _ e => by cases e)
          | found pair =>
            rcases pair with ⟨y,path⟩
            apply idealInv_of_pure; intro r a0 s1 chs mks lN rN heq; cases heq
            exact ⟨hctr',ha0Lt,hsp.1,hsp.2,fun x hx => hr.2 x (List.mem_of_mem_drop hx)⟩
      · rw [if_neg hlt3]
        have hly3 : ly = 3 := by omega
        subst hly3
        unfold htLeafSkipM
        refine idealInv_bind (idealInv_htLeafSkipPairsM skSeed 3 0 _ ((htL 3 + 1) / 2) wdigs hv (by omega)
          ((htL 3 + 1) / 2) [] le_rfl (by simp) (by simp)) (fun layerChs ⟨hcl, hci⟩ => ?_)
        apply idealInv_of_pure
        intro r a0 s1 chs mks lN rN heq; cases heq
        have hsp := splitStep1Chain_inv 3 wdigs layerChs (fun c hc => hci c (by omega))
        exact ⟨hctr', ha0Lt, hsp.1, hsp.2, (hl3.authMid_inMerkle _ hlf3).2⟩
  by_cases hly3 : ly = 3
  · simp only [if_pos hly3, pure_bind]
    have hf : gd.htLeafAt ly < 512 := by simpa only [hly3] using hlf3
    exact hcont _ (hl3.auth0_inMerkle _ hf)
  · rw [if_neg hly3]; simp only [bind_assoc, pure_bind]
    exact idealInv_bind (idealInv_true _) (fun ⟨raw, _⟩ _ => hcont (merkleNodeOf raw) (inMerkle_merkleNodeOf raw))

def signAttemptParsedM (skSeed : BitVec 128) (l3Heap : L3Heap) (r : RVal) (gd : GoodDigest) :
    OracleComp HashSpec (PadResult (Sum Nat ParsedSig)) := do
  let topSib := l3Heap.topSib gd.lf3.val
  let authTopRem := (authTopStrip topSib).1
  let ((bgsL, bgsR), step1Guard, bgsEdges, bgsMerkle) ← bgsSignFtsM skSeed gd
  match ← signHtLayerM skSeed l3Heap gd 0 bgsL bgsR with
  | .exhausted => pure .exhausted
  | .found none => pure (.found (.inl 0))
  | .found (some (r0, a0, s0, c0, m0, l0, r0n)) =>
    match ← signHtLayerM skSeed l3Heap gd 1 l0 r0n with
    | .exhausted => pure .exhausted
    | .found none => pure (.found (.inl 1))
    | .found (some (r1, a1, s1, c1, m1, l1, r1n)) =>
      match ← signHtLayerM skSeed l3Heap gd 2 l1 r1n with
      | .exhausted => pure .exhausted
      | .found none => pure (.found (.inl 2))
      | .found (some (r2, a2, s2, c2, m2, l2, r2n)) =>
        match ← signHtLayerM skSeed l3Heap gd 3 l2 r2n with
        | .exhausted => pure .exhausted
        | .found none => pure (.found (.inl 3))
        | .found (some (r3, a3, s3, c3, m3, _, _)) =>
          pure (.found (.inr (mkParsedSig r [r0, r1, r2, r3] authTopRem [a0, a1, a2, a3]
            [step1Guard, s0, s1, s2, s3]
            (bgsEdges ++ c0 ++ c1 ++ c2 ++ c3)
            (bgsMerkle ++ m0 ++ m1 ++ m2 ++ m3))))

def signTryLoopParsed (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (r0 : RVal) :
    Nat → Nat → Nat → List Nat → List (Nat × Nat) → OracleComp HashSpec (Option ParsedSig)
  | 0, _, _, _, _ => pure none
  | fuel + 1, trial, rejCnt, badL3, badL2 => do
      let r := rAt r0 trial
      let hAns ← hQuery (wireHMsg r msg)
      let targetFn : Nat → Nat := fun lf3 => (authTopStrip (l3Heap.topSib lf3)).2
      match decodeHMsgTarget targetFn hAns with
      | none => signTryLoopParsed skSeed msg l3Heap r0 fuel (trial + 1) rejCnt badL3 badL2
      | some gd =>
          let lf3 := gd.lf3.val
          let lf2 := gd.lf2.val
          if badL3.contains lf3 || badL2.contains (lf3, lf2) then
            signTryLoopParsed skSeed msg l3Heap r0 fuel (trial + 1) rejCnt badL3 badL2
          else
            match ← signAttemptParsedM skSeed l3Heap r gd with
            | .exhausted => pure none
            | .found (.inr ps) => pure (some ps)
            | .found (.inl failedLayer) =>
                let badL3' := if failedLayer = 3 then lf3 :: badL3 else badL3
                let badL2' := if failedLayer = 2 then (lf3, lf2) :: badL2 else badL2
                let rejCnt' := rejCnt + 1
                if rejCnt' > REJ_CAP then pure none
                else signTryLoopParsed skSeed msg l3Heap r0 fuel (trial + 1) rejCnt' badL3' badL2'

-- All subsequent specializations use the variable-fuel equations, including at M_FTS.
attribute [irreducible] signTryLoopParsed

-- Bind a variable builder. The continuation is shared by the ideal program,
-- the simulation, and the range proof; none has to compare two matches by
-- reducing a heap construction.
def afterSigningBuild {α : Type} (build : OracleComp HashSpec (PadResult (L3Heap × Unit)))
    (next : L3Heap → OracleComp HashSpec (Option α)) : OracleComp HashSpec (Option α) := do
  match ← build with
  | .exhausted => pure none
  | .found (hp, _) => next hp

def parsedSalted (sk : SecretKey) (msg : Message) (fuel : Nat) (hp : L3Heap) :
    OracleComp HashSpec (Option ParsedSig) := do
  let prfR ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  signTryLoopParsed (skSeedOf sk) msg hp (rOfAns prfR) fuel 0 0 [] []

def signIdealParsed (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option ParsedSig) :=
  afterSigningBuild (buildL3HeapM (skSeedOf sk) false) (parsedSalted sk msg M_FTS)

attribute [irreducible] signIdealParsed

def encodeAttempt : PadResult (Sum Nat ParsedSig) → PadResult (Sum Nat CompactSig)
  | .exhausted => .exhausted
  | .found (.inl l) => .found (.inl l)
  | .found (.inr p) => .found (.inr (encodeCompactSig p))

theorem signAttemptM_eq_map_parsed (skSeed : BitVec 128) (l3Heap : L3Heap) (r : RVal) (gd : GoodDigest) :
    encodeAttempt <$> signAttemptParsedM skSeed l3Heap r gd =
      signAttemptM skSeed l3Heap r gd := by
  unfold signAttemptParsedM signAttemptM signAttemptWith
  simp only [map_bind]
  apply congrArg (Bind.bind _); funext ⟨⟨bgsL, bgsR⟩, step1Guard, bgsEdges, bgsMerkle⟩
  simp only [map_bind]; apply congrArg (Bind.bind _); funext res0; rcases res0 with _ | (_ | v0)
  · simp [encodeAttempt]
  · simp [encodeAttempt]
  ·
    rcases v0 with ⟨r0, a0, s0, c0, m0, l0, r0n⟩
    simp only [map_bind]; apply congrArg (Bind.bind _); funext res1; rcases res1 with _ | (_ | v1)
    · simp [encodeAttempt]
    · simp [encodeAttempt]
    ·
      rcases v1 with ⟨r1, a1, s1, c1, m1, l1, r1n⟩
      simp only [map_bind]; apply congrArg (Bind.bind _); funext res2; rcases res2 with _ | (_ | v2)
      · simp [encodeAttempt]
      · simp [encodeAttempt]
      ·
        rcases v2 with ⟨r2, a2, s2, c2, m2, l2, r2n⟩
        simp only [map_bind]; apply congrArg (Bind.bind _); funext res3; rcases res3 with _ | (_ | v3)
        · simp [encodeAttempt]
        · simp [encodeAttempt]
        · rcases v3 with ⟨r3, a3, s3, c3, m3, _, _⟩; simp [encodeAttempt]

theorem signTryLoopMemo_eq_map_parsed (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (r0 : RVal) :
    ∀ fuel trial rejCnt badL3 badL2,
      Option.map encodeCompactSig <$> signTryLoopParsed skSeed msg l3Heap r0 fuel trial rejCnt badL3 badL2 =
        signTryLoopMemo skSeed msg l3Heap r0 fuel trial rejCnt badL3 badL2 := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _; simp [signTryLoopParsed, signTryLoopMemo]
  | succ fuel ih =>
    intro trial rejCnt badL3 badL2
    rw [signTryLoopParsed, signTryLoopMemo]
    simp only [map_bind]
    apply congrArg (Bind.bind _); funext hAns
    cases decodeHMsgTarget _ hAns with
    | none => exact ih (trial + 1) rejCnt badL3 badL2
    | some gd =>
      dsimp only
      by_cases hbad : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
      · rw [if_pos hbad, if_pos hbad]; exact ih (trial + 1) rejCnt badL3 badL2
      · rw [if_neg hbad, if_neg hbad, ← signAttemptM_eq_map_parsed, map_bind, bind_map_left]
        apply congrArg (Bind.bind _); funext res
        rcases res with _ | (fl | ps)
        · simp [encodeAttempt]
        ·
          simp only [encodeAttempt]
          by_cases hcap : rejCnt + 1 > REJ_CAP
          · rw [if_pos hcap, if_pos hcap]; simp
          · rw [if_neg hcap, if_neg hcap]; exact ih (trial + 1) (rejCnt + 1) _ _
        · simp [encodeAttempt]

private theorem map_parsed_build (build : OracleComp HashSpec (PadResult (L3Heap × Unit)))
    (sk : SecretKey) (msg : Message) (fuel : Nat) :
    Option.map encodeCompactSig <$> afterSigningBuild build (parsedSalted sk msg fuel) = (do
      match ← build with
      | .exhausted => pure none
      | .found (hp, _) =>
        let raw ← hQuery (wirePrfMsg (skPrfOf sk) msg)
        signTryLoopMemo (skSeedOf sk) msg hp (rOfAns raw) fuel 0 0 [] []) := by
  unfold afterSigningBuild
  rw [map_bind]
  apply congrArg (Bind.bind build)
  funext r
  cases r with
  | exhausted => simp only [map_pure, Option.map_none]
  | found v =>
    obtain ⟨hp, raw⟩ := v
    change Option.map encodeCompactSig <$> parsedSalted sk msg fuel hp = _
    unfold parsedSalted
    rw [map_bind]
    apply congrArg (Bind.bind (hQuery (wirePrfMsg (skPrfOf sk) msg)))
    funext ans
    exact signTryLoopMemo_eq_map_parsed _ _ _ _ fuel 0 0 [] []

attribute [local irreducible] buildL3HeapM

theorem signIdeal_eq_map_parsed (sk : SecretKey) (msg : Message) :
    Option.map encodeCompactSig <$> signIdealParsed sk msg = signIdeal sk msg := by
  unfold signIdealParsed signIdeal signIdealWithFuel withSigningHeap
  exact map_parsed_build (buildL3HeapM (skSeedOf sk) false) sk msg M_FTS

theorem idealInv_signAttemptParsedM (laws : LayerEquations) (skSeed : BitVec 128) (l3Heap : L3Heap) (hl3 : L3HeapInMerkle l3Heap)
    (r : RVal) (gd : GoodDigest) :
    IdealInv (fun res => ∀ ps, res = .found (.inr ps) → Encodable (wideForPack ps))
      (signAttemptParsedM skSeed l3Heap r gd) := by
  unfold signAttemptParsedM

  have hat := authTopStrip_stage_lt (hl3.topSib_inMerkle gd.lf3.val)
  refine idealInv_bind (idealInv_bgsSignFtsM skSeed gd) (fun ⟨⟨bgsL, bgsR⟩, s1G, bgsE, bgsM⟩ ⟨hs1G, hbE, hbM⟩ => ?_)
  refine idealInv_bind (idealInv_signHtLayerM laws skSeed l3Heap hl3 gd 0 (by decide) bgsL bgsR) (fun res0 h0 => ?_)
  rcases res0 with _ | (_ | v0)
  · exact idealInv_of_pure (fun _ h => by cases h)
  · exact idealInv_of_pure (fun _ h => by cases h)
  ·
    rcases v0 with ⟨r0, a0, s0, c0, m0, l0, r0n⟩
    obtain ⟨hr0, ha0, hs0, hc0, hm0⟩ := h0 r0 a0 s0 c0 m0 l0 r0n rfl
    refine idealInv_bind (idealInv_signHtLayerM laws skSeed l3Heap hl3 gd 1 (by decide) l0 r0n) (fun res1 h1 => ?_)
    rcases res1 with _ | (_ | v1)
    · exact idealInv_of_pure (fun _ h => by cases h)
    · exact idealInv_of_pure (fun _ h => by cases h)
    ·
      rcases v1 with ⟨r1, a1, s1, c1, m1, l1, r1n⟩
      obtain ⟨hr1, ha1, hs1, hc1, hm1⟩ := h1 r1 a1 s1 c1 m1 l1 r1n rfl
      refine idealInv_bind (idealInv_signHtLayerM laws skSeed l3Heap hl3 gd 2 (by decide) l1 r1n) (fun res2 h2 => ?_)
      rcases res2 with _ | (_ | v2)
      · exact idealInv_of_pure (fun _ h => by cases h)
      · exact idealInv_of_pure (fun _ h => by cases h)
      ·
        rcases v2 with ⟨r2, a2, s2, c2, m2, l2, r2n⟩
        obtain ⟨hr2, ha2, hs2, hc2, hm2⟩ := h2 r2 a2 s2 c2 m2 l2 r2n rfl
        refine idealInv_bind (idealInv_signHtLayerM laws skSeed l3Heap hl3 gd 3 (by decide) l2 r2n) (fun res3 h3 => ?_)
        rcases res3 with _ | (_ | v3)
        · exact idealInv_of_pure (fun _ h => by cases h)
        · exact idealInv_of_pure (fun _ h => by cases h)
        ·
          rcases v3 with ⟨r3, a3, s3, c3, m3, l3, r3n⟩
          obtain ⟨hr3, ha3, hs3, hc3, hm3⟩ := h3 r3 a3 s3 c3 m3 l3 r3n rfl
          simp only [idealInv_pure]; intro ps hps; cases hps
          refine ⟨?_, hat, ?_, ?_, ?_, ?_⟩
          · intro ⟨l, hl⟩; rcases l with _ | _ | _ | _ | l' <;> first | exact hr0 | exact hr1 | exact hr2 | exact hr3 | omega
          · intro ⟨l, hl⟩; rcases l with _ | _ | _ | _ | l' <;> first | exact ha0 | exact ha1 | exact ha2 | exact ha3 | omega
          · intro ⟨i, hi⟩; rcases i with _ | _ | _ | _ | _ | i' <;>
              first | exact hs1G | exact hs0 | exact hs1 | exact hs2 | exact hs3 | (unfold N_STEP1 at hi; omega)
          · intro ⟨i, _⟩
            refine getD_node_pred inChain_zero (fun x hx => ?_) i
            simp only [List.mem_append] at hx
            rcases hx with (((h | h) | h) | h) | h
            · exact hbE x h
            · exact hc0 x h
            · exact hc1 x h
            · exact hc2 x h
            · exact hc3 x h
          · intro ⟨j, _⟩
            refine getD_node_pred inMerkle_zero (fun x hx => ?_) j
            simp only [List.mem_append] at hx
            rcases hx with (((h | h) | h) | h) | h
            · exact hbM x h
            · exact hm0 x h
            · exact hm1 x h
            · exact hm2 x h
            · exact hm3 x h

theorem idealInv_signTryLoopParsed (laws : LayerEquations) (skSeed : BitVec 128) (msg : Message)
    (l3Heap : L3Heap) (hl3 : L3HeapInMerkle l3Heap) (r0 : RVal) :
    ∀ fuel trial rejCnt badL3 badL2,
      IdealInv (fun opt => ∀ ps, opt = some ps → Encodable (wideForPack ps))
        (signTryLoopParsed skSeed msg l3Heap r0 fuel trial rejCnt badL3 badL2) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _; rw [signTryLoopParsed, idealInv_pure]; intro _ h; cases h
  | succ fuel ih =>
    intro trial rejCnt badL3 badL2; rw [signTryLoopParsed]
    refine idealInv_bind (idealInv_true _) (fun hAns _ => ?_)
    dsimp only
    cases decodeHMsgTarget _ hAns with
    | none => exact ih (trial + 1) rejCnt badL3 badL2
    | some gd =>
      dsimp only
      by_cases hbad : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
      · rw [if_pos hbad]; exact ih (trial + 1) rejCnt badL3 badL2
      · rw [if_neg hbad]
        refine idealInv_bind (idealInv_signAttemptParsedM laws skSeed l3Heap hl3 _ gd) (fun res hres => ?_)
        rcases res with _ | (fl | ps)
        · exact idealInv_of_pure (fun _ e => by cases e)
        ·
          dsimp only
          by_cases hcap : rejCnt + 1 > REJ_CAP
          · rw [if_pos hcap]; exact idealInv_of_pure (fun _ h => by cases h)
          · rw [if_neg hcap]; exact ih (trial + 1) (rejCnt + 1) _ _
        · exact idealInv_of_pure (fun ps' e => by cases e; exact hres ps rfl)

private theorem inv_parsed_build (layers : LayerEquations) (sk : SecretKey) (msg : Message)
    (fuel : Nat) (build : OracleComp HashSpec (PadResult (L3Heap × Unit)))
    (range : IdealInv (fun r => match r with | .exhausted => True | .found res => L3HeapInMerkle res.1) build) :
    IdealInv (fun opt => ∀ ps, opt = some ps → Encodable (wideForPack ps))
      (afterSigningBuild build (parsedSalted sk msg fuel)) := by
  unfold afterSigningBuild
  refine idealInv_bind range (fun r hr => ?_)
  cases r with
  | exhausted => exact idealInv_of_pure (fun _ h => by cases h)
  | found v =>
    rcases v with ⟨hp, raw⟩
    change IdealInv _ (parsedSalted sk msg fuel hp)
    unfold parsedSalted
    refine idealInv_bind (idealInv_true (hQuery (wirePrfMsg (skPrfOf sk) msg))) (fun prfR _ => ?_)
    exact idealInv_signTryLoopParsed layers (skSeedOf sk) msg hp hr (rOfAns prfR) fuel 0 0 [] []

theorem idealInv_signIdealParsed (laws : TopEquations) (binding : TopBuildEquation) (layers : LayerEquations) (sk : SecretKey) (msg : Message) :
    IdealInv (fun opt => ∀ ps, opt = some ps → Encodable (wideForPack ps)) (signIdealParsed sk msg) := by
  unfold signIdealParsed
  have hbuild := idealInv_buildL3HeapM_of_equations laws binding (skSeedOf sk) false
  refine inv_parsed_build layers sk msg M_FTS (buildL3HeapM (skSeedOf sk) false) ?_
  -- Compare the root-indexed and Unit predicates on a returned value, without reducing the build.
  refine idealInv_mono ?_ hbuild
  intro r
  cases r with
  | exhausted => exact fun _ => True.intro
  | found res =>
    obtain ⟨hp, raw⟩ := res
    intro hr
    exact (show L3HeapInMerkle hp from hr)

end ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv
